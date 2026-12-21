"""Lightweight, synthetic CI tests. No Lean commands or historical build reuse."""
import ast
import copy
import io
import json
import shutil
import subprocess
import tarfile
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

import pipeline as p
import resources as r


class DagAndWorkflowTests(unittest.TestCase):
    def test_live_import_closures(self):
        stages = p.stage_closures()
        self.assertEqual({name: len(modules) for name, modules in stages.items()}, p.COUNTS)
        self.assertTrue(stages["lib"] < stages["fl"] < stages["new"] < stages["grh"])
        self.assertEqual(len([m for m in stages["fl"] if m.startswith("New.Congruences.FontaineLaffaille.")]), 89)
        self.assertEqual(len(stages["fl"] - stages["lib"]), 100)
        self.assertEqual(len(stages["new"] - stages["fl"]), 344)
        self.assertEqual(len(stages["grh"] - stages["new"]), 399)

    def test_nested_comments_do_not_create_imports(self):
        with tempfile.TemporaryDirectory() as tmp:
            source = Path(tmp) / "Example.lean"
            source.write_text("/- outer /- import Fake.A -/ -/\nimport Lib.Valid -- comment\n"
                              "namespace Example\n/-\nimport Fake.B\n-/\n")
            self.assertEqual(p.imports(source), ["Lib.Valid"])
            source.write_text("import Lib.Valid\npublic import Fake.A\n")
            with self.assertRaises(ValueError):
                p.imports(source)

    def test_frozen_replay_contract(self):
        replay = ast.parse((p.ROOT / "verification/replay.py").read_text())
        roots = next(ast.literal_eval(node.value) for node in replay.body
                     if isinstance(node, ast.Assign) and isinstance(node.targets[0], ast.Name)
                     and node.targets[0].id == "roots")
        self.assertEqual(roots, p.REQUIRED_ROOTS)
        recorded = p.read_json(p.ROOT / "verification/receipts/replay.json")
        self.assertEqual((recorded["export_bytes"], recorded["export_sha256"], recorded["accepted_declarations"]),
                         (p.LOCAL_EXPORT_BYTES, p.LOCAL_EXPORT_SHA256, p.EXPECTED_CON_RON_DECLARATIONS))
        docs = (p.ROOT / "docs/VERIFICATION.md").read_text()
        for value in ("5,086,968,352", "226,313", p.LOCAL_EXPORT_SHA256):
            self.assertIn(value, docs)

    def test_frozen_digest_anchors(self):
        for path, expected in (("verification/receipts/checked-inputs.sha256", p.INPUT_LIST_SHA),
                               ("verification/receipts/receipt-provenance.json", p.RECEIPT_PROVENANCE_SHA),
                               ("verification/receipts/replay.json", p.REPLAY_RECEIPT_SHA),
                               ("verification/receipts/core-scope.json", p.CORE_SCOPE_SHA),
                               ("FILE_PROVENANCE_MANIFEST.tsv", p.FILE_PROVENANCE_SHA)):
            self.assertEqual(p.sha256_file(p.ROOT / path), expected, path)

    def test_export_inspection_requires_complete_theorem_names(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "export.ndjson"
            rows = [
                {"in": 1, "str": {"pre": 0, "str": "OrbitalMasses"}},
                {"in": 2, "str": {"pre": 1, "str": "riemannHypothesis"}},
                {"in": 3, "str": {"pre": 1, "str": "generalizedRiemannHypothesis"}},
                {"thm": {"name": 2, "type": 4, "value": 5}},
                {"thm": {"name": 3, "type": 6, "value": 7}},
            ]
            path.write_text("".join(json.dumps(row, separators=(",", ":"))+"\n" for row in rows))
            digest, records = p.inspect_export(path)
            self.assertEqual(digest, p.sha256_file(path))
            self.assertEqual(set(records), set(p.REQUIRED_ROOTS))
            rows[0]["str"]["str"] = "WrongNamespace"
            path.write_text("".join(json.dumps(row, separators=(",", ":"))+"\n" for row in rows))
            with self.assertRaises(ValueError):
                p.inspect_export(path)

    def test_workflow_topology_and_manual_entry(self):
        workflows = p.ROOT / ".github/workflows"
        main = (workflows / "experimental-reproduction.yml").read_text()
        build = (workflows / "experimental-reproduction-build.yml").read_text()
        self.assertIn("on:\n  workflow_dispatch:", main)
        self.assertIn("on:\n  workflow_call:", build)
        for fragment in ("  lib:\n    if: inputs.mode == 'full'\n    needs: preflight",
                         "  fl:\n    needs: lib", "  new:\n    needs: fl", "  grh:\n    needs: new",
                         "  audit:\n    needs: grh", "  export:\n    needs: grh",
                         "  replay:\n    needs: export",
                         "  certify:\n    if: always() && inputs.mode == 'full'\n"
                         "    needs: [preflight, lib, fl, new, grh, audit, export, replay]",
                         "  receipt-only:\n    if: inputs.mode == 'receipt-only'"):
            self.assertIn(fragment, main)
        self.assertNotIn("continue-on-error", main + build)
        self.assertNotIn("actions/cache@", main + build)
        self.assertNotIn("run-id:", main + build)
        self.assertIn("github.run_attempt", main)
        self.assertIn("github.run_attempt", build)


class ResourceTests(unittest.TestCase):
    def test_actual_nested_cgroup_mapping(self):
        mounts = "30 20 0:27 /slice /sys/fs/cgroup\\040test rw - cgroup2 cgroup rw\n"
        root, mount, leaf = r.cgroup_location(mounts, "0::/slice/job/step\n")
        self.assertEqual((root, mount, leaf), (Path("/slice"), Path("/sys/fs/cgroup test"),
                                              Path("/sys/fs/cgroup test/job/step")))
        with self.assertRaises(ValueError):
            r.cgroup_location(mounts, "0::/unrelated\n")

    def test_ancestor_memory_and_swap_limits(self):
        host = "MemAvailable: 33554432 kB\nSwapFree: 16777216 kB\n"
        levels = [
            {"memory.max": str(16*r.GIB), "memory.current": str(2*r.GIB),
             "memory.swap.max": "max", "memory.swap.current": "0"},
            {"memory.max": str(8*r.GIB), "memory.current": str(3*r.GIB),
             "memory.swap.max": "0", "memory.swap.current": "0"},
        ]
        self.assertEqual(r.memory_headroom(host, levels), (5*r.GIB, 0))
        with patch.object(r, "process_memory", return_value=(5*r.GIB, 0, levels)):
            with self.assertRaisesRegex(ValueError, r"memory \+ swap"):
                r.guard(total=20*r.GIB)

    def test_allocations_on_same_real_filesystem_are_added(self):
        with tempfile.TemporaryDirectory() as tmp:
            first = Path(tmp) / "workspace"
            second = Path(tmp) / "swap"
            first.mkdir()
            second.mkdir()
            disks = r.disk_headroom([(first, 7), (second, 11)])
            self.assertEqual(len(disks), 1)
            self.assertEqual(disks[0]["required"], 18)
        with patch.object(r, "process_memory", return_value=(10*r.GIB, 10*r.GIB, [])), \
             patch.object(r, "disk_headroom", return_value=[{"free": 17, "required": 18}]):
            with self.assertRaisesRegex(ValueError, "disk space"):
                r.guard()


def fake_tools():
    return {"lean_version": "Lean 4.35.0 eb6cafb7290e8bd5f2937522d8d804f58f02bafc",
            "binaries": {tool: "a"*64 for tool in p.TOOLS}}


def fake_record(stage, ident, parent=None):
    return {"stage": stage, "identity": ident, "tools": fake_tools(),
            "producer": {"job_id": "build", "runner_name": "synthetic"},
            "parent_sha256": p.object_hash(parent) if parent else None,
            "archive_sha256": "b"*64, "archive_bytes": 1, "payload_bytes": 1,
            "file_count": 1, "olean_count": p.COUNTS[stage], "metrics_sha256": "c"*64,
            "log_sha256": "d"*64, "upstream_mathlib_cache": "official"}


class ArtifactTests(unittest.TestCase):
    def test_chain_rejects_stale_run_attempt_parent_and_inventory(self):
        ident = {"run": {"GITHUB_RUN_ID": "1", "GITHUB_RUN_ATTEMPT": "2"}, "source": "frozen"}
        stages = [fake_record("lib", ident)]
        stages.append(fake_record("fl", ident, stages[0]))
        p.validate_chain(stages, "fl", ident, fake_tools())
        for field, value in (("parent_sha256", "f"*64), ("stage", "grh"), ("olean_count", 595),
                             ("archive_sha256", "bogus"), ("file_count", 0)):
            broken = copy.deepcopy(stages)
            broken[1][field] = value
            with self.subTest(field=field), self.assertRaises(ValueError):
                p.validate_chain(broken, "fl", ident, fake_tools())
        for key, value in (("GITHUB_RUN_ID", "9"), ("GITHUB_RUN_ATTEMPT", "1")):
            old = copy.deepcopy(ident)
            old["run"][key] = value
            with self.assertRaises(ValueError):
                p.validate_chain(stages, "fl", old)
        with self.assertRaises(ValueError):
            p.validate_chain(stages[1:], "fl", ident)

    def test_file_paths_and_exact_module_inventory(self):
        for name in ("/lib/lean/x.olean", "lib/lean/../../bad", "lib/lean//x", "lib/lean/./x", "ir/setup.json"):
            with self.subTest(name=name), self.assertRaises(ValueError):
                p.file_name(name)
        with patch.object(p, "stage_closures", return_value={"lib": {"Lib.X"}}):
            p.validate_files({"lib/lean/Lib/X.olean", "lib/lean/Lib/X.trace"}, "lib")
            for names in ({"lib/lean/Lib/X.olean"}, {"lib/lean/Lib/X.trace"},
                          {"lib/lean/Lib/X.olean", "lib/lean/Lib/X.trace", "lib/lean/Lib/Y.olean"}):
                with self.assertRaises(ValueError):
                    p.validate_files(names, "lib")

    def test_compressed_digest_and_length(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "payload"
            path.write_bytes(b"abc")
            record = {"archive_sha256": p.sha256_file(path), "archive_bytes": 3}
            p.verify_payload(path, record)
            path.write_bytes(b"abd")
            with self.assertRaisesRegex(ValueError, "digest"):
                p.verify_payload(path, record)
            path.write_bytes(b"ab")
            with self.assertRaisesRegex(ValueError, "size"):
                p.verify_payload(path, record)

    @unittest.skipUnless(shutil.which("zstd"), "zstd unavailable for tiny archive test")
    def test_cumulative_archive_round_trip_and_unsafe_tar(self):
        with tempfile.TemporaryDirectory() as tmp:
            base = Path(tmp).resolve()
            build = base / ".lake/build"
            output = base / "artifact"
            evidence = base / "evidence"
            evidence.mkdir()
            metrics = evidence / "build-lib-metrics.json"
            metrics.write_text("{}")
            (evidence / "build-lib.log").write_text("test")
            module = build / "lib/lean/Lib/X.olean"
            module.parent.mkdir(parents=True)
            module.write_bytes(b"test olean")
            module.with_suffix(".trace").write_text("test trace")
            with patch.object(p, "BUILD", build), patch.object(p, "guard"), \
                 patch.object(p, "producer", return_value={"job_id": "build", "runner_name": "synthetic"}), \
                 patch.object(p, "stage_closures", return_value={"lib": {"Lib.X"}}):
                chain = p.pack(output, "lib", {}, fake_tools(), [], metrics)
                shutil.rmtree(build)
                self.assertEqual(p.restore(output, "lib", {}, fake_tools()), chain)
                self.assertEqual(module.read_bytes(), b"test olean")
                shutil.rmtree(build)

                # A self-consistent compressed digest cannot authorize a link,
                # path traversal or duplicate tar entry.
                for kind in ("link", "hardlink", "traversal", "duplicate"):
                    archive = output / "build.tar.zst"
                    archive.unlink()
                    data = io.BytesIO()
                    with tarfile.open(fileobj=data, mode="w") as tar:
                        entry = tarfile.TarInfo("lib/lean/Lib/X.olean")
                        if kind == "link":
                            entry.type = tarfile.SYMTYPE
                            entry.linkname = "/tmp/outside"
                        elif kind == "hardlink":
                            entry.type = tarfile.LNKTYPE
                            entry.linkname = "/tmp/outside"
                        elif kind == "traversal":
                            entry.name = "lib/lean/../../../outside"
                        tar.addfile(entry)
                        if kind == "duplicate":
                            tar.addfile(entry)
                    subprocess.run(["zstd", "-q", "-o", str(archive)], input=data.getvalue(), check=True)
                    chain[0].update(archive_bytes=archive.stat().st_size, archive_sha256=p.sha256_file(archive))
                    p.write_json(output / "chain.json", chain)
                    with self.subTest(kind=kind), self.assertRaises(ValueError):
                        p.restore(output, "lib", {}, fake_tools())
                    if build.exists():
                        shutil.rmtree(build)
                    self.assertFalse((base / "outside").exists())


class CertificationTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.directory = Path(self.temp.name)
        self.ident = {"run": "synthetic"}
        self.results = {job: "success" for job in ("preflight", *p.STAGES, "audit", "export", "replay", "download")}
        self.chain = []
        p.write_json(self.directory / "preflight/identity.json", self.ident)
        for stage in p.STAGES:
            record = fake_record(stage, self.ident, self.chain[-1] if self.chain else None)
            dest = self.directory / stage
            metrics = dest / f"build-{stage}-metrics.json"
            p.write_json(metrics, {"stage": f"build-{stage}", "command": ["lake", "build", p.TARGETS[stage]],
                                   "exit_code": 0})
            log = dest / f"build-{stage}.log"
            log.write_text("synthetic build log")
            record.update(metrics_sha256=p.sha256_file(metrics), log_sha256=p.sha256_file(log))
            self.chain.append(record)
            p.write_json(dest / "chain.json", self.chain)
        audit = self.directory / "audit"
        audit.mkdir()
        receipts = p.ROOT / "verification/receipts"
        shutil.copyfile(receipts / "theorems.log", audit / "theorems.log")
        p.write_json(audit / "statistics.json", p.read_json(receipts / "core-scope.json"))
        packages = {item["name"]: item["rev"] for item in p.read_json(p.ROOT / "lake-manifest.json")["packages"]}
        p.write_json(audit / "environment.json", {"packages": packages, "lean": fake_tools()["lean_version"]})
        p.write_json(audit / "theorems-metrics.json", {"stage": "theorems", "exit_code": 0,
                     "command": ["lake", "env", "lean", "verification/Statements.lean"]})
        p.write_json(audit / "closure-metrics.json", {"stage": "closure", "exit_code": 0})
        (audit / "closure.log").write_text("synthetic closure log")
        (audit / "leanchecker.log").write_text("\n".join(f"replaying {mod}" for mod in p.REQUIRED_LC_MODULES))
        for mod in p.REQUIRED_LC_MODULES:
            label = f"leanchecker-{mod}"
            p.write_json(audit / f"{label}-metrics.json",
                         {"stage": label, "exit_code": 0, "elapsed_seconds": 1,
                          "command": ["lake", "env", "leanchecker", "--verbose", mod]})
            (audit / f"{label}.log").write_text(f"replaying {mod}\n")
        self.seal_audit()
        recorded = p.read_json(receipts / "replay.json")
        self.export = {key: recorded[key] for key in ("module", "roots", "theorem_records",
                       "export_exit", "export_bytes", "export_sha256")}
        self.export.update(identity=self.ident, chain_sha256=p.object_hash(self.chain), tools=fake_tools(),
                           producer={"job_id": "export", "runner_name": "synthetic"},
                           archive_bytes=1, archive_sha256="e"*64)
        p.write_json(self.directory / "export/export.json", self.export)
        replay = self.directory / "replay"
        p.write_json(replay / "con-ron-metrics.json", {"stage": "con-ron", "exit_code": 0,
                     "command": ["/fake/con-ron", "--verified", "--jobs=4", "/fake/terms.ndjson"]})
        (replay / "con-ron.log").write_text("con-ron: accepted 226313 declarations (--verified)\n")
        self.seal_replay()

    def seal_audit(self):
        audit = self.directory / "audit"
        p.write_json(audit / "audit.json", {"identity": self.ident, "tools": fake_tools(),
                     "producer": {"job_id": "audit", "runner_name": "synthetic"},
                     "status": "pass", "chain_sha256": p.object_hash(self.chain),
                     "files": p.file_hashes(audit, p.audit_files())})

    def seal_replay(self):
        replay = self.directory / "replay"
        p.write_json(replay / "replay.json", {"identity": self.ident, "tools": fake_tools(),
                     "producer": {"job_id": "replay", "runner_name": "synthetic"},
                     "export_record_sha256": p.object_hash(self.export), "kernel_mode": "verified",
                     "accepted_declarations": p.EXPECTED_CON_RON_DECLARATIONS, "replay_exit": 0,
                     "metrics_sha256": p.sha256_file(replay / "con-ron-metrics.json"),
                     "log_sha256": p.sha256_file(replay / "con-ron.log")})

    def certify(self):
        return p.certify_full(self.directory, self.ident, self.results)

    def test_positive_synthetic_evidence(self):
        self.assertEqual(self.certify()["mode"], "full-reproduction")

    def test_skipped_failed_cancelled_and_missing_job(self):
        for result in ("skipped", "failure", "cancelled"):
            self.results["replay"] = result
            with self.assertRaises(ValueError):
                self.certify()
        del self.results["replay"]
        with self.assertRaises(ValueError):
            self.certify()

    def test_export_mismatch_even_with_resealed_replay_receipt(self):
        for field, value in (("export_sha256", "0"*64), ("export_bytes", 1),
                             ("roots", self.export["roots"][:1]), ("export_exit", 1),
                             ("theorem_records", {})):
            original = self.export[field]
            self.export[field] = value
            p.write_json(self.directory / "export/export.json", self.export)
            self.seal_replay()
            with self.subTest(field=field), self.assertRaises(ValueError):
                self.certify()
            self.export[field] = original

    def test_wrong_rust_acceptance_even_with_resealed_log(self):
        for text in ("con-ron: accepted 226312 declarations (--verified)\n",
                     "con-ron: accepted 226313 declarations (--unsafe)\n", ""):
            (self.directory / "replay/con-ron.log").write_text(text)
            self.seal_replay()
            with self.assertRaises(ValueError):
                self.certify()

    def test_missing_metrics_and_closure_mismatch(self):
        audit = self.directory / "audit"
        stats = p.read_json(audit / "statistics.json")
        stats["axioms"].append("sorryAx")
        p.write_json(audit / "statistics.json", stats)
        self.seal_audit()
        with self.assertRaisesRegex(ValueError, "Closure mismatch"):
            self.certify()
        (audit / "leanchecker-GRH-metrics.json").unlink()
        with self.assertRaises(FileNotFoundError):
            self.certify()

    def test_build_evidence_tampering(self):
        (self.directory / "lib/build-lib.log").write_text("tampered")
        with self.assertRaisesRegex(ValueError, "Build log digest"):
            self.certify()

    def test_receipt_only_cannot_satisfy_full_certification(self):
        shutil.rmtree(self.directory / "replay")
        p.write_json(self.directory / "replay/receipt-only.json",
                     {"status": "pass", "mode": "receipt-only", "live_reproduction": False})
        with self.assertRaises(FileNotFoundError):
            self.certify()


if __name__ == "__main__":
    unittest.main()
