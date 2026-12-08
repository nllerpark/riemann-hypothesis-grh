#!/usr/bin/env python3
"""Pack and fail-closed verify/unpack intermediate external CI build artifacts.

Every intermediate GRH artifact carries a provenance manifest bound to the
frozen mathematical source tree, pinned toolchain/Mathlib/lockfile, runner
OS/architecture, originating GitHub Actions run/job ID, parent stage provenance
(for delta artifacts), and artifact SHA-256.
"""
import argparse
import datetime
import hashlib
import json
import os
import platform
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as fp:
        for chunk in iter(lambda: fp.read(8 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def current_env(source_integrity_path: Path) -> dict:
    si = json.loads(source_integrity_path.read_text())
    lean_ver = subprocess.check_output(["lean", "--version"], text=True).strip()
    return {
        "math_source_commit": os.environ.get("GITHUB_SHA", si["git_commit"]),
        "math_source_tree_sha256": si["math_source_tree_sha256"],
        "frozen_inputs_tree_sha256": si["frozen_inputs_tree_sha256"],
        "lean_toolchain": si["lean_toolchain"],
        "lean_version_string": lean_ver,
        "mathlib_rev": si["mathlib_rev"],
        "lockfile_sha256": si["lockfile_sha256"],
        "runner_os": os.environ.get("RUNNER_OS", platform.system()),
        "runner_arch": os.environ.get("RUNNER_ARCH", platform.machine()),
        "platform_uname": f"{platform.system()}-{platform.machine()}",
        "workflow_run_id": os.environ.get("GITHUB_RUN_ID", "local"),
        "workflow_run_attempt": os.environ.get("GITHUB_RUN_ATTEMPT", "1"),
        "job_id": os.environ.get("GITHUB_JOB", "local"),
        "runner_name": os.environ.get("RUNNER_NAME", platform.node()),
        "runner_environment": os.environ.get("RUNNER_ENVIRONMENT", "unknown"),
    }


def cmd_pack(args: argparse.Namespace) -> None:
    env = current_env(args.source_integrity)
    build_root = ROOT / ".lake/build"
    lib_lean = build_root / "lib/lean"
    ir_root = build_root / "ir"

    if not lib_lean.is_dir():
        raise SystemExit(f"Missing build output directory: {lib_lean}")

    excluded: set[str] = set()
    parent_info = None
    if args.exclude_archive:
        excluded = set(
            subprocess.check_output(
                ["tar", "-tf", str(args.exclude_archive), "--use-compress-program=zstd"],
                text=True,
            ).splitlines()
        )
    if args.parent_provenance:
        pp = json.loads(args.parent_provenance.read_text())
        parent_info = {
            "stage": pp["stage"],
            "workflow_run_id": pp["workflow_run_id"],
            "job_id": pp["job_id"],
            "artifact_sha256": pp["artifact_sha256"],
        }

    # Collect compiled library outputs (.olean, .ilean, .hash, .trace) and
    # C outputs (.c, .c.hash), excluding transient *.setup.json and any parent files.
    rel_files: list[str] = []
    olean_count = 0
    for p in sorted(lib_lean.rglob("*")):
        if p.is_file():
            rel = p.relative_to(ROOT).as_posix()
            if rel in excluded:
                continue
            rel_files.append(rel)
            if p.suffix == ".olean":
                olean_count += 1
    if ir_root.is_dir():
        for p in sorted(ir_root.rglob("*")):
            if p.is_file() and (p.name.endswith(".c") or p.name.endswith(".c.hash")):
                rel = p.relative_to(ROOT).as_posix()
                if rel in excluded:
                    continue
                rel_files.append(rel)

    if olean_count == 0:
        raise SystemExit("Refusing to pack empty build artifact (0 new .olean files)")

    args.archive.parent.mkdir(parents=True, exist_ok=True)
    args.provenance.parent.mkdir(parents=True, exist_ok=True)
    filelist = args.archive.parent / f"{args.stage}-files.txt"
    filelist.write_text("\n".join(rel_files) + "\n")

    subprocess.run(
        ["tar", "-cf", str(args.archive), "--use-compress-program=zstd -T0 -9", "-T", str(filelist)],
        cwd=ROOT,
        check=True,
    )
    filelist.unlink(missing_ok=True)

    artifact_sha = sha256_file(args.archive)
    artifact_bytes = args.archive.stat().st_size

    prov = {
        "schema": "grh-ci-artifact-provenance/v1",
        "stage": args.stage,
        "created_utc": datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "artifact_filename": args.archive.name,
        "artifact_sha256": artifact_sha,
        "artifact_bytes": artifact_bytes,
        "file_count": len(rel_files),
        "olean_count": olean_count,
        "parent_stage": parent_info,
        "upstream_mathlib_cache_used": True,
        "upstream_mathlib_cache_source": "https://cache.mathlib.org/mathlib4-master",
        **env,
    }
    args.provenance.write_text(json.dumps(prov, indent=2) + "\n")
    print(
        f"Packed {args.stage}: {olean_count} .olean files ({len(rel_files)} total), "
        f"{artifact_bytes / (1024**2):.1f} MiB, sha256={artifact_sha}"
    )


def cmd_verify_and_unpack(args: argparse.Namespace) -> None:
    if not args.provenance.is_file():
        raise SystemExit(f"Missing provenance manifest: {args.provenance}")
    if not args.archive.is_file():
        raise SystemExit(f"Missing stage archive: {args.archive}")

    prov = json.loads(args.provenance.read_text())
    env = current_env(args.source_integrity)

    required_fields = [
        "math_source_commit",
        "math_source_tree_sha256",
        "frozen_inputs_tree_sha256",
        "lean_toolchain",
        "lean_version_string",
        "mathlib_rev",
        "lockfile_sha256",
        "runner_os",
        "runner_arch",
        "workflow_run_id",
        "job_id",
        "artifact_sha256",
        "olean_count",
    ]
    missing = [k for k in required_fields if not prov.get(k)]
    if missing:
        raise SystemExit(f"Provenance manifest missing required fields: {missing}")

    if env["runner_environment"] == "github-hosted" and prov.get("runner_environment") != "github-hosted":
        raise SystemExit(
            f"Refusing artifact not built on github-hosted runner: got {prov.get('runner_environment')}"
        )

    for field in (
        "math_source_tree_sha256",
        "frozen_inputs_tree_sha256",
        "lean_toolchain",
        "lean_version_string",
        "mathlib_rev",
        "lockfile_sha256",
        "runner_os",
        "runner_arch",
    ):
        if prov[field] != env[field]:
            raise SystemExit(
                f"Provenance mismatch on {field}: artifact={prov[field]!r} vs current={env[field]!r}"
            )

    expected_run_id = args.expected_run_id or env["workflow_run_id"]
    if str(prov["workflow_run_id"]) != str(expected_run_id):
        raise SystemExit(
            f"Provenance run_id mismatch: artifact={prov['workflow_run_id']} vs expected={expected_run_id}"
        )

    if args.parent_provenance:
        pp = json.loads(args.parent_provenance.read_text())
        parent = prov.get("parent_stage") or {}
        if parent.get("artifact_sha256") != pp.get("artifact_sha256"):
            raise SystemExit(
                f"Parent artifact SHA-256 mismatch: child expects {parent.get('artifact_sha256')} "
                f"vs unpacked parent {pp.get('artifact_sha256')}"
            )

    actual_sha = sha256_file(args.archive)
    if actual_sha != prov["artifact_sha256"]:
        raise SystemExit(
            f"Artifact SHA-256 mismatch: expected {prov['artifact_sha256']}, got {actual_sha}"
        )

    listing = subprocess.check_output(
        ["tar", "-tf", str(args.archive), "--use-compress-program=zstd"],
        text=True,
    ).splitlines()
    for entry in listing:
        if not entry.startswith(".lake/build/") or ".." in Path(entry).parts:
            raise SystemExit(f"Unsafe path in build artifact archive: {entry}")

    subprocess.run(
        ["tar", "-xf", str(args.archive), "--use-compress-program=zstd"],
        cwd=ROOT,
        check=True,
    )
    print(
        f"Verified and unpacked {prov['stage']} from run_id={prov['workflow_run_id']} "
        f"job={prov['job_id']} ({prov['olean_count']} .olean files, sha256={actual_sha})"
    )


def main() -> None:
    parser = argparse.ArgumentParser(description="Artifact provenance pack/verify utility.")
    sub = parser.add_subparsers(dest="cmd", required=True)

    p_pack = sub.add_parser("pack")
    p_pack.add_argument("--stage", required=True)
    p_pack.add_argument("--source-integrity", type=Path, required=True)
    p_pack.add_argument("--archive", type=Path, required=True)
    p_pack.add_argument("--provenance", type=Path, required=True)
    p_pack.add_argument("--exclude-archive", type=Path, default=None)
    p_pack.add_argument("--parent-provenance", type=Path, default=None)

    p_unpack = sub.add_parser("verify-and-unpack")
    p_unpack.add_argument("--source-integrity", type=Path, required=True)
    p_unpack.add_argument("--archive", type=Path, required=True)
    p_unpack.add_argument("--provenance", type=Path, required=True)
    p_unpack.add_argument("--expected-run-id", default="")
    p_unpack.add_argument("--parent-provenance", type=Path, default=None)

    args = parser.parse_args()
    if args.cmd == "pack":
        cmd_pack(args)
    else:
        cmd_verify_and_unpack(args)


if __name__ == "__main__":
    main()
