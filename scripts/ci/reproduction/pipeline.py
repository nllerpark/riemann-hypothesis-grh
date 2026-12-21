"""Same-run, cumulative reproduction of the frozen GRH release."""
import argparse
import csv
import functools
import hashlib
import json
import os
import platform
import re
import shutil
import subprocess
import sys
import tarfile
import time
from pathlib import Path, PurePosixPath

from resources import GIB, guard, require

ROOT = Path(__file__).resolve().parents[3]
WORK = ROOT / ".verification/reproduction"
BUILD = ROOT / ".lake/build"
CI = ROOT / "scripts/ci"
sys.path.insert(0, str(CI))
from certify import (REQUIRED_ROOTS, REQUIRED_LC_MODULES, parse_theorems_log,
                     parse_leanchecker, LOCAL_EXPORT_SHA256, LOCAL_EXPORT_BYTES,
                     EXPECTED_CON_RON_DECLARATIONS)
from provenance import sha256_file

FROZEN_COMMIT = "016d66a5ae6ac471915c35715fb4942966540639"
INPUT_LIST_SHA = "e8443481cb2957eef946b5143ebb0985e8cf36eb2c6d605f77fb25649fd21c63"
RECEIPT_PROVENANCE_SHA = "6582ebd898d02a8e90db7ecd4c4feb3174fbcebef3fb9c0f9f928a0b41c8d0d0"
REPLAY_RECEIPT_SHA = "fcb240c4e10cfb4a3ef9bbbb3ec01f9556ee5236b4bb42d0d851973faddbf344"
CORE_SCOPE_SHA = "672a2eb4296120728496f3e66383252bda0d4c9586445d8ad3cf3990cee640ee"
FILE_PROVENANCE_SHA = "1df2fbe59bd2b6b4fedc6669e116a2f1d04cd9c746504d433fc9b5672d0d03ed"
STAGES = ("lib", "fl", "new", "grh")
TARGETS = dict(zip(STAGES, ("Lib", "+New.Congruences.FontaineLaffaille.LocalLossImport", "New", "GRH")))
COUNTS = dict(zip(STAGES, (496, 596, 940, 1339)))
TOOLS = ("lean", "leanchecker", "leanexport", "con-ron", "leanc")
AXIOMS = ["Classical.choice", "Quot.sound", "propext"]
SCHEMA = "grh-experimental-reproduction/v1"


def read_json(path):
    return json.loads(path.read_text())


def write_json(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n")


def object_hash(value):
    return hashlib.sha256(json.dumps(value, sort_keys=True, separators=(",", ":")).encode()).hexdigest()


def run(*args, **kwargs):
    return subprocess.run([str(arg) for arg in args], cwd=ROOT, check=True, **kwargs)


def capture(*args):
    return run(*args, stdout=subprocess.PIPE, text=True).stdout.strip()


def imports(path):
    """Read the frozen tree's plain, single-module Lean import headers."""
    source = path.read_text()
    pos = 0
    result = []
    token = re.compile(r"\s+|--[^\n]*|/-|import[ \t]+([A-Za-z0-9_.]+)[ \t]*(?=\n|--|/-|$)")
    comments = re.compile(r"/-|-/")
    while match := token.match(source, pos):
        pos = match.end()
        if match[0] == "/-":
            depth = 1
            while depth:
                end = comments.search(source, pos)
                require(end is not None, f"Unterminated comment: {path}")
                pos = end.end()
                depth += 1 if end[0] == "/-" else -1
        elif match[1]:
            result.append(match[1])
    require(result, f"No imports found: {path}")
    require(not re.match(r"(?:module|prelude|import|public|private import|meta import)\b",
                         source[pos:]), f"Unsupported import header: {path}")
    return result


@functools.lru_cache(maxsize=1)
def stage_closures():
    with (ROOT / "FILE_PROVENANCE_MANIFEST.tsv").open() as stream:
        paths = {row["module"]: ROOT / row["path"] for row in csv.DictReader(stream, delimiter="\t")}
    paths["GRH"] = ROOT / "GRH.lean"
    actual = {ROOT / "GRH.lean"} | set((ROOT / "src").rglob("*.lean")) | set((ROOT / "OrbitalMasses").rglob("*.lean"))
    require(set(paths.values()) == actual and len(paths) == 1339, "Project module inventory mismatch")
    edges = {}
    for module, path in paths.items():
        deps = imports(path)
        require(all(dep in paths or dep.split(".")[0] in ("Mathlib", "Lean") for dep in deps),
                f"Unknown import in {module}: {deps}")
        edges[module] = set(deps) & paths.keys()

    @functools.lru_cache(maxsize=None)
    def closure(module):
        return {module}.union(*(closure(dep) for dep in edges[module]))

    stages = {}
    cumulative = set()
    for stage in STAGES:
        target = TARGETS[stage]
        if stage == "fl":
            roots = [target[1:]]
        elif stage == "grh":
            roots = ["GRH"]
        else:
            roots = [module for module in paths if module.startswith(target + ".")]
        cumulative = cumulative.union(*(closure(module) for module in roots))
        require(len(cumulative) == COUNTS[stage], f"Unexpected {stage} dependency closure")
        stages[stage] = cumulative
    fl_modules = {module for module in paths if module.startswith("New.Congruences.FontaineLaffaille.")}
    require(len(fl_modules) == 89 and fl_modules <= stages["fl"], "Incomplete Fontaine–Laffaille checkpoint")
    require(closure("GRH") == set(paths), "GRH does not import the full project")
    return stages


def preflight():
    receipts = ROOT / "verification/receipts"
    for name, expected in (("checked-inputs.sha256", INPUT_LIST_SHA),
                           ("receipt-provenance.json", RECEIPT_PROVENANCE_SHA),
                           ("replay.json", REPLAY_RECEIPT_SHA),
                           ("core-scope.json", CORE_SCOPE_SHA)):
        require(sha256_file(receipts / name) == expected, f"Frozen receipt changed: {name}")
    require(sha256_file(ROOT / "FILE_PROVENANCE_MANIFEST.tsv") == FILE_PROVENANCE_SHA,
            "Frozen module provenance manifest changed")
    recorded = read_json(receipts / "replay.json")
    require(recorded["roots"] == REQUIRED_ROOTS and recorded["export_bytes"] == LOCAL_EXPORT_BYTES
            and recorded["export_sha256"] == LOCAL_EXPORT_SHA256
            and recorded["accepted_declarations"] == EXPECTED_CON_RON_DECLARATIONS,
            "CI replay constants disagree with frozen receipt")
    source = WORK / "source-integrity.json"
    run("python3", "-B", CI / "check_source_freeze.py", "--out", source)
    report = read_json(source)
    require(report["status"] == "pass" and report["checked_input_count"] == 1350
            and report["math_lean_file_count"] == 1339, "Unexpected frozen input inventory")
    run("python3", "-B", ROOT / "verification/audit.py", "integrity")
    run("python3", "-B", ROOT / "verification/check_release_evidence.py")
    stage_closures()
    return report


def identity():
    source = preflight()
    env = {name: os.environ[name] for name in (
        "GITHUB_REPOSITORY", "GITHUB_WORKFLOW_REF", "GITHUB_SHA", "GITHUB_RUN_ID",
        "GITHUB_RUN_ATTEMPT", "RUNNER_OS", "RUNNER_ARCH", "RUNNER_ENVIRONMENT")}
    require(env["GITHUB_SHA"] == source["git_commit"], "Checkout commit mismatch")
    require(env["RUNNER_ENVIRONMENT"] == "github-hosted" and env["RUNNER_OS"] == "Linux"
            and env["RUNNER_ARCH"] == "X64", "An x64 Linux GitHub-hosted runner is required")
    require(platform.system() == "Linux" and platform.machine() == "x86_64", "Actual platform mismatch")
    return {"schema": SCHEMA, "frozen_commit": FROZEN_COMMIT, "source": source, "run": env}


def toolchain():
    version = capture("lean", "--version")
    require("4.35.0" in version and "eb6cafb7290e8bd5f2937522d8d804f58f02bafc" in version,
            f"Unexpected Lean toolchain: {version}")
    prefix = Path(capture("lean", "--print-prefix"))
    binaries = {}
    for name in TOOLS:
        binary = prefix / "bin" / name
        require(binary.is_file() and os.access(binary, os.X_OK), f"Missing tool: {binary}")
        binaries[name] = sha256_file(binary)
    return {"lean_version": version, "binaries": binaries}, prefix


def checked_hash(value):
    return isinstance(value, str) and re.fullmatch(r"[0-9a-f]{64}", value) is not None


def producer():
    return {"job_id": os.environ["GITHUB_JOB"], "runner_name": os.environ["RUNNER_NAME"]}


def validate_producer(record, *jobs):
    info = record["producer"]
    require(info["job_id"] in jobs and bool(info["runner_name"]), "Unexpected artifact producer")
    return info


def audit_files():
    files = {"statistics.json", "environment.json", "leanchecker.log"}
    for label in ("theorems", "closure", *(f"leanchecker-{module}" for module in REQUIRED_LC_MODULES)):
        files.update((f"{label}.log", f"{label}-metrics.json"))
    return sorted(files)


def file_hashes(directory, names):
    return {name: sha256_file(directory / name) for name in names}


def validate_chain(chain, stage, ident, tools=None):
    require(isinstance(chain, list) and len(chain) == STAGES.index(stage) + 1, "Incomplete build chain")
    previous = None
    for name, record in zip(STAGES, chain):
        require(record["identity"] == ident and record["stage"] == name, "Wrong source, run, attempt or stage")
        validate_producer(record, "build", name)
        require(record["parent_sha256"] == (object_hash(previous) if previous else None), "Broken parent provenance")
        require(record["olean_count"] == COUNTS[name], "Incorrect stage module count")
        for key in ("archive_sha256", "metrics_sha256", "log_sha256"):
            require(checked_hash(record[key]), f"Invalid {key}")
        for key in ("archive_bytes", "payload_bytes", "file_count"):
            require(type(record[key]) is int and record[key] > 0, f"Invalid {key}")
        require(record["upstream_mathlib_cache"] == "official", "Missing upstream cache disclosure")
        require(set(record["tools"]["binaries"]) == set(TOOLS)
                and all(checked_hash(h) for h in record["tools"]["binaries"].values()), "Invalid tool hashes")
        require("eb6cafb7290e8bd5f2937522d8d804f58f02bafc" in record["tools"]["lean_version"],
                "Unexpected toolchain in build chain")
        if tools is not None:
            require(record["tools"] == tools, "Toolchain binary mismatch")
        if previous:
            require(record["tools"] == previous["tools"], "Toolchain changed between build stages")
        previous = record
    return chain[-1]


def file_name(name):
    path = PurePosixPath(name)
    require(not path.is_absolute() and ".." not in path.parts and path.as_posix() == name,
            f"Unsafe archive path: {name}")
    require(name.startswith("lib/lean/") or
            (name.startswith("ir/") and name.endswith((".c", ".c.hash"))),
            f"Unexpected archive path: {name}")
    return path


def validate_files(names, stage):
    expected = {module.replace(".", "/") for module in stage_closures()[stage]}
    oleans = {name[len("lib/lean/"):-len(".olean")] for name in names
              if name.startswith("lib/lean/") and name.endswith(".olean")}
    require(oleans == expected, f"Incorrect {stage} olean inventory: missing={sorted(expected-oleans)[:8]}, "
            f"extra={sorted(oleans-expected)[:8]}")
    require(all(f"lib/lean/{module}.trace" in names for module in expected), "Missing module trace")


def verify_payload(path, record):
    require(path.stat().st_size == record["archive_bytes"], "Compressed artifact size mismatch")
    require(sha256_file(path) == record["archive_sha256"], "Compressed artifact digest mismatch")


def restore(directory, stage, ident, tools):
    chain = read_json(directory / "chain.json")
    record = validate_chain(chain, stage, ident, tools)
    archive = directory / "build.tar.zst"
    verify_payload(archive, record)
    require(not BUILD.exists() and not BUILD.is_symlink(), "Project build directory must be fresh")
    require(BUILD.parent.resolve() == BUILD.parent, "Unexpected project build filesystem path")
    guard([(BUILD.parent, record["payload_bytes"] + 3 * GIB)])
    BUILD.mkdir()
    names = set()
    size = 0
    with subprocess.Popen(["zstd", "-dc", str(archive)], stdout=subprocess.PIPE) as decoder:
        with tarfile.open(fileobj=decoder.stdout, mode="r|") as tar:
            for member in tar:
                path = file_name(member.name)
                require(member.isreg() and not member.issparse() and member.name not in names,
                        f"Nonregular or duplicate archive entry: {member.name}")
                names.add(member.name)
                size += member.size
                require(size <= record["payload_bytes"] and len(names) <= record["file_count"],
                        "Build archive exceeds declared inventory")
                destination = BUILD / path
                destination.parent.mkdir(parents=True, exist_ok=True)
                with tar.extractfile(member) as source, destination.open("xb") as target:
                    shutil.copyfileobj(source, target)
                os.utime(destination, (member.mtime, member.mtime))
        # Drain padding and check the decoder's exit status.
        while decoder.stdout.read(1 << 20):
            pass
        require(decoder.wait() == 0, "Build artifact decompression failed")
    require(size == record["payload_bytes"] and len(names) == record["file_count"],
            "Build archive inventory mismatch")
    validate_files(names, stage)
    return chain


def pack(directory, stage, ident, tools, parent, metrics):
    files = []
    for base in (BUILD / "lib/lean", BUILD / "ir"):
        for path in sorted(base.rglob("*")):
            require(not path.is_symlink(), f"Symlink in build output: {path}")
            if path.is_dir():
                continue
            if base.name == "ir" and not path.name.endswith((".c", ".c.hash")):
                continue
            require(path.is_file(), f"Nonregular build output: {path}")
            files.append(path)
    names = {path.relative_to(BUILD).as_posix() for path in files}
    validate_files(names, stage)
    size = sum(path.stat().st_size for path in files)
    directory.mkdir(parents=True, exist_ok=True)
    guard([(directory, size + 2 * GIB)])
    archive = directory / "build.tar.zst"
    with archive.open("xb") as stream:
        with subprocess.Popen(["zstd", "-T2", "-3", "-c"], stdin=subprocess.PIPE, stdout=stream) as encoder:
            with tarfile.open(fileobj=encoder.stdin, mode="w|", dereference=True) as tar:
                for path in files:
                    tar.add(path, arcname=path.relative_to(BUILD).as_posix(), recursive=False)
            encoder.stdin.close()
            require(encoder.wait() == 0, "Build artifact compression failed")
    chain = parent + [{
        "stage": stage, "identity": ident, "tools": tools, "producer": producer(),
        "parent_sha256": object_hash(parent[-1]) if parent else None,
        "archive_sha256": sha256_file(archive), "archive_bytes": archive.stat().st_size,
        "payload_bytes": size, "file_count": len(files), "olean_count": COUNTS[stage],
        "metrics_sha256": sha256_file(metrics),
        "log_sha256": sha256_file(metrics.parent / f"build-{stage}.log"),
        "upstream_mathlib_cache": "official",
    }]
    validate_chain(chain, stage, ident, tools)
    write_json(directory / "chain.json", chain)
    return chain


def stage_run(directory, label, *command):
    directory.mkdir(parents=True, exist_ok=True)
    metrics = directory / f"{label}-metrics.json"
    run("python3", "-B", CI / "stage_runner.py", "--stage", label,
        "--log", directory / f"{label}.log", "--metrics", metrics, "--", *command)
    return metrics


def build(stage):
    ident = identity()
    tools, _ = toolchain()
    parent = []
    if stage != "lib":
        parent = restore(WORK / "incoming", STAGES[STAGES.index(stage)-1], ident, tools)
        (WORK / "incoming/build.tar.zst").unlink()
    else:
        require(not BUILD.exists(), "Project build directory must be fresh")
    guard([(ROOT, 12 * GIB)], memory=4 * GIB, total=6 * GIB)
    evidence = WORK / "evidence"
    metrics = stage_run(evidence, f"build-{stage}", "lake", "build", TARGETS[stage])
    require(identity() == ident, "Source changed during build")
    chain = pack(WORK / "artifact", stage, ident, tools, parent, metrics)
    write_json(evidence / "chain.json", chain)


def audit():
    ident = identity()
    tools, prefix = toolchain()
    chain = restore(WORK / "incoming", "grh", ident, tools)
    (WORK / "incoming/build.tar.zst").unlink()
    guard([(ROOT, 4 * GIB)], memory=5 * GIB, total=7 * GIB)
    evidence = WORK / "evidence"
    stage_run(evidence, "theorems", "lake", "env", "lean", "verification/Statements.lean")
    shutil.copyfile(evidence / "theorems.log", ROOT / ".verification/theorems.log")
    run(prefix / "bin/lean", "-c", ROOT / ".verification/closure.c", "verification/Closure.lean")
    run(prefix / "bin/leanc", "-O2", "-o", ROOT / ".verification/closure", ROOT / ".verification/closure.c")
    stage_run(evidence, "closure", "lake", "env", ROOT / ".verification/closure", prefix,
              ROOT / ".verification", "GRH")
    run("python3", "-B", ROOT / "verification/audit.py", "graph")
    for name in ("statistics.json", "environment.json"):
        shutil.copyfile(ROOT / ".verification" / name, evidence / name)
    with (evidence / "leanchecker.log").open("w") as combined:
        for module in REQUIRED_LC_MODULES:
            guard(memory=5 * GIB, total=7 * GIB)
            label = f"leanchecker-{module}"
            stage_run(evidence, label, "lake", "env", "leanchecker", "--verbose", module)
            combined.write((evidence / f"{label}.log").read_text())
    require(identity() == ident, "Source changed during audits")
    write_json(evidence / "audit.json", {"identity": ident, "chain_sha256": object_hash(chain),
                                        "tools": tools, "status": "pass",
                                        "producer": producer(),
                                        "files": file_hashes(evidence, audit_files())})


def inspect_export(path):
    """Same complete hierarchical theorem-name check as verification/replay.py."""
    targets = {tuple(name.split(".")): name for name in REQUIRED_ROOTS}
    prefixes = {name[:i] for name in targets for i in range(1, len(name)+1)}
    labels = {name[-1].encode() for name in prefixes}
    relevant = {0: ()}
    ids, records = {}, {}
    digest = hashlib.sha256()
    with path.open("rb") as rows:
        for row in rows:
            digest.update(row)
            if b'"in":' in row and any(label in row for label in labels):
                obj = json.loads(row)
                part = obj.get("str", {})
                parent = relevant.get(part.get("pre"))
                if parent is not None:
                    name = (*parent, part.get("str"))
                    if name in prefixes:
                        relevant[obj["in"]] = name
                        if name in targets:
                            ids[obj["in"]] = targets[name]
            elif row.startswith(b'{"thm":'):
                data = json.loads(row)["thm"]
                if data["name"] in ids:
                    records[ids[data["name"]]] = {"name_id": data["name"], "type_id": data["type"],
                                                   "value_id": data["value"]}
    require(set(records) == set(REQUIRED_ROOTS), "Missing principal theorem records")
    return digest.hexdigest(), records


def validate_export(record, chain, ident):
    validate_producer(record, "export")
    require(record["identity"] == ident and record["chain_sha256"] == object_hash(chain),
            "Export is from a different build chain")
    require(record["tools"] == chain[-1]["tools"], "Export toolchain mismatch")
    require(record["module"] == "GRH" and record["roots"] == REQUIRED_ROOTS, "Incorrect export roots")
    require(record["export_exit"] == 0, "Export failed")
    require(record["export_bytes"] == LOCAL_EXPORT_BYTES and record["export_sha256"] == LOCAL_EXPORT_SHA256,
            "Export differs from the frozen expected size or SHA-256")
    expected = read_json(ROOT / "verification/receipts/replay.json")
    require(record["theorem_records"] == expected["theorem_records"], "Export theorem records mismatch")
    require(checked_hash(record["archive_sha256"]) and type(record["archive_bytes"]) is int
            and record["archive_bytes"] > 0, "Missing compressed export identity")


def export():
    ident = identity()
    tools, prefix = toolchain()
    chain = restore(WORK / "incoming", "grh", ident, tools)
    (WORK / "incoming/build.tar.zst").unlink()
    directory = WORK / "artifact"
    directory.mkdir()
    guard([(directory, 2 * LOCAL_EXPORT_BYTES + 2 * GIB)], memory=5 * GIB, total=20 * GIB)
    terms = directory / "terms.ndjson"
    start = time.monotonic()
    with terms.open("xb") as stream:
        run("lake", "env", prefix / "bin/leanexport", "GRH", "--", *REQUIRED_ROOTS, stdout=stream)
    export_seconds = time.monotonic() - start
    require(terms.stat().st_size == LOCAL_EXPORT_BYTES, "Unexpected raw export length")
    digest, records = inspect_export(terms)
    require(digest == LOCAL_EXPORT_SHA256, "Unexpected raw export SHA-256")
    compressed = directory / "terms.ndjson.zst"
    guard([(directory, LOCAL_EXPORT_BYTES + 2 * GIB)])
    run("zstd", "-T2", "-3", terms, "-o", compressed)
    terms.unlink()
    require(identity() == ident, "Source changed during export")
    record = {"identity": ident, "chain_sha256": object_hash(chain), "tools": tools, "producer": producer(),
              "module": "GRH", "roots": REQUIRED_ROOTS, "theorem_records": records,
              "export_exit": 0, "export_seconds": export_seconds,
              "export_bytes": LOCAL_EXPORT_BYTES, "export_sha256": digest,
              "archive_bytes": compressed.stat().st_size, "archive_sha256": sha256_file(compressed)}
    validate_export(record, chain, ident)
    write_json(directory / "chain.json", chain)
    write_json(directory / "export.json", record)
    write_json(WORK / "evidence/export.json", record)


def check_acceptance(text):
    matches = re.findall(r"^con-ron: accepted ([0-9,]+) declarations \(--verified\)$", text, re.M)
    require(len(matches) == 1 and int(matches[0].replace(",", "")) == EXPECTED_CON_RON_DECLARATIONS,
            "Missing exact verified-kernel acceptance count")


def replay():
    ident = identity()
    tools, prefix = toolchain()
    require(not (ROOT / ".lake").exists(), "Replay must start without Lean project libraries")
    directory = WORK / "incoming"
    chain = read_json(directory / "chain.json")
    validate_chain(chain, "grh", ident, tools)
    record = read_json(directory / "export.json")
    validate_export(record, chain, ident)
    compressed = directory / "terms.ndjson.zst"
    verify_payload(compressed, record)
    guard([(directory, LOCAL_EXPORT_BYTES + 2 * GIB)], memory=5 * GIB, total=20 * GIB)
    terms = directory / "terms.ndjson"
    with subprocess.Popen(["zstd", "-dc", str(compressed)], stdout=subprocess.PIPE) as decoder:
        with terms.open("xb") as stream:
            size = 0
            while block := decoder.stdout.read(8 << 20):
                size += len(block)
                require(size <= LOCAL_EXPORT_BYTES, "Oversized decompressed export")
                stream.write(block)
        require(decoder.wait() == 0 and size == LOCAL_EXPORT_BYTES, "Export decompression failed")
    require(sha256_file(terms) == LOCAL_EXPORT_SHA256, "Decompressed export hash mismatch")
    compressed.unlink()
    for variable in ("LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT"):
        os.environ.pop(variable, None)
    evidence = WORK / "evidence"
    guard(memory=5 * GIB, total=20 * GIB)
    metrics = stage_run(evidence, "con-ron", prefix / "bin/con-ron", "--verified", "--jobs=4", terms)
    check_acceptance((evidence / "con-ron.log").read_text())
    require(sha256_file(terms) == LOCAL_EXPORT_SHA256, "Export changed during replay")
    require(identity() == ident, "Source changed during replay")
    write_json(evidence / "replay.json", {"identity": ident, "tools": tools, "export_record_sha256": object_hash(record),
                                         "producer": producer(),
                                         "kernel_mode": "verified", "accepted_declarations": EXPECTED_CON_RON_DECLARATIONS,
                                         "replay_exit": 0, "metrics_sha256": sha256_file(metrics),
                                         "log_sha256": sha256_file(evidence / "con-ron.log")})


def check_metrics(path, label, command=None):
    metrics = read_json(path)
    require(metrics["exit_code"] == 0 and metrics["stage"] == label, f"Failed or mislabelled metrics: {path}")
    if command is not None:
        require(metrics["command"] == command, f"Wrong command: {path}")


def certify_full(directory, ident, results):
    required_jobs = ("preflight", *STAGES, "audit", "export", "replay", "download")
    require(set(results) == set(required_jobs) and all(results[job] == "success" for job in required_jobs),
            f"Full reproduction jobs did not all succeed: {results}")
    require(read_json(directory / "preflight/identity.json") == ident, "Preflight identity mismatch")
    previous = []
    for stage in STAGES:
        evidence = directory / stage
        chain = read_json(evidence / "chain.json")
        record = validate_chain(chain, stage, ident)
        require(chain[:-1] == previous, "Build evidence disagrees with consumed parent chain")
        metrics = evidence / f"build-{stage}-metrics.json"
        require(sha256_file(metrics) == record["metrics_sha256"], "Build metrics digest mismatch")
        require(sha256_file(evidence / f"build-{stage}.log") == record["log_sha256"], "Build log digest mismatch")
        check_metrics(metrics, f"build-{stage}", ["lake", "build", TARGETS[stage]])
        previous = chain
    audit_dir = directory / "audit"
    audit_record = read_json(audit_dir / "audit.json")
    require(audit_record == {"identity": ident, "chain_sha256": object_hash(chain),
                             "tools": record["tools"], "status": "pass",
                             "producer": validate_producer(audit_record, "audit"),
                             "files": file_hashes(audit_dir, audit_files())}, "Audit provenance mismatch")
    env = read_json(audit_dir / "environment.json")
    pins = {pkg["name"]: pkg["rev"] for pkg in read_json(ROOT / "lake-manifest.json")["packages"]}
    require(env["packages"] == pins and env["lean"] == record["tools"]["lean_version"], "Audit environment mismatch")
    theorem_info = parse_theorems_log(audit_dir / "theorems.log")
    require(all(axioms == AXIOMS for axioms in theorem_info["axioms_by_root"].values()), "Printed axiom mismatch")
    check_metrics(audit_dir / "theorems-metrics.json", "theorems", ["lake", "env", "lean", "verification/Statements.lean"])
    check_metrics(audit_dir / "closure-metrics.json", "closure")
    stats = read_json(audit_dir / "statistics.json")
    expected_scope = read_json(ROOT / "verification/receipts/core-scope.json")
    for key in ("roots", "transitive_declarations", "local_reachable", "local_module_declarations",
                "proof_source_files", "proof_source_lines", "axioms", "graph_sha256"):
        require(stats[key] == expected_scope[key], f"Closure mismatch: {key}")
    parse_leanchecker(audit_dir)
    for module in REQUIRED_LC_MODULES:
        label = f"leanchecker-{module}"
        check_metrics(audit_dir / f"{label}-metrics.json", label, ["lake", "env", "leanchecker", "--verbose", module])
        require(f"replaying {module}" in (audit_dir / f"{label}.log").read_text(), f"Missing replay: {module}")
    export_record = read_json(directory / "export/export.json")
    validate_export(export_record, chain, ident)
    replay_dir = directory / "replay"
    replay_record = read_json(replay_dir / "replay.json")
    metrics = replay_dir / "con-ron-metrics.json"
    require(replay_record == {"identity": ident, "tools": record["tools"], "export_record_sha256": object_hash(export_record),
                              "producer": validate_producer(replay_record, "replay"),
                              "kernel_mode": "verified", "accepted_declarations": EXPECTED_CON_RON_DECLARATIONS,
                              "replay_exit": 0, "metrics_sha256": sha256_file(metrics),
                              "log_sha256": sha256_file(replay_dir / "con-ron.log")}, "Replay provenance mismatch")
    check_metrics(metrics, "con-ron")
    command = read_json(metrics)["command"]
    require(Path(command[0]).name == "con-ron" and command[1:3] == ["--verified", "--jobs=4"]
            and len(command) == 4 and Path(command[3]).name == "terms.ndjson", "Wrong Rust replay command")
    check_acceptance((replay_dir / "con-ron.log").read_text())
    return {"status": "pass", "mode": "full-reproduction", "identity": ident,
            "build_chain": chain, "closure": stats, "export": export_record, "replay": replay_record,
            "upstream_mathlib_cache_used": True}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("action", choices=("dag", "preflight", "receipt-only", "build", "audit", "export", "replay", "certify"))
    parser.add_argument("--stage", choices=STAGES)
    parser.add_argument("--results")
    args = parser.parse_args()
    os.chdir(ROOT)
    WORK.mkdir(parents=True, exist_ok=True)
    for variable in ("LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT"):
        os.environ.pop(variable, None)
    if args.action == "dag":
        print(json.dumps({stage: len(modules) for stage, modules in stage_closures().items()}))
    elif args.action in ("preflight", "receipt-only"):
        ident = identity()
        write_json(WORK / "evidence/identity.json", ident)
        if args.action == "receipt-only":
            write_json(WORK / "evidence/receipt-only.json",
                       {"status": "pass", "mode": "receipt-only", "live_reproduction": False, "identity": ident})
    elif args.action == "build":
        build(args.stage)
    elif args.action == "certify":
        report = WORK / "certification.json"
        try:
            write_json(report, certify_full(WORK / "downloaded", identity(), json.loads(args.results)))
        except (Exception, SystemExit) as exc:
            write_json(report, {"status": "fail", "mode": "full-reproduction", "error": str(exc)})
            raise
    else:
        {"audit": audit, "export": export, "replay": replay}[args.action]()


if __name__ == "__main__":
    main()
