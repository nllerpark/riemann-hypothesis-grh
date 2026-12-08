#!/usr/bin/env python3
"""Verify that the frozen v1.1.0 mathematical source tree is byte-for-byte intact.

Infrastructure-only commits may modify CI workflows, scripts, and CI docs, but
must never alter any mathematical Lean source, theorem statement, build pin, or
core verification program recorded in verification/receipts/checked-inputs.sha256.
"""
import argparse
import hashlib
import json
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
CHECKED_INPUTS = ROOT / "verification/receipts/checked-inputs.sha256"
RECEIPT_PROVENANCE = ROOT / "verification/receipts/receipt-provenance.json"

CORE_VERIFIER_FILES = {
    "GRH.lean",
    "lean-toolchain",
    "lakefile.toml",
    "lake-manifest.json",
    "verify.sh",
    "verification/Closure.lean",
    "verification/SourceHashes.lean",
    "verification/Statements.lean",
    "verification/audit.py",
    "verification/replay.py",
}


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def sha256_file(path: Path) -> str:
    return sha256_bytes(path.read_bytes())


def git_head() -> str:
    try:
        return subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=ROOT, text=True).strip()
    except Exception:
        return "unknown"


def main() -> None:
    parser = argparse.ArgumentParser(description="Verify frozen v1.1.0 mathematical source tree.")
    parser.add_argument("--out", type=Path, default=None, help="Optional JSON report output path.")
    args = parser.parse_args()

    if not CHECKED_INPUTS.is_file() or not RECEIPT_PROVENANCE.is_file():
        raise SystemExit("Missing frozen baseline receipts (checked-inputs.sha256 or receipt-provenance.json)")

    prov = json.loads(RECEIPT_PROVENANCE.read_text())
    expected_list_sha = prov["input_list_sha256"]
    actual_list_sha = sha256_file(CHECKED_INPUTS)
    if actual_list_sha != expected_list_sha:
        raise SystemExit(
            f"checked-inputs.sha256 digest mismatch: expected {expected_list_sha}, got {actual_list_sha}"
        )

    expected_entries: dict[str, str] = {}
    for line in CHECKED_INPUTS.read_text().splitlines():
        if not line.strip():
            continue
        digest, rel = line.split("  ", 1)
        if rel in expected_entries:
            raise SystemExit(f"Duplicate entry in checked-inputs.sha256: {rel}")
        expected_entries[rel] = digest

    # Enumerate actual mathematical source files in src/ and OrbitalMasses/
    live_sources = {
        p.relative_to(ROOT).as_posix()
        for top in ("src", "OrbitalMasses")
        for p in (ROOT / top).rglob("*")
        if p.is_file()
    }
    expected_files = live_sources | CORE_VERIFIER_FILES
    if set(expected_entries) != expected_files:
        added = sorted(expected_files - set(expected_entries))
        removed = sorted(set(expected_entries) - expected_files)
        raise SystemExit(f"Frozen mathematical file set changed: added={added[:10]}, removed={removed[:10]}")

    mismatches = []
    canonical_lines = []
    math_lean_lines = []
    for rel in sorted(expected_entries):
        actual = sha256_file(ROOT / rel)
        if actual != expected_entries[rel]:
            mismatches.append({"path": rel, "expected": expected_entries[rel], "actual": actual})
        canonical_lines.append(f"{actual}  {rel}\n")
        if rel.endswith(".lean") and (rel.startswith(("src/", "OrbitalMasses/")) or rel == "GRH.lean"):
            math_lean_lines.append(f"{actual}  {rel}\n")

    if mismatches:
        raise SystemExit(f"Frozen mathematical source mismatch ({len(mismatches)} files): {mismatches[:5]}")

    lockfile_sha = sha256_bytes(
        (ROOT / "lakefile.toml").read_bytes() + b"\n" + (ROOT / "lake-manifest.json").read_bytes()
    )
    manifest = json.loads((ROOT / "lake-manifest.json").read_text())
    mathlib_rev = next((p["rev"] for p in manifest.get("packages", []) if p.get("name") == "mathlib"), "unknown")

    report = {
        "status": "pass",
        "git_commit": git_head(),
        "checked_input_count": len(expected_entries),
        "math_lean_file_count": len(math_lean_lines),
        "input_list_sha256": actual_list_sha,
        "frozen_inputs_tree_sha256": sha256_bytes("".join(canonical_lines).encode()),
        "math_source_tree_sha256": sha256_bytes("".join(math_lean_lines).encode()),
        "lean_toolchain": (ROOT / "lean-toolchain").read_text().strip(),
        "mathlib_rev": mathlib_rev,
        "lockfile_sha256": lockfile_sha,
        "lakefile_sha256": sha256_file(ROOT / "lakefile.toml"),
        "lake_manifest_sha256": sha256_file(ROOT / "lake-manifest.json"),
    }

    if args.out is not None:
        args.out.parent.mkdir(parents=True, exist_ok=True)
        args.out.write_text(json.dumps(report, indent=2) + "\n")

    print(
        f"Source freeze verified: {report['checked_input_count']} frozen inputs "
        f"({report['math_lean_file_count']} Lean modules), "
        f"math_source_tree_sha256={report['math_source_tree_sha256']}"
    )


if __name__ == "__main__":
    main()
