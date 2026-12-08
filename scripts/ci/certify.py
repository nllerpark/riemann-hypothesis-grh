#!/usr/bin/env python3
"""Fail-closed final certification generator for external GRH verification.

Succeeds ONLY when every mandatory stage succeeded and every verification
receipt, provenance record, theorem statement, axiom closure, kernel replay,
and source integrity check passes live inspection.
"""
import argparse
import datetime
import json
import os
import re
from pathlib import Path

ALLOWED_AXIOMS = {"Classical.choice", "Quot.sound", "propext"}
REQUIRED_ROOTS = [
    "OrbitalMasses.riemannHypothesis",
    "OrbitalMasses.generalizedRiemannHypothesis",
]


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise SystemExit(f"CERTIFICATION FAILED: {msg}")


def load_json(path: Path) -> dict:
    require(path.is_file(), f"Missing required JSON artifact: {path}")
    return json.loads(path.read_text())


def parse_theorems_log(path: Path) -> dict:
    require(path.is_file(), f"Missing theorems.log: {path}")
    text = path.read_text()
    require("sorryAx" not in text, "Forbidden sorryAx detected in theorems.log")
    require("OrbitalMasses.riemannHypothesis : RiemannHypothesis" in text, "Missing RH theorem signature")
    require(
        "OrbitalMasses.generalizedRiemannHypothesis : DirichletLZerosOnLine" in text,
        "Missing Dirichlet GRH theorem signature",
    )

    axiom_sets = {}
    for root in REQUIRED_ROOTS:
        m = re.search(rf"'{re.escape(root)}' depends on axioms: \[([^\]]+)\]", text)
        require(m is not None, f"Missing axiom audit line for {root}")
        axioms = sorted(a.strip() for a in m.group(1).split(",") if a.strip())
        require(set(axioms) <= ALLOWED_AXIOMS, f"Unauthorized axioms for {root}: {axioms}")
        axiom_sets[root] = axioms

    return {"verified_roots": REQUIRED_ROOTS, "axioms_by_root": axiom_sets}


def parse_leanchecker_log(path: Path) -> dict:
    require(path.is_file(), f"Missing leanchecker.log: {path}")
    text = path.read_text()
    for mod in ("GRH", "OrbitalMasses.RiemannHypothesis", "OrbitalMasses.GeneralizedRiemannHypothesis"):
        require(f"replaying {mod}" in text, f"leanchecker.log missing module replay: {mod}")
    return {"passed": True, "replayed_modules": ["GRH", "OrbitalMasses.RiemannHypothesis", "OrbitalMasses.GeneralizedRiemannHypothesis"]}


def main() -> None:
    parser = argparse.ArgumentParser(description="Fail-closed final certification.")
    parser.add_argument("--artifacts-dir", type=Path, required=True)
    parser.add_argument("--preflight-result", required=True)
    parser.add_argument("--stage1-result", required=True)
    parser.add_argument("--stage2-result", required=True)
    parser.add_argument("--resume-run-id", default="")
    parser.add_argument("--out-json", type=Path, required=True)
    parser.add_argument("--out-md", type=Path, required=True)
    args = parser.parse_args()

    # 1. Fail-closed job result checks
    require(args.preflight_result == "success", f"preflight did not succeed: {args.preflight_result}")
    if args.resume_run_id:
        require(
            args.stage1_result in ("success", "skipped"),
            f"stage-1-lib invalid state under resume_run_id: {args.stage1_result}",
        )
    else:
        require(args.stage1_result == "success", f"stage-1-lib did not succeed: {args.stage1_result}")
    require(args.stage2_result == "success", f"stage-2-grh-verify did not succeed: {args.stage2_result}")

    ad = args.artifacts_dir
    source_integrity = load_json(ad / "preflight-receipts/source-integrity.json")
    require(source_integrity.get("status") == "pass", "Source freeze check did not pass")
    require(source_integrity.get("checked_input_count") == 1261, "Unexpected frozen input count")

    stage1_prov = load_json(ad / "stage-2-receipts/consumed-stage-1-provenance.json")
    stage2_env = load_json(ad / "stage-2-receipts/environment.json")
    stage2_stats = load_json(ad / "stage-2-receipts/statistics.json")
    stage2_build_metrics = load_json(ad / "stage-2-receipts/stage-2-build-metrics.json")
    stage2_lc_metrics = load_json(ad / "stage-2-receipts/stage-2-leanchecker-metrics.json")

    stage1_metrics_path = ad / "stage-1-receipts/stage-1-build-metrics.json"
    stage1_metrics = load_json(stage1_metrics_path) if stage1_metrics_path.is_file() else None

    # 2. Cross-check provenance consistency across stages
    require(
        stage1_prov["math_source_tree_sha256"] == source_integrity["math_source_tree_sha256"],
        "Stage 1 source tree digest disagrees with preflight",
    )
    require(
        stage1_prov["lean_toolchain"] == source_integrity["lean_toolchain"],
        "Stage 1 toolchain disagrees with preflight",
    )
    require(
        stage1_prov["mathlib_rev"] == source_integrity["mathlib_rev"],
        "Stage 1 Mathlib revision disagrees with preflight",
    )
    require(
        stage2_env.get("packages", {}).get("mathlib") == source_integrity["mathlib_rev"],
        "Stage 2 Mathlib revision disagrees with pinned lockfile",
    )

    # 3. Theorem statements, axiom closure, dependency graph, and native kernel check
    theorems_info = parse_theorems_log(ad / "stage-2-receipts/theorems.log")
    leanchecker_info = parse_leanchecker_log(ad / "stage-2-receipts/leanchecker.log")

    live_axioms = sorted(stage2_stats.get("axioms", []))
    require(set(live_axioms) <= ALLOWED_AXIOMS, f"Unauthorized axioms in closure graph: {live_axioms}")
    require("sorryAx" not in live_axioms, "sorryAx found in closure graph")
    require(stage2_stats.get("roots") == REQUIRED_ROOTS, f"Unexpected roots: {stage2_stats.get('roots')}")
    require(stage2_stats.get("transitive_declarations", 0) > 0, "Empty transitive closure")
    require(stage2_build_metrics.get("exit_code") == 0, "Stage 2 build exit_code != 0")
    require(stage2_lc_metrics.get("exit_code") == 0, "Stage 2 leanchecker exit_code != 0")

    # Optional con-ron replay receipt (present in kernel-replay workflow)
    replay_path = ad / "stage-2-receipts/replay.json"
    con_ron_info = None
    if replay_path.is_file():
        replay = load_json(replay_path)
        require(replay.get("export_exit") == 0 and replay.get("replay_exit") == 0, "con-ron replay failed")
        require(replay.get("kernel_mode") == "verified", "con-ron not in verified mode")
        con_ron_info = {
            "passed": True,
            "kernel_mode": replay["kernel_mode"],
            "accepted_declarations": replay["accepted_declarations"],
            "export_bytes": replay["export_bytes"],
            "export_sha256": replay["export_sha256"],
            "export_seconds": replay["export_seconds"],
            "con_ron_seconds": replay["con_ron_seconds"],
        }

    repo = os.environ.get("GITHUB_REPOSITORY", "nllerpark/riemann-hypothesis-grh")
    run_id = os.environ.get("GITHUB_RUN_ID", "local")
    run_url = f"https://github.com/{repo}/actions/runs/{run_id}"

    report = {
        "schema": "grh-external-certification-report/v1",
        "certified": True,
        "certified_utc": datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "workflow_run_id": run_id,
        "workflow_run_url": run_url,
        "ci_infrastructure_commit": os.environ.get("GITHUB_SHA", source_integrity["git_commit"]),
        "math_source_freeze": {
            "status": source_integrity["status"],
            "checked_input_count": source_integrity["checked_input_count"],
            "math_lean_file_count": source_integrity["math_lean_file_count"],
            "math_source_tree_sha256": source_integrity["math_source_tree_sha256"],
            "frozen_inputs_tree_sha256": source_integrity["frozen_inputs_tree_sha256"],
            "input_list_sha256": source_integrity["input_list_sha256"],
        },
        "toolchain_and_dependencies": {
            "lean_toolchain": source_integrity["lean_toolchain"],
            "lean_version": stage2_env.get("lean"),
            "mathlib_rev": source_integrity["mathlib_rev"],
            "lockfile_sha256": source_integrity["lockfile_sha256"],
            "upstream_mathlib_cache_used": True,
            "upstream_mathlib_cache_note": "Official pinned Mathlib oleans fetched from cache.mathlib.org; all 1,250 project Lean modules compiled externally from frozen source.",
        },
        "external_runner_environment": {
            "runner_os": stage1_prov["runner_os"],
            "runner_arch": stage1_prov["runner_arch"],
            "runner_environment": stage1_prov.get("runner_environment", "github-hosted"),
            "stage1_origin_run_id": stage1_prov["workflow_run_id"],
            "stage1_origin_job_id": stage1_prov["job_id"],
            "resumed_from_run_id": args.resume_run_id or None,
        },
        "verified_theorems": theorems_info,
        "dependency_closure": {
            "proof_source_files": stage2_stats["proof_source_files"],
            "proof_source_lines": stage2_stats["proof_source_lines"],
            "local_module_declarations": stage2_stats["local_module_declarations"],
            "local_reachable": stage2_stats["local_reachable"],
            "transitive_declarations": stage2_stats["transitive_declarations"],
            "axioms": live_axioms,
            "graph_sha256": stage2_stats["graph_sha256"],
        },
        "kernel_checkers": {
            "leanchecker": leanchecker_info,
            "con_ron": con_ron_info,
        },
        "durations_seconds": {
            "stage_1_lib_build": stage1_metrics["elapsed_seconds"] if stage1_metrics else None,
            "stage_2_grh_build": stage2_build_metrics["elapsed_seconds"],
            "stage_2_leanchecker": stage2_lc_metrics["elapsed_seconds"],
        },
        "artifact_digests": {
            "stage_1_lib_archive_sha256": stage1_prov["artifact_sha256"],
            "stage_1_lib_archive_bytes": stage1_prov["artifact_bytes"],
        },
        "disclaimer": (
            "External CI verification confirms independent machine reproducibility of the Lean 4 "
            "formalization from frozen source. It does not constitute independent mathematical peer review."
        ),
    }

    args.out_json.parent.mkdir(parents=True, exist_ok=True)
    args.out_json.write_text(json.dumps(report, indent=2) + "\n")

    s1_dur = f"{report['durations_seconds']['stage_1_lib_build']:.1f} s" if stage1_metrics else f"reused from run {args.resume_run_id}"
    con_ron_line = (
        f"Passed (`--verified`, {con_ron_info['accepted_declarations']:,} declarations, SHA-256 `{con_ron_info['export_sha256']}`)"
        if con_ron_info
        else "Not run in this workflow (available via manual `Independent Kernel Replay` workflow)"
    )

    md = f"""# External CI Verification Certification Report

- **Status:** CERTIFIED (fail-closed)
- **Certified UTC:** `{report['certified_utc']}`
- **Workflow Run:** {run_url}
- **CI Infrastructure Commit:** `{report['ci_infrastructure_commit']}`
- **Mathematical Source Tree SHA-256:** `{report['math_source_freeze']['math_source_tree_sha256']}`
- **Frozen Inputs Verified:** {report['math_source_freeze']['checked_input_count']} / 1261 (`{report['math_source_freeze']['math_lean_file_count']}` Lean modules)

## Toolchain & Runner Environment

- **Lean:** `{report['toolchain_and_dependencies']['lean_version']}` (`{report['toolchain_and_dependencies']['lean_toolchain']}`)
- **Mathlib:** `{report['toolchain_and_dependencies']['mathlib_rev']}` (official pinned cache used for upstream Mathlib; all 1,250 project modules compiled on external ephemeral runners)
- **External Runner:** `{report['external_runner_environment']['runner_os']}` / `{report['external_runner_environment']['runner_arch']}` (`{report['external_runner_environment']['runner_environment']}`)
- **Stage 1 Artifact Provenance:** run `{stage1_prov['workflow_run_id']}`, job `{stage1_prov['job_id']}`, SHA-256 `{stage1_prov['artifact_sha256']}` ({stage1_prov['artifact_bytes']:,} bytes)

## Verified Theorems, Axioms & Kernel Checks

- **Riemann Hypothesis:** `OrbitalMasses.riemannHypothesis : RiemannHypothesis` — axioms `{theorems_info['axioms_by_root']['OrbitalMasses.riemannHypothesis']}`
- **Dirichlet GRH:** `OrbitalMasses.generalizedRiemannHypothesis : DirichletLZerosOnLine` — axioms `{theorems_info['axioms_by_root']['OrbitalMasses.generalizedRiemannHypothesis']}`
- **`sorryAx` dependencies:** `0`
- **Transitive closure:** `{stage2_stats['transitive_declarations']:,}` declarations (`{stage2_stats['local_reachable']:,}` local reachable of `{stage2_stats['local_module_declarations']:,}` local declarations); graph SHA-256 `{stage2_stats['graph_sha256']}`
- **Native kernel replay (`leanchecker`):** Passed ({stage2_lc_metrics['elapsed_seconds']:.1f} s)
- **Independent Rust kernel (`con-ron`):** {con_ron_line}

## Execution Durations

| Stage | Duration |
|---|---:|
| Stage 1 (`lake build Lib`) | {s1_dur} |
| Stage 2 (`lake build GRH`) | {stage2_build_metrics['elapsed_seconds']:.1f} s |
| Stage 2 (`leanchecker`) | {stage2_lc_metrics['elapsed_seconds']:.1f} s |

> *Note:* {report['disclaimer']}
"""
    args.out_md.parent.mkdir(parents=True, exist_ok=True)
    args.out_md.write_text(md)
    print(f"Certification PASSED. Wrote {args.out_json} and {args.out_md}")


if __name__ == "__main__":
    main()
