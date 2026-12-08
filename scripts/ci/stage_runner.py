#!/usr/bin/env python3
"""Run a CI stage command with real-time streamed output, persistent logs, and telemetry.

Never conceals non-zero exit codes. Emits periodic CPU/memory/disk/progress lines
and writes a machine-readable JSON timing/metrics summary.
"""
import argparse
import datetime
import json
import os
import re
import shutil
import subprocess
import sys
import threading
import time
from pathlib import Path

BUILT_RE = re.compile(r"\[(\d+)/(\d+)\]\s+Built\s+([A-Za-z0-9_.]+)\s+\(([^)]+)\)")


def utc_now() -> str:
    return datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


def read_mem_mb() -> tuple[float | None, float | None]:
    meminfo = Path("/proc/meminfo")
    if not meminfo.is_file():
        return None, None
    vals = {}
    for line in meminfo.read_text().splitlines():
        parts = line.split()
        if len(parts) >= 2:
            vals[parts[0].rstrip(":")] = int(parts[1])
    total = vals.get("MemTotal")
    avail = vals.get("MemAvailable")
    if total is None or avail is None:
        return None, None
    return round((total - avail) / 1024.0, 1), round(total / 1024.0, 1)


def read_load() -> str:
    try:
        l1, l5, l15 = os.getloadavg()
        return f"{l1:.2f}/{l5:.2f}/{l15:.2f}"
    except Exception:
        return "n/a"


def main() -> None:
    parser = argparse.ArgumentParser(description="Observable CI stage runner.")
    parser.add_argument("--stage", required=True, help="Stage identifier.")
    parser.add_argument("--log", type=Path, required=True, help="Persistent log file path.")
    parser.add_argument("--metrics", type=Path, required=True, help="Metrics JSON output path.")
    parser.add_argument("--telemetry-interval", type=int, default=120, help="Seconds between telemetry lines.")
    parser.add_argument("cmd", nargs=argparse.REMAINDER, help="Command to execute (after --).")
    args = parser.parse_args()

    cmd = args.cmd
    if cmd and cmd[0] == "--":
        cmd = cmd[1:]
    if not cmd:
        raise SystemExit("No command supplied after --")

    args.log.parent.mkdir(parents=True, exist_ok=True)
    args.metrics.parent.mkdir(parents=True, exist_ok=True)

    start_iso = utc_now()
    t0 = time.monotonic()
    state = {
        "modules_built": 0,
        "last_index": None,
        "total_targets": None,
        "last_module": None,
        "first_module_index": None,
        "done": False,
    }
    lock = threading.Lock()

    print(f"[{start_iso}] === STAGE START: {args.stage} ===", flush=True)
    print(f"[{start_iso}] Command: {' '.join(cmd)}", flush=True)

    def telemetry_loop() -> None:
        while True:
            time.sleep(args.telemetry_interval)
            with lock:
                if state["done"]:
                    return
                elapsed = time.monotonic() - t0
                used_mb, total_mb = read_mem_mb()
                disk = shutil.disk_usage(".")
                free_gb = disk.free / (1024**3)
                mem_s = f"{used_mb:.0f}/{total_mb:.0f} MiB" if used_mb is not None else "n/a"
                eta_s = ""
                if (
                    state["last_index"] is not None
                    and state["total_targets"] is not None
                    and state["first_module_index"] is not None
                ):
                    prog = state["last_index"] - state["first_module_index"]
                    rem = state["total_targets"] - state["last_index"]
                    if prog > 5 and rem > 0:
                        est_rem_min = (elapsed / prog) * rem / 60.0
                        eta_s = f", est_rem~{est_rem_min:.1f}m"
                prog_s = (
                    f"{state['last_index']}/{state['total_targets']} ({state['last_module']})"
                    if state["last_index"] is not None
                    else f"{state['modules_built']} built"
                )
                print(
                    f"[{utc_now()}] [telemetry:{args.stage}] elapsed={elapsed/60:.1f}m "
                    f"load={read_load()} mem={mem_s} disk_free={free_gb:.1f}GiB "
                    f"progress={prog_s}{eta_s}",
                    flush=True,
                )

    t_thread = threading.Thread(target=telemetry_loop, daemon=True)
    t_thread.start()

    with args.log.open("w", encoding="utf-8", buffering=1) as log_fp:
        proc = subprocess.Popen(
            cmd,
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            text=True,
            encoding="utf-8",
            errors="replace",
            bufsize=1,
        )
        assert proc.stdout is not None
        for line in proc.stdout:
            sys.stdout.write(line)
            sys.stdout.flush()
            log_fp.write(line)
            m = BUILT_RE.search(line)
            if m:
                idx, tot, mod = int(m.group(1)), int(m.group(2)), m.group(3)
                with lock:
                    state["modules_built"] += 1
                    if state["first_module_index"] is None:
                        state["first_module_index"] = idx
                    state["last_index"] = idx
                    state["total_targets"] = tot
                    state["last_module"] = mod
        rc = proc.wait()

    with lock:
        state["done"] = True

    elapsed = round(time.monotonic() - t0, 3)
    end_iso = utc_now()
    used_mb, total_mb = read_mem_mb()
    disk = shutil.disk_usage(".")

    metrics = {
        "stage": args.stage,
        "command": cmd,
        "started_utc": start_iso,
        "finished_utc": end_iso,
        "elapsed_seconds": elapsed,
        "exit_code": rc,
        "modules_built": state["modules_built"],
        "last_target_index": state["last_index"],
        "total_targets": state["total_targets"],
        "last_module": state["last_module"],
        "end_mem_used_mib": used_mb,
        "end_mem_total_mib": total_mb,
        "end_disk_free_gib": round(disk.free / (1024**3), 2),
        "log_file": str(args.log),
    }
    args.metrics.write_text(json.dumps(metrics, indent=2) + "\n")
    print(
        f"[{end_iso}] === STAGE END: {args.stage} exit={rc} elapsed={elapsed:.1f}s ({elapsed/60:.1f}m) ===",
        flush=True,
    )
    sys.exit(rc)


if __name__ == "__main__":
    main()
