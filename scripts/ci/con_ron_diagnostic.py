#!/usr/bin/env python3
"""Diagnostic runner for independent con-ron (--verified) kernel replay.

Runs leanexport + con-ron --verified --jobs=<N> --progress=<stride> with
live stderr streaming and 30s host + process telemetry (RSS, SwapUsed,
swap-in/out rates, CPU user/sys/iowait, and free disk).
"""
import argparse
import datetime
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import threading
import time
from pathlib import Path

ROOTS = [
    "OrbitalMasses.riemannHypothesis",
    "OrbitalMasses.generalizedRiemannHypothesis",
]
EXPECTED_DECLARATIONS = 219149
LOCAL_EXPORT_BYTES = 4570728561
LOCAL_EXPORT_SHA256 = "97368e69364790e4453e4ab076245e3cc4ea6a23c2deea6c0e5c5ec3962d5647"


def utc_now() -> str:
    return datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


def digest_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for block in iter(lambda: f.read(8 << 20), b""):
            h.update(block)
    return h.hexdigest()


def read_meminfo() -> dict[str, int]:
    vals: dict[str, int] = {}
    p = Path("/proc/meminfo")
    if p.is_file():
        for line in p.read_text().splitlines():
            parts = line.split()
            if len(parts) >= 2 and parts[1].isdigit():
                vals[parts[0].rstrip(":")] = int(parts[1])
    return vals


def read_vmstat_swap() -> tuple[int, int]:
    pswpin = pswpout = 0
    p = Path("/proc/vmstat")
    if p.is_file():
        for line in p.read_text().splitlines():
            if line.startswith("pswpin "):
                pswpin = int(line.split()[1])
            elif line.startswith("pswpout "):
                pswpout = int(line.split()[1])
    return pswpin, pswpout


def read_cpu_ticks() -> tuple[int, int, int, int, int] | None:
    p = Path("/proc/stat")
    if not p.is_file():
        return None
    first = p.read_text().splitlines()[0].split()
    if first[0] != "cpu" or len(first) < 8:
        return None
    nums = [int(x) for x in first[1:8]]
    user = nums[0] + nums[1]
    system = nums[2] + nums[5] + nums[6]
    idle = nums[3]
    iowait = nums[4]
    total = sum(nums)
    return user, system, iowait, idle, total


def read_proc_status(pid: int | None) -> dict[str, int | None]:
    res: dict[str, int | None] = {"rss_mib": None, "swap_mib": None, "threads": None}
    if pid is None:
        return res
    p = Path(f"/proc/{pid}/status")
    if not p.is_file():
        return res
    try:
        for line in p.read_text().splitlines():
            if line.startswith("VmRSS:"):
                res["rss_mib"] = round(int(line.split()[1]) / 1024.0, 1)
            elif line.startswith("VmSwap:"):
                res["swap_mib"] = round(int(line.split()[1]) / 1024.0, 1)
            elif line.startswith("Threads:"):
                res["threads"] = int(line.split()[1])
    except Exception:
        pass
    return res


def inspect_export(terms: Path) -> tuple[str, dict]:
    targets = {tuple(name.split(".")): name for name in ROOTS}
    prefixes = {path[:k] for path in targets for k in range(1, len(path) + 1)}
    labels = {path[-1].encode() for path in prefixes}
    relevant = {0: ()}
    ids: dict[int, str] = {}
    checked: dict[str, dict[str, int]] = {}
    h = hashlib.sha256()
    with terms.open("rb") as rows:
        for row in rows:
            h.update(row)
            if b'"in":' in row and any(label in row for label in labels):
                obj = json.loads(row)
                part = obj.get("str", {})
                parent = relevant.get(part.get("pre"))
                if parent is not None:
                    path = (*parent, part.get("str"))
                    if path in prefixes:
                        relevant[obj["in"]] = path
                        if path in targets:
                            ids[obj["in"]] = targets[path]
            elif row.startswith(b'{"thm":'):
                data = json.loads(row)["thm"]
                if data["name"] in ids:
                    checked[ids[data["name"]]] = {
                        "name_id": data["name"],
                        "type_id": data["type"],
                        "value_id": data["value"],
                    }
    if set(checked) != set(ROOTS):
        raise ValueError(f"Principal theorem records absent from export: {checked}")
    return h.hexdigest(), checked


def main() -> None:
    parser = argparse.ArgumentParser(description="Diagnostic con-ron (--verified) runner.")
    parser.add_argument("--jobs", type=int, default=2)
    parser.add_argument("--progress", type=int, default=1000)
    parser.add_argument("--interval", type=int, default=30)
    parser.add_argument("--out-dir", type=Path, required=True)
    args = parser.parse_args()

    out = args.out_dir
    out.mkdir(parents=True, exist_ok=True)
    tools = Path(subprocess.check_output(["lean", "--print-prefix"], text=True).strip()) / "bin"

    help_text = subprocess.check_output([tools / "con-ron", "--help"], text=True)
    allocator_line = help_text.strip().splitlines()[-1] if help_text.strip() else "unknown"
    print(f"[{utc_now()}] con-ron binary info: {allocator_line}", flush=True)

    state = {"phase": "init", "pid": None, "done": False}
    lock = threading.Lock()
    t0 = time.monotonic()
    telemetry_path = out / "telemetry.jsonl"

    def monitor_loop() -> None:
        prev_cpu = read_cpu_ticks()
        prev_in, prev_out = read_vmstat_swap()
        prev_t = time.monotonic()
        with telemetry_path.open("a", encoding="utf-8", buffering=1) as tf:
            while True:
                time.sleep(args.interval)
                with lock:
                    if state["done"]:
                        return
                    phase = state["phase"]
                    pid = state["pid"]
                now_t = time.monotonic()
                dt = max(now_t - prev_t, 1e-6)
                mem = read_meminfo()
                ram_tot = round(mem.get("MemTotal", 0) / 1024.0, 1)
                ram_used = round((mem.get("MemTotal", 0) - mem.get("MemAvailable", 0)) / 1024.0, 1)
                swap_tot = round(mem.get("SwapTotal", 0) / 1024.0, 1)
                swap_used = round((mem.get("SwapTotal", 0) - mem.get("SwapFree", 0)) / 1024.0, 1)

                cur_in, cur_out = read_vmstat_swap()
                swpin_s = round((cur_in - prev_in) / dt, 1)
                swpout_s = round((cur_out - prev_out) / dt, 1)
                prev_in, prev_out = cur_in, cur_out

                cur_cpu = read_cpu_ticks()
                cpu_user = cpu_sys = cpu_iowait = cpu_idle = None
                if prev_cpu and cur_cpu:
                    du = cur_cpu[0] - prev_cpu[0]
                    ds = cur_cpu[1] - prev_cpu[1]
                    dw = cur_cpu[2] - prev_cpu[2]
                    di = cur_cpu[3] - prev_cpu[3]
                    dtot = max(cur_cpu[4] - prev_cpu[4], 1)
                    cpu_user = round(100.0 * du / dtot, 1)
                    cpu_sys = round(100.0 * ds / dtot, 1)
                    cpu_iowait = round(100.0 * dw / dtot, 1)
                    cpu_idle = round(100.0 * di / dtot, 1)
                prev_cpu = cur_cpu
                prev_t = now_t

                pstat = read_proc_status(pid)
                disk_free_gib = round(shutil.disk_usage(".").free / (1024**3), 2)
                try:
                    l1, l5, l15 = os.getloadavg()
                    load_s = f"{l1:.2f}/{l5:.2f}/{l15:.2f}"
                except Exception:
                    load_s = "n/a"

                sample = {
                    "utc": utc_now(),
                    "elapsed_min": round((now_t - t0) / 60.0, 2),
                    "phase": phase,
                    "pid": pid,
                    "load": load_s,
                    "ram_used_mib": ram_used,
                    "ram_total_mib": ram_tot,
                    "swap_used_mib": swap_used,
                    "swap_total_mib": swap_tot,
                    "pswpin_per_s": swpin_s,
                    "pswpout_per_s": swpout_s,
                    "proc_rss_mib": pstat["rss_mib"],
                    "proc_swap_mib": pstat["swap_mib"],
                    "proc_threads": pstat["threads"],
                    "cpu_user_pct": cpu_user,
                    "cpu_sys_pct": cpu_sys,
                    "cpu_iowait_pct": cpu_iowait,
                    "cpu_idle_pct": cpu_idle,
                    "disk_free_gib": disk_free_gib,
                }
                tf.write(json.dumps(sample) + "\n")
                print(
                    f"[{sample['utc']}] [diag:{phase}] elapsed={sample['elapsed_min']:.1f}m "
                    f"load={load_s} cpu=u:{cpu_user}%/s:{cpu_sys}%/io:{cpu_iowait}% "
                    f"ram={ram_used:.0f}/{ram_tot:.0f}MiB swap={swap_used:.0f}/{swap_tot:.0f}MiB "
                    f"swp_io=+{swpin_s}/-{swpout_s}pg/s "
                    f"proc_rss={pstat['rss_mib']}MiB proc_swp={pstat['swap_mib']}MiB thr={pstat['threads']} "
                    f"disk_free={disk_free_gib:.2f}GiB",
                    flush=True,
                )

    mon = threading.Thread(target=monitor_loop, daemon=True)
    mon.start()

    try:
        with tempfile.TemporaryDirectory(dir=out) as temp:
            terms = Path(temp) / "terms.ndjson"
            print(f"[{utc_now()}] === Phase A: leanexport GRH ===", flush=True)
            t_exp = time.monotonic()
            with terms.open("wb") as stream:
                proc = subprocess.Popen(
                    [tools / "leanexport", "GRH", "--", *ROOTS],
                    stdout=stream,
                )
                with lock:
                    state["phase"] = "leanexport"
                    state["pid"] = proc.pid
                exp_rc = proc.wait()
            export_seconds = round(time.monotonic() - t_exp, 3)
            if exp_rc != 0:
                raise SystemExit(f"leanexport failed with exit={exp_rc}")
            export_bytes = terms.stat().st_size
            print(
                f"[{utc_now()}] leanexport finished: {export_bytes:,} bytes in {export_seconds:.1f}s",
                flush=True,
            )

            print(
                f"[{utc_now()}] === Phase B: con-ron --verified --jobs={args.jobs} --progress={args.progress} ===",
                flush=True,
            )
            env = dict(os.environ)
            env.pop("LEAN_PATH", None)
            t_cr = time.monotonic()
            con_ron_log_path = out / "con-ron.log"
            lines: list[str] = []
            with con_ron_log_path.open("w", encoding="utf-8", buffering=1) as log_fp:
                proc = subprocess.Popen(
                    [
                        tools / "con-ron",
                        "--verified",
                        f"--jobs={args.jobs}",
                        f"--progress={args.progress}",
                        terms,
                    ],
                    env=env,
                    stdout=subprocess.PIPE,
                    stderr=subprocess.STDOUT,
                    text=True,
                    encoding="utf-8",
                    errors="replace",
                    bufsize=1,
                )
                with lock:
                    state["phase"] = "con-ron"
                    state["pid"] = proc.pid
                assert proc.stdout is not None
                for line in proc.stdout:
                    sys.stdout.write(line)
                    sys.stdout.flush()
                    log_fp.write(line)
                    lines.append(line)
                cr_rc = proc.wait()
            con_ron_seconds = round(time.monotonic() - t_cr, 3)
            print(
                f"[{utc_now()}] con-ron finished: exit={cr_rc} in {con_ron_seconds:.1f}s",
                flush=True,
            )
            if cr_rc != 0:
                raise SystemExit(f"con-ron failed with exit={cr_rc}")

            print(f"[{utc_now()}] === Phase C: inspect_export (SHA-256 & theorem records) ===", flush=True)
            with lock:
                state["phase"] = "inspect_export"
                state["pid"] = os.getpid()
            t_ins = time.monotonic()
            export_hash, records = inspect_export(terms)
            inspect_seconds = round(time.monotonic() - t_ins, 3)

            full_log = "".join(lines)
            accepted_m = re.search(r"accepted ([0-9,]+) declarations \(\-\-verified\)", full_log)
            if not accepted_m:
                raise SystemExit("Independent checker acceptance record missing in con-ron output")
            accepted_count = int(accepted_m.group(1).replace(",", ""))
            if accepted_count != EXPECTED_DECLARATIONS:
                raise SystemExit(
                    f"Unexpected accepted_declarations={accepted_count} (expected {EXPECTED_DECLARATIONS})"
                )

            receipt = {
                "module": "GRH",
                "jobs": args.jobs,
                "progress_stride": args.progress,
                "allocator_info": allocator_line,
                "export_seconds": export_seconds,
                "con_ron_seconds": con_ron_seconds,
                "inspect_seconds": inspect_seconds,
                "roots": ROOTS,
                "theorem_records": records,
                "accepted_declarations": accepted_count,
                "expected_declarations": EXPECTED_DECLARATIONS,
                "export_bytes": export_bytes,
                "export_sha256": export_hash,
                "matches_local_export_bytes": export_bytes == LOCAL_EXPORT_BYTES,
                "matches_local_export_sha256": export_hash == LOCAL_EXPORT_SHA256,
                "export_exit": 0,
                "replay_exit": 0,
                "kernel_mode": "verified",
                "tools": {n: digest_file(tools / n) for n in ["lean", "leanchecker", "leanexport", "con-ron"]},
            }
            (out / "diagnostic-replay.json").write_text(json.dumps(receipt, indent=2) + "\n")
            print(
                f"[{utc_now()}] Diagnostic replay PASSED: {accepted_count:,} decls, "
                f"export_sha256={export_hash} (matches_local={export_hash == LOCAL_EXPORT_SHA256})",
                flush=True,
            )
    finally:
        with lock:
            state["done"] = True


if __name__ == "__main__":
    main()
