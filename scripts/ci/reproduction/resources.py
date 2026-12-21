"""Linux hosted-runner resource checks for the experimental reproduction."""
import argparse
import json
import re
import shutil
from pathlib import Path

GIB = 1024 ** 3


def require(condition, message):
    if not condition:
        raise ValueError(message)


def unescape_mount(value):
    return re.sub(r"\\([0-7]{3})", lambda m: chr(int(m[1], 8)), value)


def cgroup_location(mountinfo, membership):
    paths = [line.split(":", 2)[2] for line in membership.splitlines()
             if line.startswith("0::")]
    require(len(paths) == 1, "A readable cgroup v2 hierarchy is required")
    path = Path(paths[0])
    matches = []
    for line in mountinfo.splitlines():
        before, after = line.split(" - ", 1)
        if after.split()[0] != "cgroup2":
            continue
        fields = before.split()
        root = Path(unescape_mount(fields[3]))
        mount = Path(unescape_mount(fields[4]))
        if path.is_relative_to(root):
            matches.append((root, mount, mount / path.relative_to(root)))
    require(matches, "Cannot resolve the current process's cgroup v2 mount")
    return max(matches, key=lambda item: len(item[0].parts))


def memory_headroom(meminfo, levels):
    available = {}
    for line in meminfo.splitlines():
        name, _, value = line.partition(":")
        if name in ("MemAvailable", "SwapFree"):
            available[name] = int(value.split()[0]) * 1024
    memory, swap = available["MemAvailable"], available["SwapFree"]
    for level in levels:
        for limit, used, kind in (("memory.max", "memory.current", "memory"),
                                  ("memory.swap.max", "memory.swap.current", "swap")):
            if level[limit] == "max":
                continue
            remainder = max(0, int(level[limit]) - int(level[used]))
            if kind == "memory":
                memory = min(memory, remainder)
            else:
                swap = min(swap, remainder)
    return memory, swap


def process_memory():
    root, mount, leaf = cgroup_location(Path("/proc/self/mountinfo").read_text(),
                                        Path("/proc/self/cgroup").read_text())
    require(leaf.is_dir(), f"Process cgroup unavailable: {leaf}")
    levels = []
    for directory in (leaf, *leaf.parents):
        require(directory.is_relative_to(mount), "Escaped cgroup mount")
        # The real root has no per-cgroup hard limit.
        if directory == mount and root == Path("/") and not (directory / "memory.max").exists():
            break
        level = {"path": str(directory)}
        for name in ("memory.max", "memory.current", "memory.swap.max", "memory.swap.current"):
            level[name] = (directory / name).read_text().strip()
        levels.append(level)
        if directory == mount:
            break
    memory, swap = memory_headroom(Path("/proc/meminfo").read_text(), levels)
    return memory, swap, levels


def disk_headroom(requests):
    """Reserve the sum of simultaneous allocations on each actual filesystem."""
    devices = {}
    for path, size in requests:
        directory = Path(path).resolve()
        require(directory.is_dir(), f"Resource destination is not a directory: {directory}")
        device = directory.stat().st_dev
        disk = devices.setdefault(device, {"paths": [], "required": 0, "free": shutil.disk_usage(directory).free})
        disk["free"] = min(disk["free"], shutil.disk_usage(directory).free)
        disk["paths"].append(str(directory))
        disk["required"] += size
    return list(devices.values())


def guard(requests=(), memory=0, total=0):
    resident, swap, levels = process_memory()
    disks = disk_headroom(requests)
    print(json.dumps({"available_memory_bytes": resident, "available_swap_bytes": swap,
                      "cgroups": levels, "filesystems": disks}, indent=2), flush=True)
    for disk in disks:
        require(disk["free"] >= disk["required"], f"Insufficient disk space: {disk}")
    require(resident >= memory, f"Insufficient effective resident memory: {resident} < {memory}")
    require(resident + swap >= total,
            f"Insufficient effective memory + swap: {resident + swap} < {total}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--disk", nargs=2, action="append", default=[], metavar=("DIRECTORY", "GIB"))
    parser.add_argument("--memory", type=int, default=0, help="Minimum available resident GiB")
    parser.add_argument("--total", type=int, default=0, help="Minimum available memory + swap GiB")
    args = parser.parse_args()
    try:
        requests = [(path, int(gib) * GIB) for path, gib in args.disk]
        guard(requests, args.memory * GIB, args.total * GIB)
    except (ValueError, OSError, KeyError) as exc:
        parser.exit(1, f"Resource guard failed: {exc}\n")


if __name__ == "__main__":
    main()
