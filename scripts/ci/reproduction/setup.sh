#!/usr/bin/env bash
set -euo pipefail
unset LEAN_PATH LEAN_SRC_PATH LEAN_SYSROOT
export PYTHONDONTWRITEBYTECODE=1

test "${RUNNER_ENVIRONMENT:-}" = github-hosted
test "${RUNNER_OS:-}" = Linux
test "${RUNNER_ARCH:-}" = X64
resources=scripts/ci/reproduction/resources.py

reclaim_disk() {
  # These are unused SDKs on the ephemeral hosted image.
  if ! python3 -B -c 'import shutil,sys; sys.exit(shutil.disk_usage(".").free < 32 * 1024**3)'; then
    sudo rm -rf -- /usr/local/lib/android/sdk /usr/share/dotnet /opt/ghc \
      /usr/local/.ghcup /opt/hostedtoolcache/CodeQL /usr/local/share/boost
  fi
}

case "$1" in
  admission)
    # Test the selected heavy runner before spending hours on compilation.
    # The export and replay jobs still check their own actual capacity.
    reclaim_disk
    bash "$0" heavy "$2" 18
    ;;
  lean|libraries)
    reclaim_disk
    python3 -B "$resources" --disk "$PWD" 18 --disk "$RUNNER_TEMP" 2
    command -v zstd >/dev/null || (sudo apt-get update -qq && sudo apt-get install -y -qq zstd)
    tmp=$(mktemp -d "$RUNNER_TEMP/grh-elan.XXXXXX")
    curl -fsSL --retry 3 https://github.com/leanprover/elan/releases/download/v4.2.4/elan-x86_64-unknown-linux-gnu.tar.gz -o "$tmp/elan.tgz"
    echo "42b94d4244e8353142c456ec0e4ca6528fd898a6c604d4059f494e706e431f63  $tmp/elan.tgz" | sha256sum -c -
    tar -xzf "$tmp/elan.tgz" -C "$tmp"
    "$tmp/elan-init" -y --default-toolchain none
    "$HOME/.elan/bin/elan" toolchain install "$(cat lean-toolchain)"
    export PATH="$HOME/.elan/bin:$PATH"
    echo "$HOME/.elan/bin" >> "$GITHUB_PATH"
    if [[ "$1" == libraries ]]; then
      python3 -B scripts/ci/stage_runner.py --stage mathlib-cache \
        --log .verification/reproduction/setup/mathlib-cache.log \
        --metrics .verification/reproduction/setup/mathlib-cache-metrics.json \
        -- lake exe cache get
      python3 -B verification/audit.py environment
      test ! -e .lake/build
    fi
    ;;
  heavy)
    # Prefer existing capacity. Optional swap is allocated only after checking
    # the real filesystem backing the swap destination together with the workspace.
    swap_gib="$2"
    workspace_gib="$3"
    case "$swap_gib" in 0|16|24) ;; *) exit 1 ;; esac
    if python3 -B "$resources" --disk "$PWD" "$workspace_gib" --memory 5 --total 20; then
      exit 0
    fi
    if [[ "$swap_gib" != 0 ]]; then
      swap_dir="$RUNNER_TEMP"
      if mountpoint -q /mnt && python3 -B "$resources" --disk /mnt "$swap_gib" --disk "$PWD" "$workspace_gib"; then
        swap_dir=/mnt
      fi
      python3 -B "$resources" --disk "$swap_dir" "$swap_gib" --disk "$PWD" "$workspace_gib" --memory 5
      swapfile="$swap_dir/grh-reproduction-${GITHUB_RUN_ID}-${GITHUB_RUN_ATTEMPT}-${GITHUB_JOB}.swap"
      test ! -e "$swapfile"
      sudo fallocate -l "${swap_gib}G" "$swapfile"
      sudo chmod 600 "$swapfile"
      sudo mkswap "$swapfile"
      sudo swapon "$swapfile"
    fi
    python3 -B "$resources" --disk "$PWD" "$workspace_gib" --memory 5 --total 20
    ;;
  *) echo "Unknown setup phase: $1" >&2; exit 1 ;;
esac
