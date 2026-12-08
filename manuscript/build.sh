#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
# Timestamp of this manuscript revision, for repeatable PDF metadata.
export SOURCE_DATE_EPOCH=1796688000 FORCE_SOURCE_DATE=1 TZ=UTC
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
latexmk -lualatex -interaction=nonstopmode -halt-on-error -outdir="$tmp" main.tex
if grep -E 'undefined references|undefined citations|multiply defined|Missing character:|Overfull .[hv]box' "$tmp/main.log"; then exit 1; fi
cp "$tmp/main.pdf" main.pdf
