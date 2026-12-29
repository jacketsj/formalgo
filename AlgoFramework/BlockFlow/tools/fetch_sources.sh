#!/usr/bin/env bash
# Download third-party paper sources used as proof references into briefs/sources/ (gitignored).
set -euo pipefail
here="$(cd "$(dirname "$0")/.." && pwd)"
out="$here/briefs/sources"; tmp="$(mktemp -d)"; mkdir -p "$out"
# Li, Rao, Wang: Congestion-Approximators from the Bottom Up (arXiv:2407.04976v3)
curl -sL -A "Mozilla/5.0" https://arxiv.org/e-print/2407.04976v3 -o "$tmp/lrw.tgz"
mkdir -p "$tmp/lrw" && tar -xzf "$tmp/lrw.tgz" -C "$tmp/lrw"
{ sed -n 40,59p "$tmp/lrw/body.tex"; sed -n 60,241p "$tmp/lrw/body.tex"; } > "$out/LRW25_sec3_4.tex.txt"
sed -n 242,600p "$tmp/lrw/body.tex" > "$out/LRW25_sec5_6.tex.txt"
cp "$tmp/lrw/appendix.tex" "$out/LRW25_appendix.tex.txt"
rm -rf "$tmp"; echo "fetched into $out"
