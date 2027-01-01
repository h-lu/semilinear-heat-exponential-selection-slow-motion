#!/bin/sh
# Compile in scratch directories with fresh personal TeX configuration.
set -eu
cd "$(dirname "$0")"
root=$(pwd -P)
mode=${1:---build}
case "$mode" in
  --build|--check) ;;
  *) printf 'Usage: sh build.sh [--build|--check]\n' >&2; exit 2 ;;
esac
tempdir=$(mktemp -d)
trap 'rm -rf "$tempdir"' EXIT
trap 'exit 1' HUP INT TERM
mkdir -p "$tempdir/source/sections" "$tempdir/single" "$tempdir/texmf"
cp main.tex "$tempdir/source/"
cp sections/*.tex "$tempdir/source/sections/"
export TZ=UTC LC_ALL=C SOURCE_DATE_EPOCH=1798761600 FORCE_SOURCE_DATE=1
export HOME="$tempdir/home" TEXMFHOME="$tempdir/texmf"
export TEXMFCONFIG="$tempdir/texmf-config" TEXMFVAR="$tempdir/texmf-var"
export TEXMFCACHE="$tempdir/texmf-cache"
mkdir -p "$HOME" "$TEXMFCONFIG" "$TEXMFVAR" "$TEXMFCACHE"
unset TEXINPUTS
cd "$tempdir/source"
# Replace each \input line by that section, exactly once, in reading order.
awk '
  NR==1 {print "% Standalone source. Compile with pdfLaTeX."; next}
  /^\\input\{sections\/[a-z]+\}$/ {
    path=substr($0,8,length($0)-8) ".tex"
    while ((read_result=(getline content < path))>0) print content
    if (read_result<0) exit 1
    close(path)
    next
  }
  {print}
' main.tex > "$tempdir/single/main.tex"
compile_article() (
    cd "$1"
    for pass in 1 2 3; do
        pdflatex -no-shell-escape -interaction=nonstopmode -file-line-error \
            -halt-on-error main.tex > pass.log 2>&1 || {
            tail -n 45 pass.log >&2
            exit 1
        }
    done
    if grep -aE '(^!|Warning:|Warning |Overfull|Underfull|Missing character)' main.log; then
        printf 'The final LaTeX pass produced diagnostics.\n' >&2
        exit 1
    fi
    grep 'Output written on' main.log
)
compile_article "$tempdir/source"
compile_article "$tempdir/single"
cmp "$tempdir/source/main.pdf" "$tempdir/single/main.pdf"
cd "$root"
if [ "$mode" = --check ]; then
    cmp main.pdf "$tempdir/source/main.pdf"
    cmp Selection.tex "$tempdir/single/main.tex"
    printf 'Both builds match the supplied PDF and the standalone source is current.\n'
else
    cp "$tempdir/source/main.pdf" main.pdf
    cp "$tempdir/single/main.tex" Selection.tex
    printf 'Rebuilt main.pdf and Selection.tex from the modular source.\n'
fi
