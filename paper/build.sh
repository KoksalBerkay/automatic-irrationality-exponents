#!/bin/sh
set -eu
cd "$(dirname "$0")"
name='Denktas - Base Dependence of Irrationality Exponents for Automatic Sequences'
build=$(mktemp -d ./build.XXXXXXXX)
trap 'rm -f "$build"/paper.*; rmdir "$build"' EXIT
compile() {
    pdflatex -halt-on-error -interaction=nonstopmode -output-directory="$build" -jobname=paper "$name.tex"
}
compile
(cd "$build" && BIBINPUTS=..: BSTINPUTS=..: bibtex paper)
compile
compile
mv "$build/paper.pdf" "$name.pdf"
