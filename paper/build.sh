#!/bin/sh
set -eu
cd "$(dirname "$0")"
export SOURCE_DATE_EPOCH=1798329600 FORCE_SOURCE_DATE=1 TZ=UTC LC_ALL=C
compile() (
    cd "build/$1"
    for pass in 1 2 3; do
        pdflatex -no-shell-escape -halt-on-error -file-line-error -interaction=nonstopmode "$2.tex" > "$2.txt" || { tail -20 "$2.txt"; exit 1; }
    done
    if grep -E 'Overfull|undefined|duplicate ignored|destination with|Rerun to get|Missing character|^LaTeX Warning:' "$2.log"; then
        exit 1
    fi
    grep 'Output written' "$2.log"
)
python3 -B source/assemble.py --write --full --export
compile Combined referee
cp build/Combined/referee.aux source/referee.aux
python3 -B source/assemble.py --write --export
compile Manuscript contact_deficits
compile Supplement supplement
python3 -B source/assemble.py
python3 -B check-crossrefs.py build
cp build/Manuscript/contact_deficits.pdf article.pdf
cp build/Supplement/supplement.pdf supplement.pdf
cp build/Combined/referee.pdf article-and-supplement.pdf
