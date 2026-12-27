set -eu
cd "$(dirname "$0")/source"
python3 -B assemble.py --write --full
export SOURCE_DATE_EPOCH=1798243200 FORCE_SOURCE_DATE=1 TZ=UTC LC_ALL=C
for job in referee contact_deficits supplement; do
 if [ "$job" = contact_deficits ]; then python3 -B assemble.py --write; fi
 for i in 1 2 3; do
 pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error -file-line-error "$job.tex" > "$job.txt" || { tail -18 "$job.txt"; exit 1; }
 if [ "$i" = 1 ] && [ "$job" != supplement ]; then bibtex "$job" > "$job.biblog" || { cat "$job.biblog"; exit 1; }; fi
 done
 grep -Ei 'Overfull|undefined|duplicate ignored|destination with|Rerun to get|Missing character|Output written' "$job.log" || true
done
python3 -B assemble.py
cp contact_deficits.pdf ../article.pdf
cp supplement.pdf ../supplement.pdf
cp referee.pdf ../article-and-supplement.pdf
