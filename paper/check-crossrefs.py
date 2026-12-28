"""Compare the three Paper B v5.5 source distributions after compilation.

Unpack each ZIP into its own directory named Manuscript, Supplement or
Combined. Run pdfLaTeX three times in each directory. Then run
python check-crossrefs.py PATH_TO_PARENT with Python 3.12 or newer.
"""
import re
import sys
from pathlib import Path

root = Path(sys.argv[1]) if len(sys.argv) == 2 else Path.cwd()
if len(sys.argv) > 2:
    raise SystemExit(__doc__)

def read(folder):
    source, = (root / folder).glob("*.tex")
    records = re.findall(
        r'\\newlabel\{([^{}]+)\}\{\{(\{?[^{}]*\}?)\}\{[0-9]+\}',
        source.with_suffix(".aux").read_text(encoding="utf-8"))
    if len(records) != len(dict(records)):
        raise SystemExit(f"Duplicate label in {folder}")
    return source.read_text(encoding="utf-8"), dict(records)

article, main_labels = read("Manuscript")
supp, supp_labels = read("Supplement")
combined, labels = read("Combined")
if (main_labels.keys() & supp_labels.keys() or main_labels | supp_labels != labels
        or len(labels) != 222):
    raise SystemExit("Label counts or numbers changed. Inspect the three builds.")

def resolve(text, local):
    def replace(m):
        if m[2] in local:
            return m[0]
        n = labels[m[2]].strip("{}")
        return "(" + n + ")" if m[1] == "eqref" else n
    return re.sub(r'\\(eqref|ref)\{([^}]+)\}', replace, text)

def compare(title, a, b):
    if a.strip() != b.strip():
        raise SystemExit(f"Difference in {title}. Check cross-document references.")
    print(f"Matched {title}.")

def appendix(t):
    return t.split(r'\begin{appendices}')[1].split(r'\end{appendices}')[0]

bib = r'\setlength{\bibsep}'
prefix = combined.split(r'\clearpage' + '\n' + r'\begin{appendices}')[0]
compare("article", article.split(bib)[0], resolve(prefix, main_labels))
compare("supplement", appendix(supp), resolve(appendix(combined), supp_labels))
compare("bibliography", article.split(bib)[1], combined.split(bib)[1])
print(f"Checked {len(labels)} labels.")
