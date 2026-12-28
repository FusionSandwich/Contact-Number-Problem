# The paper

*Contact deficits in finite sphere packings in three dimensions*, Joshua Smandych, version 5.5, revised 27 December 2026.

* [article.pdf](article.pdf), [supplement.pdf](supplement.pdf), and [both together](article-and-supplement.pdf)
* `source/`: LaTeX source, one file per section. `assemble.py` joins the files.
* `figures/`: the scripts that draw the figures

## Build

Use Python 3.12 or newer and pdfLaTeX. Put the Springer Nature class `sn-jnl.cls` in `source/`. The class is available from the [Springer Nature LaTeX template](https://www.springernature.com/gp/authors/campaigns/latex-author-support). The class used here has SHA-256 `36d0c3273a59d48dc6a9c7b080dfa1ec50dc10229d8751568d1f2e490ffa5ecc`. A different class or TeX distribution can change pagination.

Run `sh build.sh` in this directory. The script builds the combined document first, uses its label numbers in the separate documents, and checks the article, supplement, bibliography and 222 labels before copying the PDFs here. The bibliography is embedded in `source/end.tex`. The file `source/references.bib` is a reference list for editors. The build needs no BibTeX run.

| Build directory | Standalone source | PDF |
|---|---|---|
| `build/Manuscript` | `contact_deficits.tex` | `article.pdf` |
| `build/Supplement` | `supplement.tex` | `supplement.pdf` |
| `build/Combined` | `referee.tex` | `article-and-supplement.pdf` |

Each build directory contains its own numbered figures. Run `python3 check-crossrefs.py build` to repeat the consistency check. If an edit adds or removes labels, review the change and update the expected count in that script.

The [verification files](../verification) include the programs, transcripts and Lean project. The extra curve checked by the programs has no effect on Table 2. See Supplement F for details.

## Rights

Copyright (c) 2026 Joshua Smandych. The text and figures of the paper, including the PDFs, the LaTeX source and the older texts in `earlier/`, are not under the licence of the programs. You may read, download, print and cite them, and link to them. For other uses please ask. They may not be used to train machine learning models.
