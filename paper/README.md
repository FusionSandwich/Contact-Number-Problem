# The paper

*Contact deficits in finite sphere packings in three dimensions*, Joshua Smandych, version 5.5, 26 December 2026.

* [article.pdf](article.pdf), [supplement.pdf](supplement.pdf), and [both together](article-and-supplement.pdf)
* `source/`: LaTeX source, one file per section. `assemble.py` joins the files.
* `figures/`: the scripts that draw the figures

## Build

The class file `sn-jnl.cls` and the style `sn-mathphys-num.bst` are not included. Take them from the [Springer Nature LaTeX template](https://www.springernature.com/gp/authors/campaigns/latex-author-support) and put them in `source/`. From the paper directory run `sh build.sh`. The script creates the article, supplement and combined PDFs from the same source sections.

## Rights

Copyright (c) 2026 Joshua Smandych. The text and figures of the paper, including the PDFs, the LaTeX source and the older texts in `earlier/`, are not under the licence of the programs. You may read, download, print and cite them, and link to them. For other uses please ask. They may not be used to train machine learning models.
