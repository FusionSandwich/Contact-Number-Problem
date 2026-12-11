# Analytical proof supplement

[analytical.tex](analytical.tex) contains the finite theorem, definitions, external inputs, proofs and certificate guide. The numbered results, equation labels and appendices correspond to those in the article. The final appendix gives the separate normal-flux argument. [references.bib](references.bib) contains the references used here.

With a TeX installation providing the standard article class, AMS packages, mathtools, geometry, hyperref, booktabs, array and microtype, run the following in this directory.

```sh
pdflatex -interaction=nonstopmode -halt-on-error analytical.tex
bibtex analytical
pdflatex -interaction=nonstopmode -halt-on-error analytical.tex
pdflatex -interaction=nonstopmode -halt-on-error analytical.tex
```

See the [formal correspondence](../docs/paper-b/REVIEW_REPORT.md) for the proof obligations discharged in Lean and the [numerical index](../docs/paper-b/audit-20261211/CROSSWALK.tsv) for the finite checks.
