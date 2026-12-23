# Contact numbers of finite sphere packings

Supplementary material for *Contact deficits in finite sphere packings in three dimensions* by Joshua Smandych.

Let $X$ consist of $N\ge 2$ points in Euclidean three-space with pairwise distances at least one. Let $E$ count unordered pairs at distance one. The paper proves

$$
6N-E > 5.261\,N^{2/3}\ \text{(analytical)},\qquad 6N-E > 6.136\,N^{2/3}\ \text{(computer-assisted)}.
$$

The directory [paper-b-v4.3](paper-b-v4.3/README.md) contains the exact programs and expected transcripts for both bounds. The directory [four](four/README.md) contains Lean files that check **conditional arithmetic** for both. Lean does not check the geometry of the current bounds.

## Earlier bound

The rest of this page concerns an earlier and weaker result, which has its own Lean formalization. For every $N\ge 1$,

$$
6N-E > c_B N^{2/3},\qquad c_B=\frac{(1152\pi)^{1/3}}{2(37807/20000)}=4.060958642955\ldots .
$$

The [analytical proofs](proofs/analytical.tex) give the finite argument and a separate normal-flux bound. The [review report](docs/paper-b/REVIEW_REPORT.md) maps the results to formal declarations, exact computations and external theorems.

## Lean formalization of the earlier bound

The [strict and weak endpoints](lean/PaperBUniform/UniformFromNine.lean) are
`Erdos1084.PaperBUniform.uniform_coefficient` and `uniform_coefficient_weak`.
The weak form allows the empty packing. The [coefficient bounds](lean/PaperBSplitWheel/Coefficient.lean) enclose the exact real constant.

Use Lean 4.36.0 and the revisions pinned in [the Lake manifest](lean/lake-manifest.json). From the repository root run

```sh
cd lean
lake exe cache get
lake build
lake env lean EndpointAudit.lean
```

The finite theorem takes six [explicit hypotheses](docs/paper-b/audit-20261211/hypotheses.md). These are Hales's weighted annulus bound, the local FCC/HCP shell classification, compact Brunn–Minkowski, the Hales–McLaughlin truncation bound and two spherical isoperimetric inequalities. The full local classification argument is computer-assisted and cited to a preprint. The normal-flux result with asymptotic coefficient $4.335894167360996\ldots$ is outside the Lean formalization.

## Exact certificates

Use unoptimized Python 3.11 or later with the standard library. Start at the repository root with a fresh checkout that preserves LF bytes. On Windows, set `core.autocrlf=false` when cloning to preserve the hashed files. Some checks regenerate diagnostic JSON files in the working copy.

```sh
python3 -B certificates/replay.py
```

Compare the output with [the reference receipt](certificates/receipts/exact-replay.txt), allowing CRLF differences. Source hashes are checked before and after the baseline run. The [numerical index](docs/paper-b/audit-20261211/numbers.md) relates printed prices, inherited bounds and individual checks to their sources. The [supplementary transcript](docs/paper-b/audit-20261211/nested.txt) exposes the results that the baseline driver summarizes.

## Reading the proof

* Sections 2–5 give the scale, protected cells, area allocation and finite-cardinality argument.
* Appendices A–I give the geometric estimates and baseline prices. Appendix J derives the final price vector. A local allowance can replace a weaker one, with every disk counted at most once.
* Appendix K treats the normal-flux estimate. The [independent check](docs/paper-b/audit-20261211/check_flux.txt) includes every threshold with both sets of prices.
