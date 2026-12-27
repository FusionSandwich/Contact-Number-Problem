# Earlier versions

**These results are superseded.** The current bounds and proofs are on the [front page](../README.md). The files here are kept because they document the development, and because the Lean library formalizes more of its own, weaker, bound than the present Lean file does.

| Folder | What it holds | Bounds |
|---|---|---|
| `lean`, `certificates`, `proofs`, `docs` | The first version, with a Lean library of 558 files | 4.0609… for every N. A separate limit of 4.3358… |
| [paper-b-v4.3](paper-b-v4.3/README.md) | Programs and supplement of version 4.3 | 5.261 and 6.136 for every N, limits 5.3215… and 6.2206… |
| [four](four/README.md) | Lean arithmetic for version 4.3 | conditional statements only |

In these files the folder `earlier` takes the place of the repository root. One proof was changed after the original release: `panel_weights_sum` in `lean/PaperBUniform/CompleteWheelPanelCertificate.lean` now uses `decide +kernel`. The old proof needed more than 12 GB of memory. The statement is the same, and the library builds with the same axioms.

The rest of this page is the original description of the first version.

## Contact numbers of finite sphere packings: first version

Supplementary material for *Contact deficits in finite sphere packings in three dimensions* by Joshua Smandych.

Let $X$ consist of $N$ points in Euclidean three-space with pairwise distances at least one. Let $E$ count unordered pairs at distance one. For every $N\ge 1$, the finite bound is

$$
6N-E > c_B N^{2/3},\qquad c_B=\frac{(1152\pi)^{1/3}}{2(37807/20000)}=4.060958642955\ldots .
$$

The [analytical proofs](proofs/analytical.tex) give the finite argument and a separate normal-flux bound. The [review report](docs/paper-b/REVIEW_REPORT.md) maps the results to formal declarations, exact computations and external theorems.

### Lean

The [strict and weak endpoints](lean/PaperBUniform/UniformFromNine.lean) are
`Erdos1084.PaperBUniform.uniform_coefficient` and `uniform_coefficient_weak`.
The weak form allows the empty packing. The [coefficient bounds](lean/PaperBSplitWheel/Coefficient.lean) enclose the exact real constant.

Use Lean 4.36.0 and the revisions pinned in [the Lake manifest](lean/lake-manifest.json). From the folder `earlier` run

```sh
cd lean
lake exe cache get
lake build
lake env lean EndpointAudit.lean
```

The finite theorem takes six [explicit hypotheses](docs/paper-b/audit-20261211/hypotheses.md). These are Hales's weighted annulus bound, the local FCC/HCP shell classification, compact Brunn–Minkowski, the Hales–McLaughlin truncation bound and two spherical isoperimetric inequalities. The full local classification argument is computer-assisted and cited to a preprint. The normal-flux result with asymptotic coefficient $4.335894167360996\ldots$ is outside the Lean formalization.

### Exact certificates

Use unoptimized Python 3.11 or later with the standard library. Start in the folder `earlier` with a fresh checkout that preserves LF bytes. On Windows, set `core.autocrlf=false` when cloning to preserve the hashed files. Some checks regenerate diagnostic JSON files in the working copy.

```sh
python3 -B certificates/replay.py
```

Compare the output with [the reference receipt](certificates/receipts/exact-replay.txt), allowing CRLF differences. Source hashes are checked before and after the baseline run. The [numerical index](docs/paper-b/audit-20261211/numbers.md) relates printed prices, inherited bounds and individual checks to their sources. The [supplementary transcript](docs/paper-b/audit-20261211/nested.txt) exposes the results that the baseline driver summarizes.

### Reading the proof

* Sections 2–5 give the scale, protected cells, area allocation and finite-cardinality argument.
* Appendices A–I give the geometric estimates and baseline prices. Appendix J derives the final price vector. A local allowance can replace a weaker one, with every disk counted at most once.
* Appendix K treats the normal-flux estimate. The [independent check](docs/paper-b/audit-20261211/check_flux.txt) includes every threshold with both sets of prices.
