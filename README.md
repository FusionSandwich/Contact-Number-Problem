# Contact numbers of finite sphere packings

How many pairs of balls can touch in a packing of $N$ equal balls in three dimensions?

This repository holds the paper *Contact deficits in finite sphere packings in three dimensions* by Joshua Smandych (Polytechnique Montréal), version 5.5, revised 27 December 2026, together with every program and Lean file that belongs to it. The paper is a preprint and has not been peer reviewed yet.

## Results

Let $E$ be the number of touching pairs. Each ball touches at most twelve others, so $E\le 6N$. The paper bounds the deficit $6N-E$ from below by a multiple of $N^{2/3}$, for **every** packing. No lattice structure is assumed.

| Bound on $(6N-E)/N^{2/3}$ | For every $N\ge 2$ | As $N\to\infty$ |
|---|---|---|
| Proof by hand (Theorem 1.1) | more than **5.264** | at least **5.324442…** |
| Computer-assisted (Theorems 1.2 and 1.3) | more than **6.137** | at least **6.374668…** |

The analytical bound also holds for $N=1$, where the normalized deficit is exactly six. Both arguments allow disconnected packings and isolated sites. The asymptotic column bounds the limit inferior as the number of sites tends to infinity.

For comparison, the published bound for arbitrary packings was 0.926 ([Bezdek and Reid, 2013](https://doi.org/10.1007/s00022-013-0156-4)). The best clusters known reach $6\sqrt[3]{2}=7.5595\ldots$, by a construction of [Strachan](https://arxiv.org/abs/2609.31331).

## Read the paper

| File | Contents |
|---|---|
| [Article](paper/article.pdf) | 42 pages. Results, ideas and main proofs |
| [Supplement](paper/supplement.pdf) | 80 pages. Longer calculations, part of the proof |
| [Both together](paper/article-and-supplement.pdf) | 122 pages, with working links between the parts |

New to the subject? Start with Section 1.1 of the article, which explains the method without formulas. Table 1 shows what each theorem rests on. To see how the computer-assisted part works, read Supplement D.1, which follows one ball through the calculation with numbers.

## Check the computations

You need Python 3.12 or later. The main check takes about a minute.

```sh
cd verification
python3 -B checkfiles.py            # all files are intact
python3 -B certificates/run.py      # Theorem 1.2, and the arithmetic of Theorem 1.1
python3 -IB certificates/extra/printed.py   # optional: 981 checks, including the archived comparison
```

Theorem 1.3 also needs a C++17 compiler.

```sh
cd verification/certificates/current
python3 -IB unions.py
python3 -IB verify_alternating.py
python3 -B rows.py
python3 -B check_receipts.py        # the recorded search is complete
python3 -B run_search.py OUT.txt    # optional: repeats the search, about two hours on two cores
```

[verification/README.md](verification/README.md) says which program checks which statement. The table in Supplement F lists the exact routines.

## Lean

```sh
cd verification/lean
lake exe cache get
lake build
```

The [Lean file](verification/lean/PaperBv55.lean) has no `sorry` and no added axioms. It proves the constants, the limits, the first orders and the step from the local bounds to the theorems. **It is not a formal proof of the theorems.** The geometric bounds are hypotheses in it. The [Lean README](verification/lean/README.md) lists what is proved and what is assumed.

## What the proofs depend on

* Theorem 1.1 uses only classical inequalities.
* Theorems 1.2 and 1.3 use the annulus inequality from the proof of the Kepler conjecture, Hales' classification of twelve-neighbor shells and the cell-volume bound of Hales and McLaughlin. The full proof of the classification is [a preprint](https://arxiv.org/abs/1209.6043). Using the published cell-volume bound without that classification still gives an asymptotic lower bound of 6.162…. The stronger flow estimate also uses the geometry of the classified shells.
* The method cannot go beyond 6.648 (Section 5 of the article).

## Repository

| Folder | Contents |
|---|---|
| [paper](paper) | PDFs, LaTeX source and figure scripts |
| [verification](verification) | Programs, tables, expected output and the Lean file for the present results |
| [earlier](earlier/README.md) | Two older versions: the bound 4.0609… with its larger Lean library, and version 4.3 of this paper |

## Versions

The 27 December revision of version 5.5 clarifies the chord calculation, the transport field and the flow argument. Table 2 drops a redundant curve. The analytical profile is unchanged at every order. Supplement F explains the extra comparison in the original verification transcript. The code, proof inputs and Lean project match the [26 December release](https://github.com/FusionSandwich/Contact-Number-Problem/tree/b45d3c3868f466e9ed2ea6187c6d5d51fa64d4d3/verification).

Version 5.5 improves all four bounds for arbitrary configurations. A tighter estimate for the five overlapping caps increases the clean-cell allowance to 5.5395. The finite comparison now has 39 panels. The flow uses the exact coefficient 0.06082 already covered by the search. The analytical proof remains independent of the assisted estimates.

Version 5.4 raises the limit in Theorem 1.3 from 6.3499… to 6.3746… by a longer run of the same search. It also adds Table 6, on what single refinements contribute, and `printed.py`. The other three bounds are those of version 5.3.

## Citing

Please cite the paper as given in [CITATION.cff](CITATION.cff). Corrections and questions are welcome as GitHub issues.

## Licence

Programs, Lean files and data are under the [MIT licence with one added condition](LICENSE): they may not be used to train machine learning models. The text and figures of the paper are not covered. See [paper/README.md](paper/README.md).
