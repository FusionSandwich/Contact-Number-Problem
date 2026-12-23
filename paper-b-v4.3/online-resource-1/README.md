# Online Resource 1 · Contact deficits in finite sphere packings in three dimensions

Joshua Smandych · Discrete & Computational Geometry · Version 4.3

This resource supplies the inputs, programs and expected output for the finite comparisons in the article. See Section 1 for the statements and Supplement F for the numerical conventions. No measured packing coordinates or external data are needed.

The accompanying supplement.pdf contains the numbered proofs A–F. Read E.6 for the implementation index and the exact scaled panel inputs. The unchanged transcripts retain their original identifiers.

Figures S1 and S2 are reading aids. The directory plots contains their source data and drawing scripts. To redraw them in a separate working copy use Python with PyMuPDF and run plots/panels/generate.py and plots/degree/draw.py. For the optional degree extraction pass the certificates folder to plots/degree/extract.py. It records maxima during the existing D aggregate comparison. These extra drawings are independent of the standard-library verification below.

## Reproduction

Use CPython 3.12.10 with its standard library. Start in this directory after extraction. Do not use optimization or set PYTHONOPTIMIZE. The second command uses temporary storage and leaves the input archive unchanged.

```
python -B checkfiles.py
python -B certificates/run.py
```

The checker compares the complete file set to SHA256SUMS, excluding the checksum file itself. The driver runs complete.py and geometry.py and then replay.py in a temporary copy. Each interval command starts a fresh interpreter. For check.py there is one execution. For refine.py, profile3.py, linked4.py and linked5.py there are two each, D before C. Mode D uses radius 100/63 and mode C uses 1.588. These are computational modes. Both assisted theorems use the combined argument. The driver requires successful exits and compares eleven individual transcripts and five combined transcripts, normalizing line endings only. It reports elapsed times independently of the transcript comparisons.

## What to read

The three Markdown tables in certificates/evidence contain the numerical rows consumed by verify.py and geometry.py. Their heading numbers serve as parser delimiters. Uniform5229.md contains the site and lag tables from Sections 5 and 10. SharedVolume.md contains the transfer, integer extension and fixed-order tables from Sections 11–12 and Supplements C.11 and D. PolygonProfile.md contains the 34 steps and 14 cutoffs from Section 1.3 and Supplement F. The five interval programs in the same directory carry their other inputs as literals. The historical name LinkedCaps.md in one module description refers to the underlying method. Its mathematical argument is given in the article and no such file is read.

The map below distinguishes written reductions from their numerical tests. The analytical argument uses the printed rational estimates independently of the programs. In particular the use of interval routines to recheck its arithmetic imposes no computer-assisted packing hypothesis.

| Article | Where to look | What is being checked |
|---|---|---|
| Sections 3–10, Supplements A and C | geometry.py | 667 scalar comparisons, including the pole, area, winding, moment and face estimates. In Section 9 the signs of the coordinate derivatives give the corner bound. Neither the winding number nor the exhaustion of configurations is inferred from the output. |
| Sections 11–12, Supplements C.11 and D | complete.py and verify.py | 680 endpoint cubes, 45 interior tests, 792 extension cubes, 50 integer joins, 66 rows for each closed estimate, the active rows and five permanent cutoffs. The smallest-failure argument is in the text. |
| Supplement B.1–B.2 | check.py, pentagon and corner. linked4.py, extension_prices | Keep both roots unless separation rules one out. The fan and its 5 and 30 extensions, four strips, one star and one two-square configuration give 42 lists and 2072 triple tests. The face count and the reason these lists suffice are geometric arguments. |
| Supplement B.3–B.4 | check.py, motion, profiles and reflection. linked5.py, arc_checks, minor, polygon and one_extra | Motion includes disconnected stages. For a long arc one may lose the side count on splitting. For five mixed arcs also use the separate 5.85 split in Supplement B.4 and the checks in geometry.py. The ordinary semicircle test alone would be insufficient. |
| Supplement B.5–B.6 | refine.py, extras, four and line. linked5.py, net5, punched, faces, multiple and seven_loss | Initial areas, nonunit fees, disappearing components, fan directions. Restrict the two-face budget only after forming the three-face one. An upper bound applies only within its branch. |
| Sections 14–15 | profile3.py, linked4.py, linked5.py, especially triple_conflict and aggregate5 | Square maps, seam and pole incidences, then an aggregate bound at each price. A chosen violating pair pays for one full center. The two endpoint marks do not create another transfer. Affine interpolation follows summation. |
| Sections 16.1–16.2 and E.3–E.4 | linked4.py and linked5.py, finite_rows. linked5.py, moments and harmonic | Keep the no-overlap row when an edge may be lost, the five-incidence option, the far and near possibilities and the low-net row. At −0.089 use the general slope. Both endpoint losses are charged to the parent. |
| Sections 16.3 and E.5–E.6, Supplement F | check.py, prefix. linked4.py, finite. linked5.py, finite5, corner_test and cuts99 | Orders 2–18, seven panels for 19–74 and 32 more to 10¹²−1. At 74 both demands are 110. The degree restriction ends at 24³. The tail starts at 7⁹, changes at 13⁹ and exceeds the last step before the finite range ends. The 6.137 trial and the gap at 115 concern limits of particular tests. |

The external annulus, shell and truncated-cell theorems are used in Section 13. The scripts do not prove these results. Intermediate programs can print weaker estimates for earlier stages. The final constants are those of Theorems 1.1–1.4.

## Optional Lean crosswalk

[Contact-Number-Problem, directory four](https://github.com/FusionSandwich/Contact-Number-Problem/tree/6c1c61008b448a29d4f41f4480ee92642bf63e8e/four) is a separate, unchanged companion at commit `6c1c61008b448a29d4f41f4480ee92642bf63e8e`. It is unnecessary for this replay. To check it separately preserve its complete file set, use Lean 4.36.0 and follow its README. The namespace is `PaperBTransfers`. The inputs n and e are natural numbers. Strict compares integer cubes and Cap is the inequality e + floorValue + 1 ≤ 6n.

| Theorem | Lean declaration | Scope |
|---|---|---|
| 1.1 (A) | analytical_uniform | Weakens a supplied analytical profile to 5.261. |
| 1.2 (B) | analytical_profile, patch_transfer | Assembles given base ranges, floor inputs and permanent bounds. The 50 patches in Patches.lean check the two sets of integer implications in Supplement C.11. |
| 1.3 (C) | polygon_uniform | Weakens a supplied assisted profile to 6.136. |
| 1.4 (D) | polygon_profile | Requires the small orders, panels, tail cap and final-step bridge. The tail argument must supply the intended floor with price 285 or 268 in thousandths. |

The declaration liminf_transfer takes eventual estimates at rational cuts as hypotheses. The companion contains no derivation of the geometry of an arbitrary configuration and no evaluation or convergence proof of the two real limits. The older library in the same repository supplies no premise here.
