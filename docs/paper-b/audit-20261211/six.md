# Local credits and refined prices

See the [declaration map](six_map.md) for distinctions between the analytic and formal routes.

## Mathematical checks

**Shared allocation and units.** For a short distortion `w`, the actual endpoint distance is `sqrt(1+2w)`, below `sqrt(4/3) < 7/6`. Two oriented disks pay `2F(w)/m`; dividing by six gives `F(w)/(3m)`. Thus the divisors 15 and 12, the breakpoint `31/450`, and the eligible nonshort raw credit `F(13/72)/2` are correct. At degree seven the last credit is divided by five. Distinct short slots, eligible nonshort slots, and wheel/outside slots refer to disjoint actual endpoint pairs. A pair occurring at several sites contributes only the appropriate share of its two original disks. The small-spoke credit replaces beta; it is never added to beta in the checked branches.

**Six-contact short graphs.** Checked the rank-four Gram obstruction; the five-ray K4/four-wheel alternatives; disconnected and cut-vertex counts; Euler face-size lists for 9, 10, and 11 edges; the small/large quadrilateral exclusions; and the wheel/hexagon/quad-pentagon case split. The use of spherical isoperimetry is an external input, not an unproved replacement for the graph classification. The quoted determinant and solid-angle inequalities have the correct signs. With dots above 1/4, bearing-angle monotonicity is valid because each spoke dot is at most 1/2; the bound 7/15 is safe. With short dots above 1/3 the corresponding 7/16 and 1/9 limits are consistent.

**Physical face sectors.** The bound `sqrt(3/8) < 1/r` excludes a nonincident cap from a short edge. An active nonshort pair has dot above `2/r^2-1 > -1/4`; the convex-combination norm product exceeds 1/2, excluding a crossing short arc. This supports localization of an extra lens to its own face. The half-lens factors on actual boundary edges are correct. The flip-pair projection estimate gives same-side dot above 1/2 and opposite-side dot at most -1/4. The two no-hub hexagon triangulations, their flip/skip pairs, and the exceptional path pair bounded by zero are consistent with the formal census and pair geometry.

**Quad-pentagon geometry.** Checked the far-pair exclusion, bridge location and endpoint estimates, localization of diagonal 02 to the quadrilateral, the small-area branch, the concave perimeter estimate, and the signs of all distortion penalties. At most one distorted slot is ruled out by the two angular gates. In the refined estimate, triangle loss supplies `rW/18` in price units for nonbridge edges, while the boundary half-lens loss is larger for the other two edges. No triangle loss is paid twice to obtain this lower bound.

**Open and complete wheels.** The band bounds use the correct monotonicity in spoke heights and rim dots. A cap-width minimum on a height-panel rectangle occurs at a corner: the quotient has only interior minima, so width has no interior minimum there. The upper area function is convex and coordinatewise increasing in the gaps. Enlarging a feasible vector to the chosen upper total and then enumerating vertices is safe. Complete-wheel north coverage and the south-height displacement have the correct inequality directions. The south gap tuple has two low gaps, two high gaps, and one interior gap. Right endpoint sums bound the increasing uncovered-longitude function from above. These arguments support the chosen certificates; the paper's 768/1024-panel calculations are not literally the Lean calculations.

**Paid-six baseline.** Checked all count/distortion branches: at most seven, eight with/without distortion, nine with large total distortion, open wheels, the two no-hub hexagons, quad-pentagon, and ten-edge complete wheels. The two-slot threshold 6/25, high threshold 71/200, and the four three-slot credit cases cover the remaining possibilities. In the final table, the 0.35–0.38 and at-least-0.38 chord cases cover all high-distortion nine-edge stars. At most two distortions cannot reach 0.35. Low-distortion quad-pentagon panels use a running maximum because `W_q` may be smaller than total `W`; subtracting the penalty at the lower total-panel endpoint is valid.

**Eight exact edges in the refinement.** The 6435 labelled graphs are the correct `binomial(15,8)` search space. The exceptional 360 labelled copies are compared as sets, rather than merely by counts. The two-plane sphere-intersection argument bounds common exact neighbours. Its geometric exclusion uses the two bounded diagonals and the bearing intervals correctly. Two distinct equilateral triple intersections are disjoint up to null sets because a common point would be in at least four caps, excluded by `c^2 > 1/2`. Their Gauss–Bonnet subtraction has the correct sign.

**Seven contacts.** The global pair census sweeps all `0 <= e <= 11` and `0 <= j <= 21-e`, not an artificially restricted overlap range. In the marked branch, 12 short pairs and five null wheel diagonals leave four other pairs. The derivative of `H` is the displayed expression; its factors decrease as the rim distortion grows, making `H` increasing and concave on the required interval. The secant argument forces at least the loss at `p=11/27`. The five marked cases are exhaustive: one wheel distortion with exact/distorted outside edges, at least two with exact spokes, or a distorted spoke split at 0.02. The exact-outside anchor test considers all ten pairs, with five rejected by separation and all residual lenses null in the five survivors. The outside distortion is a different pair from the wheel. All credits have the correct divisor five after inversion.

**Eleven contacts.** A vertex outside the two exceptional face walks exists since there are eleven rays and at most ten occurrences in those walks. Its five triangular sectors provide the rim deficit. The three opposite-face cases are exhaustive, and a triangle on the other side of a rim edge does not contain the selected hub. Thus its extra area is outside the five triangles used for the chosen corner payment. Fixed-side diagonal minimization preserves the distorted boundary edge. The area derivative bound is valid on the segment from 0.4818 to 1/2; for a more distorted edge, monotonicity first compares with 0.4818. The convex endpoint maximization and the half-lens reduction are correctly directed. The exact certificate's final three maxima are 1.882297317268, 1.882297317268 and 1.881863884010, all below 1.8824.

## Numerical and certificate evidence

Read `certificates/supplement/paper_b_405_unrestricted_20261202/verify_405.py`, `paper_b_406_uniform_20261202/verify_406.py`, their inherited geometry routines, and `certificates/receipts/exact-replay.txt`. All nine newly computed six-price table entries and all six seven-price table entries match the receipt. The first three inherited six rows match the companion output; the final two inherit the older geometric calculations. The [individual checker output](nested.txt) confirms the open-wheel ceiling and inherited small-count cases.

The following approximate values provide a separate numerical comparison.

| Claim | Independently computed approximate value | Manuscript ceiling |
|---|---:|---:|
| At most seven short pairs | 1.8566984536476 | 1.856698454 |
| Eight, small distortion | 1.9018421593520 | 1.901842160 |
| Eight, large distortion | 1.8666202343426 | 1.866620235 |
| Eight exact, baseline | 1.9016882551588 | 1.901688256 |
| Nine, W at 71/200 | 1.9025374693031 | 1.902537470 |
| Nine, W at 0.35 less one credit | 1.9006784932857 | 1.900678494 |
| Nine, two distortions at least 6/25 | 1.9006174214363 | 1.900617422 |
| Central hexagon, unpaid | 1.9098860804835 | 1.909886081 |
| Path hexagon, unpaid | 1.9083104375597 | 1.908310438 |
| Few-distortion hexagon maximum | 1.8120831362977 | 1.813 |

These checks confirm rounding directions and formula transcription; they are not exact proofs. `beta_2 = 189/4000 = 0.04725` exactly. The binding final six-price ceiling 1.890334771154 has slack 0.000015228846 below 1.89035, with the subtraction in the manuscript correct.
