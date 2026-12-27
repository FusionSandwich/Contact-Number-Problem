# Normalization and six external results

All Lean paths are relative to the [formalization](../../../lean). The direct local classification source is a computer-assisted preprint. The logical status of each hypothesis and the reductions used for the spherical inputs are detailed below.

## The endpoint's normalization

The following definitions agree exactly with the manuscript's diameter-one formulation.

| Lean location | Meaning |
|---|---|
| `Chain3D/Statement.lean:19` | `Pt` is Euclidean three-space, with its Euclidean norm and distance. |
| `Chain3D/Statement.lean:22` | `UnitSeparated X` says that every two distinct members of the finite set have distance at least one. It imposes no lattice or general-position condition. |
| `Chain3D/Statement.lean:27` | `orderedContacts X` counts ordered pairs in `X × X` whose distance equals one exactly. Diagonal pairs cannot pass this test. Symmetry pairs each contact with its reverse, so the count is twice the unordered contact number. |
| `Chain3D/Statement.lean:32` | `deficit X` is real subtraction `6 card(X) − orderedContacts(X)/2`, hence precisely `6N − E`; it is not truncated natural-number subtraction. |
| `PaperBUniform/Packing.lean:87` | `sizePower n = n^(2/3)` using the real exponent. At positive integer cardinalities this is the intended positive power. |
| `PaperBSplitWheel/Coefficient.lean:13`–`14` | `splitBudget = 37807/20000` and `splitCoefficient = (1152π)^(1/3)/(2 splitBudget)`, exactly the manuscript's constant. |
| `PaperBUniform/UniformFromNine.lean:179` | With the six hypotheses, every nonempty finite unit-separated set satisfies the strict inequality `c_B card(X)^(2/3) < deficit X`. The weak endpoint at line 189 additionally permits the empty set. |

The diameter-two scale occurs only after translating a center and multiplying relative position vectors by two. It changes a contact distance of one to two and takes unit contact directions to radius-two shell vectors. Angular area has total `4π`: this normalization is explicitly proved by `solidAngle_univ` in `Chain3D/PaperBSolidAngle.lean:41`. Physical area is `r²` times angular area, with `r = 158731/100000` in the doubled-center geometry. There is no factor-two or probability-measure normalization mismatch.

## Exact statements and source comparison

### 1. `PublishedHalesWeightedBound`

Location: `Chain3D/PaperBHalesAdmission.lean:161`.

For every finite set `V ⊂ R³` with distinct points separated by at least two and `2 ≤ ‖v‖ ≤ 63/25` for every member,

$$
\sum_{v\in V}\frac{63-50(\|v\|/2)}{13}\le12.
$$

The argument of `halesWeight` is **norm divided by two**. In the manuscript's scale the same summand is `(63−50‖u‖)/13` on `1 ≤ ‖u‖ ≤ 63/50`.

This is [Hales, Lemma 1, p. 1, equation (1)](https://arxiv.org/pdf/1209.6043), with `h₀ = 1.26`; both annulus endpoints are included. That paper omits the proof. The formal-proof account gives the identical annulus and linear weight in [Hales et al., Section 4.2, p. 6, equation (1)](https://arxiv.org/pdf/1501.02155). Thus the Lean Prop neither strengthens the range nor changes a strict inequality. Its conclusion is non-strict, as published.

The book uses a saturated packing. Adjoin the origin to the doubled finite annulus configuration and extend it to a maximal two-separated set by the chain-union criterion. Dropping any new nonnegative contributions at the origin gives the finite form. Conversely a bounded annulus of a separated packing is finite.

Nonvacuity: the radius-two FCC shell is an admissible twelve-point instance with every summand one and equality twelve. The empty set is permitted but is not the only admissible instance. Source acceptance supplies the universal statement; this example alone would not prove it.

### 2. `PublishedNativeShellClassification`

Location: `Chain3D/PaperBNativeAdmission.lean:15`; `NativeShell` is defined in `Chain3D/PaperBNativeCells.lean:325`.

Every twelve-point set `S` whose members have norm two and whose distinct pair distances belong to `{2} ∪ [63/25,∞)` is an orthogonal image of `fccShell` or `hcpShell`. Orthogonal transformations include reflections.

The hypotheses are precisely [Hales, Definition 1, p. 2](https://arxiv.org/pdf/1209.6043). The requisite local conclusion follows through Theorem 3 and Lemmas 8–10, pp. 11–14, rather than by applying the global twelve-contact theorem directly to a finite packing. The enumeration and linear-program eliminations are computer-assisted. The endpoint equality `63/25` is permitted by the source.

The formal coordinate convention is appropriate: FCC consists of `√2` times the permutations of `(±1,±1,0)`. HCP has a six-point equatorial hexagon and two three-point layers with identical horizontal projections and opposite vertical coordinates. Those identical projections encode the local ABA shell; switching them to opposite triangular holes would change this convention. All listed vectors have norm two. Allowing arbitrary linear isometries removes coordinate-axis and handedness choices. Since the shell spans three-space, its sphere center is unique, so congruence between these centered shells is orthogonal congruence.

Nonvacuity: either listed native shell satisfies the hypotheses. This is a finite local classification with a genuine equality configuration; no infinite extension or global crystallization premise is silently required.

### 3. `CompactBrunnMinkowski3`

Location: `Chain3D/PaperBPhysicalArea.lean:124`.

For every two nonempty compact sets `A,B ⊂ R³` and every `a,b ≥ 0` satisfying `a³ = |A|` and `b³ = |B|`, the assertion is

$$
(a+b)^3\le |A+B|.
$$

Here `A+B` is their Minkowski sum and volume is Lebesgue volume. This is the dimension-three compact specialization of [Gardner, Theorem 4.1, p. 362, equations (10)–(11)](https://www.ceremade.dauphine.fr/~carlier/Brunn-Minkowski#page=8). Apply the equivalent coefficient-free root inequality and cube nonnegative quantities. Compact sets and their sum are bounded measurable sets of finite volume. Positive volume is not required: the source includes lower-dimensional nonempty sets. Thus use of `volume.real` cannot turn an infinite volume into zero here.

Nonvacuity: closed balls of radii `s,t ≥ 0` satisfy equality, including the singleton cases at radius zero. The volume-root variables exist uniquely as nonnegative cube roots. The Prop is not relying on an impossible root equation.

### 4. `PublishedDodecahedralTruncation`

Location: `PaperBUniform/DodecahedralVolume.lean:35`; the envelope is defined at line 26.

For every finite two-separated center set `Z` and `c ∈ Z`, there exists a measurable set `T` contained in the following envelope, with volume at least `v_D = √(13000−5800√5)`: intersect the closed Voronoi cell at `c` with the union of its radius-`1.259` ball and all convex hulls of four distinct centers including `c`, every pair of vertices having distance at most `2·1.259`.

The source is [Hales–McLaughlin, Section 2.1 and Theorem 2.1, pp. 5–6 of the author version](https://www.cs.cmu.edu/~seanmcl/papers/McLaughlin-Dodec.pdf). Its truncation uses `t_dod = √3 tan(π/5) < 1.259` and an additional triangle-circumradius filter. Increasing the radius/edge threshold and discarding that filter enlarges the envelope. Taking the published truncated cell as `T` therefore yields exactly the weaker Lean conclusion. The source applies to every packing, including finite ones; saturation is not needed for this statement.

The published truncation is a finite union of compact intersections in this setting, hence measurable and finite-volume. Closed versus strict Voronoi conventions change only finitely many bisecting planes; closures supply the same volume when necessary. In particular the Prop does **not** claim that the bare ball-truncated cell always has volume at least `v_D`. That stronger assertion must not be substituted for it.

The constant is the volume of a regular dodecahedron of inradius one: using edge length `e`, `V=(15+7√5)e³/4` and inradius squared `(25+11√5)e²/40` eliminates `e` to give the stated radical. This is a normalization identity, not a floating-point certificate.

Nonvacuity: the thirteen-center dodecahedral configuration is an equality example. Even a singleton center activates the assertion, with a finite ball as truncation; unbounded finite-packing Voronoi cells cause no infinite-volume escape.

### 5. `GeneralSphericalInnerIsoperimetry`

Location: `PaperBCompletion/ActualGlobalHoleAdmission.lean:16`; erosion is defined in `ActualGlobalHoleAdmissionGeometry.lean:11`.

Let `σ(S²)=4π`. For every measurable set `S ⊂ S²` with `0 ≤ A=σ(S)<4π` and every `0 ≤ ε ≤ π/2`, put

$$
S_{-\varepsilon}=\{p\in S:B_{\rm geo}(p,\varepsilon)\subset S\},
$$

where the ball is open. The hypothesis states `σ(S_{−ε}) ≤ Φ_ε(A)`, where

$$
\Phi_\varepsilon(A)=
\begin{cases}
0,& A\le2\pi(1-\cos\varepsilon),\\
2\pi-(2\pi-A)\cos\varepsilon-\sqrt{A(4\pi-A)}\sin\varepsilon,&\text{otherwise}.
\end{cases}
$$

The exact primary neighborhood source is [Figiel–Lindenstrauss–Milman, Theorem 2.1, p. 56, proved in Section 8, pp. 90–93](https://archive.ymsc.tsinghua.edu.cn/pacm_download/117/6224-11511_2006_Article_BF02392234.pdf). It uses geodesic distance and normalized surface measure and compares closed-set neighborhoods with cap neighborhoods. Multiplication by `4π` gives this library's area units.

The additional quantifiers and boundary conventions follow by approximation. For positive `ε`, the erosion is `{p:dist_geo(p,Sᶜ)≥ε}` and is closed, whether or not `S` is closed. Choose compact subsets of the positive-measure complement approaching its measure and apply neighborhood comparison at `δ<ε`. Their closed `δ` neighborhoods are disjoint from the erosion. Let the compact-set measures approach `4π−A` and `δ` increase to `ε`. The resulting complementary cap has radius `max(θ−ε,0)`, where `A=2π(1−cosθ)`, and its area is exactly the displayed clipped formula. At `ε=0` erosion equals `S` and `Φ₀(A)=A`. At `A=0` measure monotonicity suffices.

This establishes the measurable-set and open-ball versions from the cited closed-set theorem without assuming arbitrary boundaries have measure zero. The full-area exclusion matters: for `S=S²`, positive erosion remains the whole sphere, while the displayed uncorrected branch at `A=4π` would give less than `4π`. The Lean Prop excludes that case, including proper full-measure sets. Its actual consumers prove their area argument is strictly below `4π`.

Nonvacuity: caps of every area strictly between zero and `4π` attain this erosion bound. Zero area and zero radius also behave correctly.

### 6. `GeneralSphericalOuterIsoperimetry`

Location: `PaperBCompletion/ActualWholeWalkPerimeterInput.lean:17`.

For every open `G ⊂ S²`, every finite indexed list of unit endpoint pairs `(a_i,b_i)` with `a_i·b_i>−1`, whose shorter great-circle arcs cover `∂G`,

$$
\sqrt{\sigma(G)(4\pi-\sigma(G))}
\le\sum_i\arccos(a_i\cdot b_i).
$$

There is no connectedness, simple-boundary, small-face, or hemisphere assumption. Repeated arcs and identical endpoints are allowed. Antipodal endpoints are excluded. The cone-normalization definition of `minorArc` in `Chain3D/PaperBGeometry.lean:26` is exactly the shorter geodesic arc under these assumptions; identical endpoints give a single point of length zero.

This is a perimeter consequence of the same published neighborhood theorem. The manuscript already supplies the necessary additional geometric reduction in Appendix G: subdivide the finitely many supporting great circles at crossings and endpoints, identify coincident circles, and use constancy of membership on open cells. A frontier segment contributes at most one outside strip. Slits with occupied cells on both sides add zero area; vertices contribute `O(h²)`. Thus the upper neighborhood derivative is at most the listed total length. Cap comparison bounds its lower derivative by `√(A(4π−A))`. This argument handles arbitrary finite arc coverings, not only polygonal Jordan domains; it also explains why counting an arc twice is harmless. The precise neighbourhood reference is FLM, Theorem 2.1.

Nonvacuity: an open hemisphere with its equator covered by four quarter-circle arcs gives equality `2π=2π`; each pair of endpoints is nonantipodal. Empty and full spheres are allowed, with zero left-hand side and empty frontier. Areas are finite and lie in `[0,4π]`.

## Bibliographic verification limited to these inputs

| Key | Verification and evidence |
|---|---|
| `HalesLocal` | Thomas C. Hales, 2012, title and arXiv identifier 1209.6043 match the [author's arXiv title page](https://arxiv.org/abs/1209.6043). It is correctly represented as a preprint rather than a journal article. |
| `HalesBook` | Author, title, Cambridge University Press, year 2012 and DOI `10.1017/CBO9781139193894` match [publisher front matter](https://www.cambridge.org/core/books/abs/dense-sphere-packings/frontmatter/78F3CC22BB54CEA11C9391B403A50BB7); LMS Lecture Note Series 400 is confirmed by the [publisher book record](https://www.cambridge.org/core/books/dense-sphere-packings/3F077C796BE974C6B32C80C4D77FDCB1). Chapter 6 is pp. 145–193. The [published review](https://doi.org/10.1090/bull/1502) confirms the numbering. An [online transcription of p. 183](https://www.scribd.com/document/1015526597/Dense-Sphere-Packings-T-Hales-2012) displays Lemma∗ 6.95, equation (6.96), for saturated packings, and the deferral of its proof. A physical copy was unavailable. |
| `Flyspeck` | Title, 22 authors, *Forum of Mathematics, Pi* **5** (2017), e2, DOI `10.1017/fmp.2017.1` match the [publisher record](https://www.cambridge.org/core/journals/forum-of-mathematics-pi/article/formal-proof-of-the-kepler-conjecture/78FBD5E1A3D1BCCB8E0D5B0C463C9FBC). In particular, the published record uses **Ky Vu**, consistent with `Vu, Ky` in the bibliography; the older arXiv title page uses a longer name. No correction to that published author entry is needed. |
| `HalesFields` | Thomas C. Hales, chapter in *Discrete Geometry and Optimization*, eds. Bezdek, Deza, Ye, Fields Institute Communications **69** (2013), pp. 121–132, Springer, Heidelberg, DOI `10.1007/978-3-319-00200-2_8`, all match the [publisher chapter record](https://link.springer.com/chapter/10.1007/978-3-319-00200-2_8). Its abstract explicitly calls this a sketch and the proofs computer-assisted. The subscription text was unavailable. [Anstreicher, p. 4](https://www.biz.uiowa.edu/faculty/anstreicher/papers/dodec_sv.pdf#page=4) corroborates the label L12 for a precursor. The text now cites the chapter as a related sketch and uses the directly inspected annulus source for the inequality. |
| `GardnerBM` | Richard J. Gardner, title, *Bulletin of the AMS* **39**(3) (2002), pp. 355–405, DOI `10.1090/S0273-0979-02-00941-2` match the first printed page of the [author-deposited reprint](https://www.ceremade.dauphine.fr/~carlier/Brunn-Minkowski#page=8). Both citations now identify Theorem 4.1. |
| `Dodec` | Hales and McLaughlin, *The dodecahedral conjecture*, *JAMS* **23**(2) (2010), pp. 299–344, DOI `10.1090/S0894-0347-09-00647-X`, match the [AMS-sourced journal metadata](https://geodesic.mathdoc.fr/articles/10.1090/S0894-0347-09-00647-X/). The full mathematical statement was inspected in the author-hosted article above; direct AMS PDF access failed. The title should remain “The dodecahedral conjecture,” although some references use the preprint title. |
| `FLM` | Figiel, Lindenstrauss, Milman, title, *Acta Mathematica* **139** (1977), pp. 53–94, DOI `10.1007/BF02392234`, match the original article and the [coauthor's institutional record](https://cris.tau.ac.il/en/publications/the-dimension-of-almost-spherical-sections-of-convex-bodies/). The theorem and its proof appendix were inspected. |
| `Schmidt` | Erhard Schmidt, full German title, *Mathematische Nachrichten* **1** (1948), pp. 81–157 are corroborated by FLM reference [33] and a [journal-hosted later bibliography, reference 78](https://www.imstat.org/publications/aop/aop_52_1/aop_52_1.pdf). The updated citation includes DOI `10.1002/mana.19480010202`. The original printed article and its exact theorem locator were not accessible. |
| `BZ` | Burago and Zalgaller, *Geometric Inequalities*, Grundlehren **285**, Springer Berlin/Heidelberg, 1988, DOI `10.1007/978-3-662-07441-1`, all match the [publisher's bibliographic information](https://link.springer.com/book/10.1007/978-3-662-07441-1). No exact spherical theorem inside the subscription book was inspected; FLM supplies the verified primary statement needed here. |
| `Ledoux` | Michel Ledoux, *The Concentration of Measure Phenomenon*, AMS Mathematical Surveys and Monographs **89**, Providence, 2001, match [publisher front matter](https://www.ams.org/books/surv/089/surv089-endmatter.pdf). DOI `10.1090/surv/089` is corroborated in the [AMS bibliography, entry 456](https://www.ams.org/books/surv/261/surv261-endmatter.pdf). No exact spherical theorem in the book was inspected. |

## Nonvacuity and limits of this conclusion

Each of these is a universal proposition, so exhibiting admissible inputs is only an active-domain check. The argument that the six hypotheses can hold simultaneously rests on the cited accepted mathematical results and the explicit specializations/reductions above. It does not follow from an axiom log or from isolated numerical examples. Conversely, the empty-set instances do not make any of the universal propositions empty: all six have substantive nonempty instances, and the actual endpoint requires a nonempty packing for its strict conclusion.

The quantifier and normalization checks found no route to contradiction in any of the six Props. In particular, the full-area erosion counterexample is excluded; arbitrary finite-arc frontiers are covered by the manuscript's strip argument; the dodecahedral input uses an enlarged envelope containing the actual published truncation; and local shell congruence uses the correct FCC/HCP convention. None requires a sharp-coefficient assembly or global crystallization assumption.
