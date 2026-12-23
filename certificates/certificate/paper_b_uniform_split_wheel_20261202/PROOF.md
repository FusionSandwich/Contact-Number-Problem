# Paper B's exact split-wheel coefficient at every cardinality

**Theorem.** Let \(X\subset\mathbb R^3\) be any nonempty finite set with distances at least one between distinct sites. Let \(N=|X|\), let \(E(X)\) count unordered unit contacts, and set \(D(X)=6N-E(X)\). Then

\[
D(X)>c_{\rm SW}N^{2/3}\quad\text{for every }N\ge1,
\qquad
c_{\rm SW}=\frac{(1152\pi)^{1/3}}{2\cdot1.9026161}
=4.034777783447775947286097\ldots.
\]

This is the exact coefficient in the existing split-wheel leading-term theorem. The proof below gives the pure-power bound at finite cardinality. It is an ordinary computer-assisted proof using the same published Hales inputs, the truncated dodecahedral volume theorem, classical isoperimetry, and the earlier analytical and numerical Paper B estimates. [Existing split-wheel theorem](../paper_b_split_wheel_candidate_20261116/RESEARCH_AND_COMPLETENESS_REPORT.md) · [Proof of the preceding uniform coefficient \(4.0306\)](../paper_b_uniform_40306_20261202/PROOF.md)

## 1. Improve the paid degree-six price to 1.9026

Take the same actual cap radius \(\alpha=\arccos(1/r)\) with \(r=1.58731\). A short pair of contact directions has dot product \(p>1/3\), and its distortion is \(w=1/2-p\). Write \(e\) for the short-pair count and \(W\) for the sum of their distortions. At a site of degree six let \(P=A_{\rm con}/6\) be the contact-only price and let \(I\) be the total physical-area income from the previously verified allocation. We prove

\[
P-I/6<1.9026< B,\qquad B=1.9026161.
\tag{1}
\]

The income allocation is exactly that of the preceding uniform theorem. Each distorted pair in a center's shell pays it its original share of two physical disks. The same ordered disk capacity is shared across all actual common contacts of that pair. Degree-six and marked degree-seven claims use different recipients, and every ordered disk enters the physical debit once. [Allocation and earlier local cases](../paper_b_uniform_40306_20261202/PROOF.md#1-one-allocation-for-the-six-contact-stars-and-marked-wheels)

### Eight short pairs

If a slot has distortion \(0<w\le1/8\), the previous intermediate-cap price bound with cosine \(0.7906\), minus one credit \(C(1/8)\), gives the upper bound \(1.901842160\). If a slot has \(w\ge1/8\), its dot product is at most \(3/8\). The same intermediate cap admits at most ten overlap pairs, now bounded by seven lenses at dot \(1/2\), one at \(3/8\), and two at \(1/3\). This gives price at most \(1.866620235\) even before taking the credit.

For the undistorted case use the larger intermediate cap \(s=\arccos(63/80)\), and put \(q=6/25\). All eight short pairs are exact contacts among the six rays, so there is an equilateral contact triangle by the earlier common-neighbor argument. A pair of \(s\)-caps overlaps in positive area only if its dot product is greater than \(2(63/80)^2-1>q\). We first bound the number of pairs with dot product greater than \(q\).

Their shorter spherical arcs give a simple planar graph on six vertices. At a crossing of edges with distinct endpoints there would be two positively collinear convex combinations of the endpoint rays. Their norms are each greater than \(\sqrt{(1+q)/2}\), so their inner product is greater than \(1/2\), while distinct rays have pairwise dot product at most \(1/2\). An arc through a different ray gives the same contradiction by taking the dot product of its convex combination with that ray. Hence the arcs embed the graph. When the graph has at least eleven edges it is connected and biconnected by the planar edge counts on six vertices. Every triangular face lies on the minor side of its boundary. No different ray can be in the minor triangle, since a convex combination of its three vertices has norm at least \(\sqrt{(1+2q)/3}>1/2\). If the major side were the face, all other vertices would have to be on the minor side. Thus each triangular face is a genuine minor triangle.

Twelve edges would give a triangulation. An angle in any of its triangles is at most

\[
A_{\max}=\arccos((q-1/4)/(3/4)).
\]

For its bearing formula the numerator is at least \(q-1/4<0\) and the denominator is at least \(3/4\), giving the stated lower bound for the cosine. A triangle angle opposite an exact contact edge is at most \(\arccos(1/4)\), as its numerator is at least \(1/4\) and its denominator at most one. Since \(3A_{\max}<2\pi\), every vertex would have degree at least four, and the degree sum forces all degrees to be four. At the third vertex of a triangular face incident to an exact contact edge, the total angle would be at most \(3A_{\max}+\arccos(1/4)<2\pi\), a contradiction.

Eleven edges would give six triangular faces and one quadrilateral. For triangle dots \(x,y,z\) in \([q,1/2]\) the Gram determinant \(1+2xyz-x^2-y^2-z^2\) is separately concave. Its minimum over the box is at a corner and is at least \(1/2\), as the exact verifier checks. It is at most one by Hadamard's inequality. The area formula \(2\arctan\big(\sqrt{\det G}/(1+x+y+z)\big)\) thus gives area at least the equilateral area \(A_0=3\arccos(1/3)-\pi\), using \(1+x+y+z\le5/2\), and area less than \(\pi/2\), using \(1+x+y+z>1\). The quadrilateral perimeter is at most \(4\arccos q\). Spherical isoperimetry bounds either its area or its complement by the small branch

\[
Q_4=2\pi-\sqrt{4\pi^2-16(\arccos q)^2}.
\]

Here \(Q_4<\pi\) and \(Q_4<6A_0\), both certified. The small branch leaves the sum of all face areas below \(4\pi\), and the large branch makes the complement too small for the six triangles. Thus the \(q\)-graph has at most ten edges.

It remains to subtract the triple intersection of the equilateral contact triangle's caps. Four \(s\)-caps cannot meet because \(\cos^2s>1/2\). Four contact directions in such a cap would have positive heights whose pair products exceed \(1/2\), so their azimuthal directions would have pairwise negative dot products. Four points on a circle have two consecutive directions with angle at most \(\pi/2\). A direction exactly at the cap axis would have dot greater than \(1/2\) with the other directions and is excluded as well. Thus inclusion–exclusion of these six caps terminates after triples.

Write \(c=\cos s\), \(\theta=\arccos(1/3)\),

\[
\delta=\arccos\!\left(\frac{c}{\sqrt{3(1-c^2)}}\right),
\qquad
\beta=\arccos\!\left(\frac{1/2-c^2}{1-c^2}\right).
\]

On the boundary of any one of the three equilateral caps, the other two caps cut out azimuthal intervals of half-width \(\delta\) whose midpoints are separated by \(\theta\). This follows by writing a boundary point as \(c u+\sqrt{1-c^2}\,v\) with \(v\) tangent at the cap center \(u\), and projecting the other two centers onto that tangent plane. The resulting arc has azimuthal length \(2\delta-\theta>0\). The convex triple intersection has three such arcs. Their endpoints are intersections of two boundaries and are distinct, since the only directions with all three center dots equal have those dots \(\pm\sqrt{2/3}\), whereas \(c=63/80\). At a vertex the exterior angle is \(\beta\), by the dot product of the two tangent inward normals. The geodesic curvature integral on each arc is \(c(2\delta-\theta)\). Gauss–Bonnet therefore gives the triple area \(2\pi-3\beta-3c(2\delta-\theta)\).

Subtract that area from the two-term upper bound for uncovered area
\(4\pi-6C_s+8L_s(1/2)+2L_s(1/3)\), where \(C_s\) is the single-cap area. Apply the spherical enlargement comparison from \(s\) to \(\alpha\). The checker gives price at most \(1.901688256\). This completes the undistorted branch.

### Nine short pairs

If \(W\ge71/200\), the existing chord bound gives an unpaid price at most \(1.902537470\). At a degree-five hub with \(W<7/20\), the preceding open-wheel estimate gives price at most \(1.895483655\). For the remaining open wheels with \(7/20\le W<71/200\), use the chord bound at \(7/20\) and one distorted-pair credit \(C(1/6)\), giving price at most \(1.900678494\).

The remaining embeddings consist of the two no-hub hexagon cases and the quadrilateral–pentagon case. The former have price below \(1.813\) for zero or one distortion, and the latter have no such configurations, by the preceding theorem. With exactly two distortions totaling \(W\ge6/25\), each distorted pair has dot at most \(2/3-6/25\). The intermediate cap of cosine \(0.7906\) now has at most seven lenses at dot \(1/2\), two at \(2/3-6/25\), and one at \(1/3\). Subtracting \(2C(1/6)\) from the associated price gives at most \(1.900617422\).

For the other cases sharpen the credit using convexity. Write \(F(w)=a(\sqrt{1+2w})\) for one disk area. It is decreasing and convex on the interval considered. Convexity follows directly from the formula

\[
F(w)=2\pi r^2\left(1-\frac{\sqrt{1+2w}+\sqrt{(3-2w)(r^2-1)}}{2r}\right).
\]

The bound \(k\le5\) pays at least \(F(w)/15\) in price units. Thus two distorted slots of total below \(6/25\) pay at least \(2F(3/25)/15\) by convexity and monotonicity.

For at least three slots with total \(W<71/200\), use any three. Put \(w_0=31/450\), the threshold \(1+2w_0=(16/15)^2\). Slots with \(w\ge w_0\) pay at least \(F(w)/12\). Let \(c_0=C(1/6)\). The three slots together pay at least the minimum of the following four numbers.

| Case | Lower credit |
| --- | --- |
| All three at or above \(w_0\) | \(3F((71/200)/3)/12\) |
| At least two below \(w_0\) | \(2F(w_0)/15+c_0\) |
| Exactly one below \(w_0\), with that one at most \(3/50\) | \(F(3/50)/15+2c_0\) |
| Exactly one below \(w_0\), with that one greater than \(3/50\) | \(F(w_0)/15+2F((71/200-3/50)/2)/12\) |

In the last row the two large distortions have total at most \(71/200-3/50\), so Jensen's inequality applies to the fixed divisor-four estimates. The first row also uses Jensen, now on all three.

Use these credits with the inherited no-hub hexagon bounds. The two-distortion and at-least-three-distortion net prices are at most \(1.901143061\) and \(1.896032614\). For the quadrilateral and pentagon use the existing sector inequality with \(W_q\), the sum of the four quadrilateral-side distortions. For exactly two slots totaling below \(6/25\) check \(W_q\le6/25\). For three or more slots totaling below \(71/200\) check \(W_q\le71/200\). The checker evaluates the same formula on intervals of width \(1/200\), yielding net prices at most \(1.902202837\) and \(1.902350704\). These intervals do not change the geometric argument behind the sector inequality.

The at-most-seven and ten-short-pair cases use their earlier price bounds \(1.856698454\) and \(1.898\). All cases now give (1). [Prior geometric cases and open-wheel calculation](../paper_b_uniform_40306_20261202/PROOF.md#2-the-six-contact-cases) · [New exact gates](verify_uniform.py)

## 2. Strict finite transfer at the exact leading coefficient

Sum (1) and the existing degree-seven through twelve estimates on the same ordinary six-core, using the single physical debit. This gives \(A\le\sum_{j=6}^{11} b_j(12-j)n_j\) with

\[
(b_6,\dots,b_{11})=(1.9026,\ B,\ 1.873010,\ 1.832564,\ 1.832552,\ 1.893539).
\]

Here \(A\) is the actual exterior area of the enlarged union. Reuse the dodecahedral-plus-exposed-sector and retained-native-cell volume lower bounds from the previous proof. If \(M\) is the nonempty core size, put \(n=M^{1/3}\) and let \(w\) be its vector of nonnegative degree deficit weights, of total one. With \(a=c_{\rm SW}\), the hypothetical \(D(Y)\le aM^{2/3}\) implies both

\[
\zeta\le\theta(b)-a\mu(b)/n,\qquad
1\le\theta(b)+a(\lambda(w)-\mu(b))/n
\]

in the notation of the previous transfer. In particular \(b=\sum_j w_jb_j\), \(\zeta=v_D/v_F\), \(\mu(b)=2kb/v_F\), and \(\lambda(w)=(1-\zeta)\sum_jw_j(j+2)/(12-j)\). At the exact coefficient the nonlinear term simplifies to \(\theta(b)=\sqrt{(b/B)^3}\).

For \(n\le38.12\), the first upper expression increases in \(n\) and is convex in the weights. At \(n=38.12\) it is strictly below \(\zeta\) at every simplex vertex. For \(n\ge38.12\), apply the second expression. It is strictly below one at every vertex at the finite endpoint \(n=38.12\). At \(1/n=0\) it is at most one at every vertex, with equality precisely at the single-degree-seven vertex where \(b=B\). For any finite \(n\ge38.12\) the interpolation in \(1/n\) gives positive weight to the strict finite endpoint. Thus the expression is strictly below one at each vertex for every finite \(M\), and by convexity also for every degree mix.

The rational checker encloses \(a\) using Machin's formula for \(\pi\) and rational cubing comparisons. For the finite endpoints the square-root term is bounded directly from \((b/B)^3\). The smallest strict finite-endpoint margin is at least \(0.000011063533\). The vanishing endpoint margin in degree seven is treated symbolically and preserves strictness at finite sizes. The positivity checks and the previous low-degree pruning, empty-core, small-core, and concavity/integrality arguments apply with this exact \(a\). Their scalar inequalities are checked using its rational endpoints in the required directions. This proves the theorem for every original \(X\), including every positive \(N\). [Previous volume and pruning transfer](../paper_b_uniform_40306_20261202/PROOF.md#4-from-the-signed-local-bill-to-all-finite-packings)

## Reproduction

Run the exact Python verifiers [verify_40306.py](../paper_b_uniform_40306_20261202/verify_40306.py) and [verify_uniform.py](verify_uniform.py), with assertions enabled and bytecode disabled. The new program reuses the earlier interval formulas and exactly checks the new eight-pair and nine-pair numerical gates, the endpoint equality, and the pruning thresholds. The prior graph census and ten-edge wheel certificate remain inputs to the proof. The new result has no end-to-end Lean formalization.
