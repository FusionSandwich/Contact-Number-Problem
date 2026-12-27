# Paper B: a uniform coefficient of 4.0306

**Theorem.** Let \(X\subset\mathbb R^3\) be nonempty and finite, with all distinct sites at distance at least one. Let \(N=|X|\) and let \(E(X)\) count unordered unit-distance pairs. Then

\[
D(X):=6N-E(X)>\frac{20153}{5000}N^{2/3}=4.0306\,N^{2/3}.
\]

This is an ordinary computer-assisted proof. It uses the existing analytical and certificate-backed Paper B local geometry, the published Hales weighted-neighbor and native-shell inputs, the truncated dodecahedral volume theorem, and classical isoperimetry. The new estimate applies to arbitrary six-contact stars in the current packing and uses the same physical disk allocation as the degree-seven wheel.

## 1. One allocation for the six-contact stars and marked wheels

Use the contact-distance-two coordinates of [the earlier all-cardinality proof](../paper_b_above_four_all_cardinality_20261123/PROOF.md), with enlargement radius \(r=1.58731\) and actual cap radius \(\alpha=\arccos(1/r)\). Directions and pair distances in the local star below use the original unit-contact coordinates. For a degree-six site \(o\), let \(P(o)=A_{\rm con}(o)/6\), where \(A_{\rm con}\) is its uncovered contact-only area at physical radius \(r\).

If two actual neighbors of \(o\) have direction dot product \(p\in(1/3,1/2)\), call their slot distorted, put \(w=1/2-p\), and note that their real separation has square \(1+2w\). It lies in \((1,\sqrt{4/3})\subset(1,7/6]\). The pair is therefore eligible for the existing physical disk allocation. Write \(k\) for its actual number of common contacts and \(a(\rho)\) for one endpoint disk's area when the pair is at distance \(\rho\). Each direction of the pair pays \(a(\rho)/k\) to each actual common contact. In particular, the two orientations of this slot pay \(2a(\rho)/k\) to \(o\). The sum of the payments over all common contacts is exactly the disk budget for that ordered pair. If there are no common contacts, its disk supplies zero payments.

The earlier allocation proves \(k\le5\), \(k\le4\) for \(\rho\ge16/15\), and that \(a\) decreases over the eligible interval. Thus each distorted slot with \(w\le u\) gives \(o\) a credit of at least \(C(u)\) in price units, where

\[
C(u)=\min\left\{\frac{a(16/15)}{15},\frac{a(\sqrt{1+2u})}{12}\right\}.
\]

Division by six converts the two endpoint payments into price units. Use \(a(16/15)/15\) below the divisor breakpoint and \(a(\sqrt{1+2u})/12\) above it. Distinct slots at one site are distinct unordered actual pairs. If the same pair occurs in other centers' estimates, each center uses only its own share. The degree-six sites and the marked degree-seven sites are disjoint. The physical disk proof debits each ordered endpoint disk once, so adding the degree-six recipients preserves the previously proved marked-wheel payments. [Original wheel allocation](../paper_b_split_wheel_candidate_20261116/manuscript/sections/wheel.tex) · [Disjoint physical disks and debit](../paper_b_split_wheel_candidate_20261116/manuscript/sections/debit_transfer.tex)

Let \(I(o)\) be the total physical-area income from the one allocation. We prove

\[
P(o)-I(o)/6 < b_6=1.904585.
\tag{1}
\]

## 2. The six-contact cases

In a six-star let \(e\) count short pairs \(p>1/3\), and let \(W=\sum_{\rm short}(1/2-p)\). The earlier graph and face theorems give \(e\le10\). For \(e=10\) their five-wheel price is below \(1.898\). For \(e=9\) the physical faces other than the triangles are either one hexagon or a quadrilateral and pentagon. The three-quadrilateral case is excluded there. For a hexagon with no degree-five hub there are two possible triangulations of its complementary four-triangle disk. In the quadrilateral–pentagon case without a degree-five hub, the surviving rotation system is the one specified in the earlier proof. A degree-five hub and nine edges always form an open five-wheel and hence have the hexagonal face, as shown in Section 3 below. These graph and face results are reused. [Graph and face proof](../paper_b_above_four_all_cardinality_20261123/PROOF.md#3-short-graphs-with-nine-or-ten-edges) · [Exact graph census](../paper_b_above_four_all_cardinality_20261123/verify_census.py)

### At most eight short pairs

Use the intermediate radius \(s=\arccos(0.7906)\), and write \(L_s(p)\) for its pair-lens area and \(C_s=2\pi(1-\cos s)\) for one cap area. Any overlap pair has dot \(>2\cos^2s-1>1/4\). The earlier intermediate graph lemma gives at most ten such pairs. Its sufficient inequalities \(Q_4(4\arccos(1/4))<\pi\) and \(Q_4(4\arccos(1/4))<6A_0\) are verified again in the checker. Hence the intermediate uncovered area is at most

\[
4\pi-6C_s+eL_s(1/2)+(10-e)L_s(1/3).
\]

Using \(e=7\) as the worst choice for \(e\le7\) and passing from \(s\) to \(\alpha\) by spherical isoperimetry gives price at most \(1.856698454\). For \(e=8\) with a distorted pair, deduct one credit \(C(1/6)\), giving at most \(1.904109227\).

For \(e=8\) with zero distortion the short graph is an exact contact graph on the six rays. Two rays have at most two common exact contacts. If they are independent, intersect the two dot-product planes with the sphere. If they are dependent and distinct, they are antipodal and have no such contacts. This graph must contain a triangle. To see this, suppose it were triangle-free and take a maximum-degree vertex. Degree five permits only five edges. At degree four its neighbors are independent, and eight edges require the sole remaining vertex to meet all four, violating the common-contact bound. At degree three there are three independent neighbors and two remaining vertices. If the latter pair is an edge, neither of the three neighbors can meet both, giving at most \(3+3+1=7\) edges. If the pair is absent, eight edges force one remaining vertex to meet all three neighbors, also impossible. Maximum degree at most two gives at most six edges.

The triangle is equilateral in the angular metric. Its three intermediate caps contain an inscribed common cap of radius \(s-\arccos\sqrt{2/3}\), centered at the normalized sum of the three rays. Its area can be subtracted from the two-term inclusion–exclusion bound. Indeed four caps of radius \(s\) have no intersection. If four separated directions were contained in such a cap, their sum would have axial projection at least \(4\cos s\) and squared norm at most \(4+12(1/2)=10\). This contradicts \(\cos^2s>5/8\). The resulting price is at most \(1.904583464\), below \(b_6\). [Intermediate graph lemma](../paper_b_above_four_all_cardinality_20261123/PROOF.md#2-at-most-eight-short-edges) · [Outward checks](verify_40306.py)

### Nine short pairs without a degree-five hub

For any nine-edge star with \(W\ge7/20\), the original radius-\(R=\arccos\sqrt{2/3}\) chord estimate bounds the price by \(1.903556769\) even before credits. We may therefore take \(W<7/20\).

**Hexagon.** The inherited sector, flip-pair and skip-pair bounds give prices at most \(1.909886081\) for the central-triangle triangulation and \(1.908310438\) for the triangle path. With at least two distorted slots deduct \(2C(1/6)\), which suffices in both cases.

With at most one distortion, each of the inherited skip pairs spans a pivot of degree four whose complementary arc contains three consecutive triangular sectors. A single distorted edge can meet at most two of these three triangles. At least one angle at the pivot is therefore the equilateral value \(\theta=\arccos(1/3)\), and the other two are at most \(H=\arccos(1/9)\), the previous short-triangle bound. Each of the three is strictly larger than \(\pi/3\). Thus the smaller bearing angle of the skip pair is at least \(2\pi-2H-\theta>\pi/2\). The dot product of the skip pair is at most

\[
\tfrac14+\tfrac34\cos(2H+\theta)<-0.149.
\]

Here the pivot heights of the two rays are at most \(1/2\) and their horizontal factors have product at least \(3/4\). Using the improved dot bound for all skip pairs in the same sector estimate gives prices below \(1.813\). The path's single remaining nonshort pair still uses its original dot bound zero. [Inherited hexagon sector estimates](../paper_b_above_four_all_cardinality_20261123/PROOF.md#the-hexagonal-face-with-no-degree-five-hub)

**Quadrilateral and pentagon.** Use the surviving rotation system with hub 5, rim path \(0,4,3,2\), and bridge \(0,1,2\). Ray 1 sits on the complementary azimuthal arc from 0 to 2 in the sense of the existing face proof, so its two bearing gaps sum to the missing gap \(G\). Its height \(z\) is at most \(1/3\), and endpoint heights \(h\) of the rim lie in \([1/3,1/2]\). If the bridge dot is \(p\), its bearing cosine is

\[
(p-hz)/\sqrt{(1-h^2)(1-z^2)}.
\]

For \(1/3\le p\le1/2\) this decreases with \(z\) up to \(1/3\), since the derivative has sign \(pz-h<0\). At \(z=1/3\) it decreases with \(h\le1/2\), since the derivative has sign \(ph-1/3<0\). Accordingly a contact bridge gives bearing at most \(\phi_1=\arccos\sqrt{1/6}\), and a short bridge at most \(\phi_2=\arccos\sqrt{1/24}\).

Zero or one distorted slot is impossible. With just one bridge distortion, the three rim gaps are all \(\theta\), and \(G=2\pi-3\theta>\phi_1+\phi_2\). With no distortion or with just a spoke distortion, the rim gaps are all at most \(\theta\), because a decreased spoke height at fixed rim dot \(1/2\) decreases its bearing angle. The two bridges remain contacts. With just a rim distortion, at most one rim gap exceeds \(\theta\), and it is at most \(H\). Thus \(G\ge2\pi-2\theta-H>2\phi_1\) in that last case, also impossible. Both strict angular gates are checked.

With two distortions and \(W\ge1/4\), each is at least \(1/12\) since the other is at most \(1/6\). At the intermediate radius we therefore have seven pairs with dot at most \(1/2\), two with dot at most \(5/12\), and at most one additional overlap with dot at most \(1/3\). The price is at most \(1.900185316\). With two distortions and \(W<1/4\), one slot has distortion below \(1/8\), so deduct \(C(1/8)+C(1/6)\). With three or more distortions and \(W<7/20\), choose one slot of distortion at most \(7/60\) and two other slots, so deduct \(C(7/60)+2C(1/6)\).

Use the inherited quadrilateral–pentagon sector bound for the last two cases. Its input \(W_q\) is the dot deficit on the four quadrilateral sides. All its geometric inequalities hold independently of the total distortion cutoff. The earlier certificate evaluated \(W_q\le0.275\). Here the identical formula is evaluated on \(W_q\le1/4\) and \(W_q\le7/20\), respectively, using outward intervals of width \(1/200\). The credited price bounds are \(1.903281519\) and \(1.904484930\), respectively. [Original sector formula and rotation admission](../paper_b_above_four_all_cardinality_20261123/PROOF.md#the-quadrilateral-and-pentagon-faces)

## 3. The nine-edge open wheel

At a degree-five hub, all five spoke heights lie in \([1/3,1/2]\). The smaller bearing separation of any two rim directions is at least \(\ell=\arccos(7/16)\), as in the earlier proof. So all five consecutive gaps are less than \(\pi\), since any one gap at least \(\pi\) would leave four other gaps of size at least \(\ell\) with sum at most \(\pi\). Any nonconsecutive pair has smaller separation at least \(2\ell\), and its dot is at most \(1/4+(3/4)\cos(2\ell)<1/3\). Thus precisely four consecutive rim slots are short and one is missing. Rotate the cyclic labels so that the closing slot is the missing one. This is the open wheel used below.

Retain \(W<7/20\). For heights \(h,k\) and rim dot \(p\), write \(g(h,k,p)=\arccos((p-hk)/\sqrt{(1-h^2)(1-k^2)})\). For \(p\in[1/3,1/2]\), \(g\) increases with either height, because the derivative of its cosine in \(h\) has sign \(ph-k<0\). It decreases with \(p\).

Divide the height range into the three closed bands with endpoints \(1/3,7/18,4/9,1/2\). For any five-band assignment, let \(l_i,u_i\) be its height endpoints and put \(W_{\rm sp,min}=\sum_i(1/2-u_i)\). Discard the assignment if this exceeds \(7/20\). Each short gap has lower \(g(l_i,l_{i+1},1/2)\) and upper \(g(u_i,u_{i+1},1/2-\min(1/6,7/20-W_{\rm sp,min}))\). The missing gap has lower \(g(l_4,l_0,1/3)\) and upper \(2\pi\) minus the four short lower bounds. Outward endpoints give a box of allowed gaps, which must intersect the plane where their sum is \(2\pi\).

At spherical height \(z<1/r\) the cap of rim height \(h\) covers longitudes within half-width

\[
\omega(z,h)=\arccos\!\left(\frac{1/r-zh}{\sqrt{(1-z^2)(1-h^2)}}\right)
\]

of its azimuth, with width zero if the quotient is at least one. The value at the south pole is zero. The quotient has derivatives with signs \(h/r-z\) in \(h\) and \(z/r-h\) in \(z\). In either variable every interior extremum is a minimum, so the smallest width on a rectangle of heights and a vertical panel occurs at a corner. At \(z\ge1/r\) the hub already covers the sphere slice.

For a gap \(g_i\) between consecutive directions, its uncovered longitude is at most \((g_i-\omega_i-\omega_{i+1})_+\) from its two endpoint caps. For any fixed height-band assignment, replace each width on a panel by its corner lower bound. Summing and integrating gives a convex, coordinatewise nondecreasing upper function of the gaps. If the box might be feasible, the calculation increases the required sum to the smaller of the upper enclosure of \(2\pi\) and the sum of the upper bounds. Every actual gap vector can be increased coordinatewise to a vector in the box with that sum. A convex upper bound on the box section is maximized at a vertex. Each vertex is obtained by fixing at least four gaps at endpoints and solving for the remaining one.

The exact calculation enumerates all band assignments and vertices of these rational box sections. It integrates the upper function with 768 panels from \(-1\) to \(1/r\) using rational panel lengths, inward width floors, and outward gap ceilings on the \(10^{-12}\) angle grid. Sphere area in longitude-height coordinates is \(d\lambda\,dz\). This gives a price at most \(1.895483655\) before credits. [Open-wheel certificate](verify_40306.py)

## 4. From the signed local bill to all finite packings

On the ordinary six-core \(Y\), sum (1) with the inherited prices for degrees seven through eleven, including the already funded marked-wheel increments. Degree twelve contributes zero contact-only area. Use the single physical debit from Section 1 to cancel the attributed credits. With \(n_j\) the current degree counts, this proves

\[
A\le\sum_{j=6}^{11} b_j(12-j)n_j,\qquad
(b_6,\ldots,b_{11})=(1.904585,1.9026161,1.873010,1.832564,1.832552,1.893539).
\]

Here \(A\) is actual exterior area of the enlarged union of the same ordinary core. The argument uses arbitrary degree-six stars. Noncontact pairs in the credit calculation are actual pairs of the same current core.

Reuse the two compatible volume lower bounds from the earlier finite proof. For \(M=|Y|\), write \(v_D\) for the dodecahedron volume, \(v_F=4\sqrt2\), \(k=(r^3-1.259^3)/(3r^2)\), and \(Q=\tfrac12\sum_{j=6}^{11}(j+2)n_j\). The exposed sector contributes \(kA\) to both volume bounds, and the native retained cells contribute the second floor. Isoperimetry gives

\[
\max\{v_D M,\ v_FM-(v_F-v_D)Q\}\le (A/(36\pi)^{1/3})^{3/2}-kA .
\]

For a nonempty core the positive volume and the area bound imply \(D(Y)>0\). Assume \(D(Y)\le aM^{2/3}\) for \(a=4.0306\), and set \(n=M^{1/3}\), \(w_j=(12-j)n_j/(2D(Y))\), \(b=\sum_jw_jb_j\), \(\zeta=v_D/v_F\). The right side of the last display is convex in \(A\). Its value at \(A=0\) is zero and both floors are positive, using \(Q\le13D(Y)\) and \(M\ge7\). Its other endpoint, \(A=2baM^{2/3}\), must therefore dominate both floors. With

\[
\theta(b)=\sqrt{(ab)^3/(144\pi)},\qquad \mu(b)=2kb/v_F,\qquad
\lambda(w)=(1-\zeta)\sum_j w_j(j+2)/(12-j),
\]

this implies \(\zeta\le\theta(b)-a\mu(b)/n\) and \(1\le\theta(b)+a(\lambda(w)-\mu(b))/n\). The right sides are convex over the degree-weight simplex, so checking its vertices suffices. For \(n\le31.28\) the first right side increases in \(n\). For \(n\ge31.28\) the second is affine in \(1/n\) and is controlled by the two endpoints \(1/31.28\) and zero. The exact rational verifier gives strict contradictions at all required endpoints. Its smallest certified margin exceeds \(1.15\times10^{-6}\).

Finally the previous paid-pruning proof applies with this value of \(a\). Removing current vertices of degree at most five saves at least one unit of deficit per deletion. The empty core is handled by the degeneracy bound, cores of size 7 through 11 by the complete-graph exclusion and Turán's bound, and size 12 by the bound of two common contacts per triple of sites. For size at least 13 the concavity of \(N-M+aM^{2/3}\), the strict bound at \(M=N\), and integrality at \(M=13\) suffice because \(a^3\,13^2>22^3\) and \(N+10>aN^{2/3}\). The checker revalidates every numerical inequality in that argument with the new \(a\). [Full volume and pruning proof](../paper_b_above_four_all_cardinality_20261123/PROOF.md#4-finite-volumes-and-the-all-cardinality-transfer)

## Reproduction

Run the Python program [verify_40306.py](verify_40306.py) from this directory with bytecode writes disabled and assertions enabled. The checker uses the inherited outward-rational interval library and the earlier proof's lens, width and scalar enclosure helpers. The comparison decisions use integer or rational bounds. The earlier graph census, ten-edge wheel certificate, and inherited degree-seven through twelve prices are used in the proof.
