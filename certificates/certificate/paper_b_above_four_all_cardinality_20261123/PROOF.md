# A pure above-four bound at every cardinality

**Theorem.** Let \(X\subset\mathbb R^3\) be any nonempty finite set with mutual distances at least one, and let \(E(X)\) count unordered unit-distance pairs. With \(N=|X|\) and \(D(X)=6N-E(X)\),

\[
 D(X)>\frac{40001}{10000}N^{2/3}.
\]

This continuation uses the existing computer-assisted Paper B exposure bounds for degrees seven through twelve, the published Hales inputs and the independently checked finite-volume argument. The new parts are a uniform six-contact price below \(1.919\) and the all-cardinality transfer at that price. The finite graph census and the displayed scalar comparisons use exact rational or outward-rounded interval arithmetic. This is an ordinary computer-assisted proof.

## 1. Local exposure and notation

Double the coordinates and use enlargement radius \(r=1.58731\), angular cap radius \(\alpha=\arccos(1/r)\), and auxiliary cap radius \(R=\arccos\sqrt{2/3}\). A six-contact star has six unit directions \(u_i\) with \(p_{ij}=u_i\cdot u_j\le1/2\). Join short pairs \(p_{ij}>1/3\) by their minor great-circle arcs. Write \(e\) for the number of short edges and \(W=\sum_{ij\text{ short}}(1/2-p_{ij})\). The price \(P\) is \(r^2/6\) times the area left uncovered by the six angular \(\alpha\)-caps. [Paper B local geometry and normalization](../paper_b_completion_20261115/analytical_proof.tex)

The radius-\(s\) cap overlap at dot product \(p\) is zero for \(p\le 2\cos^2 s-1\). Above that threshold, with \(c=\cos s\), its area is

\[
 L_s(p)=2\pi-2\arccos\frac{p-c^2}{1-c^2}
 -4c\arccos\left(\frac{c}{\sqrt{1-c^2}}\sqrt{\frac{1-p}{1+p}}\right).
\]

Differentiation gives \(L_s'(p)=2\sqrt{1+p-2c^2}/[(1+p)\sqrt{1-p}]\). In particular \(L_R(p)\) is convex and increasing on \([1/3,1/2]\), as is seen from its derivative or the logarithmic derivative of that derivative. Write \(L_0=L_R(1/2)\) and \(C_R=2\pi(1-\cos R)\). The radius-\(R\) caps have no positive-area triple overlap. The usual spherical cap neighborhood comparison from radius \(R\) to \(\alpha\), denoted \(\Phi\), therefore gives

\[
 P\le \frac{r^2}{6}\Phi\bigl(4\pi-6C_R+(e-6W)L_0\bigr).
\]

Here \(6L_0(p-1/3)\) is the endpoint chord upper bound for each short intersection. The exact check gives \(P<1.919\) for nine edges when \(W\ge 0.275\). [Neighborhood comparison and spherical lens formulas](../paper_b_split_wheel_candidate_20261116/manuscript/sections/scalar_native.tex) · [Exact exposure gates](verify_exposure.py)

## 2. At most eight short edges

Use the intermediate radius \(s=\arccos(791/1000)\), where \(2\cos^2s-1>1/4\). On six directions, the graph of pairs with \(p>1/4\) has at most ten edges. To see planarity, two crossing minor arcs would give positively collinear convex combinations of their respective endpoints. Each combination has squared norm at least \((1+p)/2>1/2\), whereas their inner product is at most \(1/2\) by separation of the two pairs. Also no arc contains a different ray in its interior, by the same convex-combination norm bound. The graph's vertex degrees are at most five. In fact tangent bearings of any two neighbours differ by more than \(\pi/3\). The cosine formula for the bearing angle is increasing in their mutual dot product and attains its maximum at the two smallest possible spoke dots, since the spoke dots are above \(1/4\) and the mutual dot is at most \(1/2\). That maximum is at most \(7/15<1/2\).

A graph on six vertices with at least eleven edges is connected and has no cut vertex. In a disconnected planar graph the partition \(5+1\) can give at most nine edges, and smaller components give fewer. At a cut vertex the partition of the other five vertices is bounded by the planar counts for blocks of sizes \(5,2\) or \(4,3\), at most ten edges in total. All triangular faces are minor triangles. No other separated ray can be inside such a triangle, since the norm of a convex combination of its vertices is at least \(\sqrt{1/2}>1/2\). Every triangle angle is acute because the pair dots exceed \(1/4\) and any product of two of them is at most \(1/4\). A triangulation would therefore require degree at least five at every vertex, contradicting its degree sum 24. Eleven edges would leave six triangles and one quadrilateral. Each triangle has area at least \(A_0=3\arccos(1/3)-\pi\). For example the determinant in the solid-angle formula is minimized at three dots of \(1/2\), as its derivative in one dot has the sign of the product of the others minus that dot. The solid-angle denominator is largest at that same triple. Each triangle also has area less than \(\pi/2\) by acuteness. Write

\[
 Q_m(P)=2\pi-\sqrt{4\pi^2-P^2}
\]

for the upper small-area branch at perimeter at most \(P<2\pi\) of an \(m\)-gon. With \(P=4\arccos(1/4)\), the exact checks give \(Q_4(P)<\pi\) and \(Q_4(P)<6A_0\). The former excludes the small branch, since the sum would be below \(4\pi\), and the latter excludes the large branch, since its complement contains six triangles.

Thus among the at most ten overlapping pairs at radius \(s\), at most eight have dot above \(1/3\). Two-term inclusion–exclusion bounds the uncovered area by \(4\pi-12\pi(1-\cos s)+8L_s(1/2)+2L_s(1/3)\). The spherical neighborhood comparison from \(s\) to \(\alpha\) gives price below \(1.907113\). The exact checker encloses these comparisons. [Exposure gates](verify_exposure.py)

## 3. Short graphs with nine or ten edges

We use the earlier short-graph admission at threshold \(1/3\). Five rays have at most seven short edges. The six-ray nine-edge graph is connected and biconnected. Otherwise the largest disconnected component on five vertices supplies at most seven edges, and a cut splitting the other five vertices as \(1+4\) or \(2+3\) allows at most eight edges. The only nine-edge nontriangular face lists are \([6]\), \([4,5]\) and \([4,4,4]\). The last is excluded by the established quadrilateral bounds. If all three quadrilaterals are small, \(3Q_4(4\arccos(1/3))+2A_{\max}<4\pi\). If one is large, its complement contains two small quadrilaterals and two triangles, with total at least \(4A_{\rm iso}+2A_0>Q_4(4\arccos(1/3))\). Here \(2A_{\rm iso}\) is the established small quadrilateral area floor, and \(A_{\max}=3\arccos(1/4)-\pi\). The earlier face exclusion also gives \(e\le10\) and identifies the ten-edge case as a five-wheel. Its independently checked price is below \(1.898\). [Short graphs and the five-ray bound](../multiscale_original_surface_20261115/history_foundations/sources/115/erdos_1084/continuations/three_d/unconditional_coefficients/README.md) · [Quadrilateral floor and geometric admission](../paper_b_split_wheel_candidate_20261116/manuscript/sections/triangles_quad.tex) · [Ten-edge wheel proof](../paper_b_all_cardinality_20261123/PROOF.md#the-complete-ten-edge-wheel)

### Nine edges with a degree-five hub

The five spoke heights \(h_i\) above the hub equator lie in \([1/3,1/2]\). All successive azimuthal gaps are at least \(\ell=\arccos(7/16)\) by the cosine formula for the tangent angle. Nonconsecutive rim vertices cannot be a short pair. Their minor azimuthal separation is at least \(2\ell>\pi/2\), giving dot at most \(1/4+(3/4)\cos(2\ell)<1/3\). The four rim edges therefore occupy four consecutive-pair slots. Their gaps are at most \(H=\arccos(1/9)\). The missing rim gap is at least \(\arccos(1/4)\), again by the tangent angle formula. All gaps are below \(\pi\), since the other four gaps are at least \(\ell\).

For \(W<0.275\) the sum of the five heights is above \(2.225\). Hence at least three heights are above \(49/120\). Those three vertices meet at least three distinct rim edges in the path of four short rim edges. Each of these three gaps is at least

\[
 L=\arccos\frac{1/2-(49/120)/3}{\sqrt{(1-(49/120)^2)(8/9)}}.
\]

The missing gap is at most \(2\pi-\ell-3L\). To bound coverage, slice the sphere by height \(z\). The hub covers \(z\ge1/r\). For an individual rim height \(h\), the half-width about its longitude is the arccosine of

\[
 \frac{1/r-zh}{\sqrt{(1-z^2)(1-h^2)}},
\]

or zero if this ratio is at least one. For \(z\le0\) the smallest width occurs at \(h=1/2\). On \([0,1/r]\) it is bounded below by the smaller width at \(h=1/3,1/2\), since the ratio has derivative in \(h\) of sign \(h/r-z\) and hence no interior maximum. For fixed \(h\) its derivative in \(z\) has sign \(z/r-h\), so each height panel uses the smaller of its two endpoint widths. If this uniform lower width is \(\omega\), the free longitude is at most \(\sum_i(g_i-2\omega)_+\). This is convex in the gaps. The checker enumerates the vertices of the box cut by the gap sum, using outward bounds on each endpoint and on the sum \(2\pi\). Inflating the sum to its upper endpoint can only increase the bound. The area element after longitude integration is \(dz\). The certified panel sum gives price below \(1.917450\). [Open-wheel gate](verify_exposure.py)

### Face sectors at the physical radius

For the remaining nine-edge stars, no \(\alpha\)-cap meets any short edge to which its centre is not incident. Indeed, a normalized convex combination along that short edge has dot at most \(\sqrt{3/8}<1/r\) with a distinct ray. Within a face the cap at a vertex consequently contributes its angular sector, and a lens on a boundary edge contributes half its area by reflection across the edge. Any cap at a vertex outside a face misses its interior, since a path within the cap to its centre would have to meet a nonincident edge. For a nonshort pair with an active lens, that connected lens is in a single face. Its diagonal cannot cross a short edge: the product of the two convex-combination norms would exceed \(\sqrt{3/8}\sqrt{2/3}=1/2\), because an active nonshort pair has dot \(>2/r^2-1>-1/4\). The lens contains the diagonal midpoint, so it is in the face containing the diagonal, with both pair endpoints on that face's boundary. An arc cannot contain an extra ray because it has length below \(2\alpha<2\pi/3\). Thus two-term inclusion–exclusion in a simple face with \(m\) sides and area \(A_F\) gives a free-area upper bound

\[
 (1/r)A_F-(m-2)\pi(1-1/r)+\tfrac12\sum_{ij\subset\partial F}L_\alpha(p_{ij})
 +\sum_{\text{active nonshort lenses in }F} L_\alpha(p_{ij}).
\]

Every short triangular face is covered at \(\alpha\), by the earlier minor-triangle lemma. The analogous identity at \(R\) is exact with only the sector and the half-lens terms, since all nonshort lenses and positive-area triple intersections are absent. [Paper B local face formulas](../paper_b_split_wheel_candidate_20261116/manuscript/sections/scalar_native.tex)

### A flip-pair exclusion

Two common short neighbours of a short edge must be on opposite sides of its plane. For base dot \(p\) and the two spoke dots \(x,y\) of one neighbour, the squared plane projection is

\[
 \frac{(x+y)^2}{2(1+p)}+\frac{(x-y)^2}{2(1-p)}\le3/8.
\]

Convexity in \((x,y)\), and then in \(p\) at the rectangle corners, gives the checked bound on \([1/3,1/2]^3\). Along the normalized sum of the base directions the projection component is at least \(2/(3\sqrt3)\). Along the normalized difference its absolute component is at most \(1/6\). Neighbours on the same side would therefore have dot at least \(5/8+4/27-1/36>1/2\). On opposite sides their dot is at most \(3/8-5/8=-1/4\), so they have no physical \(\alpha\)-lens.

### The hexagonal face with no degree-five hub

The three triangulating diagonals divide the complement of the hexagonal face into four short triangles. The exact Catalan census with degrees at most four leaves two triangulations up to dihedral relabelling. One has triangles \(015,135,123,345\); the other has \(015,125,245,234\). For both, the three flip pairs have no lens. Every missing pair that skips a degree-four boundary vertex has dot at most

\[
 \tfrac14+\tfrac34\cos\bigl(2\pi-3\arccos(1/9)\bigr)=1/243.
\]

Indeed the three intervening short triangle angles on the triangulated side are each above \(\pi/3\) and at most \(\arccos(1/9)\). The complementary angle is therefore the smaller bearing angle and exceeds \(\pi/2\). The dot bound follows from heights at most \(1/2\) and horizontal factors at least \(\sqrt{3/4}\). In the first triangulation the only missing pairs left are three such skip pairs. In the second they are two such pairs and the pair \(03\).

For that last pair use the normalized sum and difference axes of the base \(u_2,u_5\), with the difference pointing toward \(u_5\). The direction \(u_0\) has positive difference coordinate \(y\), and its sum coordinate satisfies \(|x|\le \sqrt{1/2}\,y\). This follows from dots \(p_{05}\ge1/3\), \(p_{02}\le-1/4\) and the ratio of the difference to sum axis lengths, at most \(1/\sqrt2\). Direction \(u_3\) satisfies the reflected inequality with negative difference coordinate. Their normal coordinates have opposite signs. At vertex 5, the turn from 2 to 0 through 1 is the sum of two acute face angles, so 0 is on the same side of the base plane as 1. At vertex 2, the turn from 5 to 3 through 4 shows the opposite side for 3. It follows that \(p_{03}\le0\). Substituting the lens bounds and \(A_F\le4\pi-4A_0\) into the sector estimate gives prices below \(1.909887\) for both triangulations. [Hexagon graph checks](verify_census.py) · [Numerical gates](verify_exposure.py)

### The quadrilateral and pentagon faces

The exact rotation-system census at maximum degree four gives six candidate abstract graphs. The first two have four short triangles and cannot have only three triangular faces. The third contains a short \(K_4\), impossible in three dimensions by positive definiteness of its Gram matrix. Two further graphs contain a missing pair with three common short neighbours, including a short edge among those neighbours. By the flip-pair exclusion their missing pair has dot at most \(-1/4\), which is impossible with three common short neighbours:

For endpoints with dot \(p\le-1/4\), the antipodal case has no common short neighbour. Otherwise set \(c^2=(1+p)/2\), \(s^2=(1-p)/2\). In the orthonormal sum and difference axes any common short neighbour has coordinates \((a+b)/(2c)\) and \((a-b)/(2s)\), with \(a,b\in[1/3,1/2]\). The second coordinate has square at most \(1/90\). On projecting away that coordinate and normalizing, the sum coordinate lies in \([l,\min(1,Al)]\), with \(l=1/(3c)\) and \(A=3/(2\sqrt{89/90})\). On either common side of the endpoint plane the projected angles differ by at most \(\arccos(1/A)\): the difference \(\arccos l-\arccos(Al)\) increases up to \(l=1/A\), then the upper bound \(\arccos l\) decreases. Two common neighbours on the same side would have dot at least \((89/90)/A-1/90>1/2\). Thus at most two are possible. [Exact graph census and remaining rotation system](verify_census.py)

The surviving representative has triangles \(045,253,354\), quadrilateral \(0521\) and pentagon \(01234\). Put hub 5 at the north pole. The three successive rim gaps from 0 through 4 and 3 to 2 lie in \([\ell,H]\) from the open-wheel case. They sum to more than \(\pi\), with complementary gap \(G\) between \(2\pi-3H\) and \(\pi\). The ray 1 has height at most \(1/3\) and short pairs to 0 and 2. Its azimuth must be within \(\phi=\arccos(1/(4\sqrt2))\) of each end: its longitude cosine relative to either end is at least \((1/6)/\sqrt{8/9}\). Because \(G>\phi\) and the other arc exceeds \(2\phi\), ray 1 is in the complementary angular arc. Its azimuthal separations from 3 and 4 are at least \(2\pi-2H-\phi\) and at most \(H+\phi<\pi\). Put \(\xi=\cos(2\pi-2H-\phi)<0\). For rim height \(y\in[1/3,1/2]\) its dot with a ray of height \(z\le1/3\) in this angle range is bounded above by \(zy+\xi\sqrt{1-y^2}\sqrt{1-z^2}\), convex in \(z\). The endpoint \(z=-1\) gives at most \(-1/3\), and at \(z=1/3\) the expression increases in \(y\), giving at most \(1/6+\sqrt{2/3}\,\xi<-0.15\). Thus the extra lenses \(13,14\) have the small prices used in the gate.

The quadrilateral is on the small area branch: the radius-\(R\) sector identity and nonnegative pentagon free area force pentagon area at least \([3\pi(1-\cos R)-(5/2)L_0]/\cos R\). Together with three triangular areas this already exceeds the entire complement allowed for a large quadrilateral. The small quadrilateral therefore has area at least \(2A_{\rm iso}\). If \(02\) has an active lens, its diagonal is internal to this quadrilateral. All four vertices lie in the open hemisphere centred at the sum of 0 and 2, since both remaining vertices are short to both endpoints. Projecting from the sphere centre into the tangent plane maps the small quadrilateral to a bounded planar quadrilateral. If diagonal \(02\) were exterior, 1 or 5 would lie inside the minor triangle on 0, 2 and the other vertex. With total barycentric weight \(A\) on 0 and 2, a convex combination in this triangle has squared norm at least \((3/8)A^2+(2/3)A(1-A)+(1-A)^2\ge19/51>1/4\), since the base dot is above \(-1/4\) and both other sides are short. This contradicts separation from the triangle vertices. The lens \(02\) therefore supplies no pentagon debit. The remaining nonshort pairs \(03,24\) are flip pairs, and \(15\) is incident only to the quadrilateral. Hence the pentagon need only pay the two small lenses already bounded.

Let \(W_q\) be the sum of dot deficits on quadrilateral edges \(01,12,25,05\). Put \(c=1/r\) and \(P_q=4\arccos(1/2-W_q/4)\), an upper perimeter bound by concavity. The radius-\(R\) quadrilateral free-area bound is

\[
 (\cos R)Q_4(P_q)-2\pi(1-\cos R)+(2-3W_q)L_0.
\]

The spherical neighborhood estimate applies inside the same face because any path of length less than \(\alpha-R\) beginning in its actual \(\alpha\)-free set stays outside all \(R\)-caps and cannot cross a short side. For the pentagon, edges \(25,05\) lie in two actual triangular faces. The negative derivative of triangular area with respect to a dot product is above \(1/5\) on the short-edge cube. Indeed with \(\Delta=1+2xyz-x^2-y^2-z^2\) and \(S=1+x+y+z\), it is \(2(\sqrt\Delta+S(x-yz)/\sqrt\Delta)/(S^2+\Delta)\), with \(\Delta\ge1/2\), \(x-yz>0\) and \(S^2+\Delta=2(1+x)(1+y)(1+z)\le27/4\). Multiplication by \(c>3/5\) retains more than \(3/25\) of each of these two deficits in the pentagon area bound. For edges \(01,12\) the half-lens derivative is greater than \(1/2\) because \(L'_\alpha>1\) on \([1/3,1/2]\). Thus the pentagon free area is at most

\[
 c(4\pi-3A_0-2A_{\rm iso})-3\pi(1-c)+\tfrac52L_\alpha(1/2)+2L_\alpha(-0.15)-\tfrac3{25}W_q.
\]

Adding the quadrilateral's \(\Phi\) bound gives price below \(1.912286\) on \(0\le W_q\le0.275\), checked on 55 outward rational intervals. When the total distortion \(W\) is at least \(0.275\), the earlier chord gate already applies. This completes every nine-edge case. [Exact quadrilateral–pentagon bound](verify_exposure.py)

## 4. Finite volumes and the all-cardinality transfer

Let \(Y\) be the ordinary six-core with \(M=|Y|>0\) and \(D=D(Y)\). At the same physical radius \(r\), the exterior area of the enlarged-ball union satisfies \(A\le\sum_{j=6}^{11}b_j(12-j)n_j\) with prices

\[
 (b_6,b_7,b_8,b_9,b_{10},b_{11})=(1.919,1.9026161,1.873010,1.832564,1.832552,1.893539).
\]

The new degree-six bound is contact-only. It enters before the single simultaneous physical disk debit that pays all marked degree-seven centres. Degree twelve contributes zero at this radius. [Paper B price table and marked credit](../paper_b_split_wheel_candidate_20261116/manuscript/sections/scalar_native.tex) · [Original physical disk allocation](../paper_b_split_wheel_candidate_20261116/manuscript/sections/debit_transfer.tex)

Use the finite-volume lemma from the preceding continuation. At every site of the same packing its Voronoi cell truncated at \(r\) has volume at least \(v_D+kA_x\), where \(v_D\) is the dodecahedron volume, \(t=1.259\), and \(k=(r^3-t^3)/(3r^2)\). This follows from Hales–McLaughlin's truncated dodecahedral theorem and the disjoint sector outside radius \(t\) on each actual exposed ray. A degree-twelve site with at most one defective neighbour has a native cell of volume \(v_F=4\sqrt2\) and no exposure. There are at most \(Q=\tfrac12\sum_{j=6}^{11}(j+2)n_j\) other sites, by counting edges from defective vertices. Summing both lower volume bounds and applying isoperimetry gives

\[
 \max\{v_D M, v_FM-(v_F-v_D)Q\}\le (A/(36\pi)^{1/3})^{3/2}-kA.
\]

[Finite volume proof, §§1–2](../paper_b_all_cardinality_20261123/PROOF.md) · [Hales–McLaughlin, Theorem 2.1](https://www.cs.cmu.edu/~seanmcl/papers/McLaughlin-Dodec.pdf)

Here \(D>0\) follows from the positive volume and area inequality. Set \(w_j=(12-j)n_j/(2D)\), \(b=\sum_j w_jb_j\), \(n=M^{1/3}\), \(\zeta=v_D/v_F\), and \(a=4.0001\). If \(D\le aM^{2/3}\), then \(A\le2baM^{2/3}\). The right-hand side of the volume inequality is convex in \(A\), so its maximum over this interval occurs at zero or at the upper endpoint. Zero cannot dominate either positive volume floor at the sizes in question; for the retained one this follows from \(Q\le13D\) and \(M\ge7\). Abbreviate

\[
 \theta(b)=\sqrt{(ab)^3/(144\pi)},\quad \mu(b)=2kb/v_F,\quad
 \lambda(w)=(1-\zeta)\sum_j w_j(j+2)/(12-j).
\]

The endpoint then implies both \(\zeta\le\theta(b)-a\mu(b)/n\) and \(1\le\theta(b)+a(\lambda(w)-\mu(b))/n\). These right sides are convex on the degree-weight simplex. For \(n\le31\) the first is bounded above at \(n=31\). For \(n\ge31\) the second is bounded above by its values at \(n=31\) and \(1/n=0\), since it is affine in \(1/n\). Checking each single-degree vertex with rational enclosures gives strict contradictions in all these gates. [Exact finite transfer](verify_transfer.py)

Finally remove vertices of current degree at most five from the original packing. Such a deletion reduces deficit by at least one, so \(D(X)\ge N-M+D(Y)\). If the core is empty, five-degeneracy gives \(D(X)\ge N+15\) for \(N\ge5\); smaller \(N\) use the complete-graph estimate. A nonempty core has \(M\ge7\). For \(7\le M\le11\) its \(K_5\)-free graph has \(D(Y)-M\ge10\) by Turán and integrality. At \(M=12\) it has at most 47 edges. Any triple of distinct points has at most two common unit neighbours, by intersecting the equal-distance planes with a sphere. Thus \(\sum_v\binom{d(v)}3\le2\binom{12}3\), whereas at least 48 edges would give at least \(12\binom83\) by convexity of the integer binomial sequence. This again gives \(D(Y)-M\ge10\). For \(M\ge13\), concavity of \(N-M+aM^{2/3}\) in \(M\) gives its smaller endpoint on \([13,N]\). At 13 it exceeds \(N+9\), so integrality gives at least \(N+10\) if that endpoint controls; at \(N\) the core bound is strict. Finally \(N+10\ge3(10/4)^{1/3}N^{2/3}>aN^{2/3}\) by AM–GM. This establishes the theorem for every nonempty original packing.

## Reproduction

Run `python -B verify_census.py`, `python -B verify_exposure.py`, and `python -B verify_transfer.py` from this directory. The inherited ten-edge wheel's arithmetic can be replayed with `python -B ../paper_b_all_cardinality_20261123/verify_six_star.py`. These runs use the existing standard-library interval and graph code and require Python assertions to stay enabled.
