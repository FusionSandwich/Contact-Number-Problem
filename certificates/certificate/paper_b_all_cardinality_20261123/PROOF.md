# Paper B finite-cardinality extension

23 November 2026. Write \(D(X)=6|X|-E(X)\), with \(E(X)\) counting all unordered unit-distance pairs. The target is \(D(X)>4.03|X|^{2/3}\) for every nonempty finite unit-separated packing in \(\mathbb R^3\).

This continuation proves the target for \(1\le |X|\le1331\), for packings whose ordinary six-core is empty or spends at most \(31/1000\) of its deficit on degree-six sites, and for \(|X|\ge24{,}642{,}171{,}000{,}000\). It reduces the general all-cardinality theorem to an exposure bound of \(6\cdot1.9048\) at an arbitrary degree-six centre, or to a corresponding aggregate bound that also pays the already allocated wheel credit. The general degree-six bound remains open in this continuation.

## 1. Exposed directions add volume beyond the truncated dodecahedral cell

Double the centres, so that the packing balls have radius one. Let \(r=1.58731\), \(t=1.259\) and \(L=4t^2\). For a finite configuration \(Y\), let \(U_r(Y)\) denote the union of the radius-\(r\) balls at its doubled centres. Work at one such centre, translated to zero. Let \(P\) be its Voronoi cell and \(H=\{u\in S^2:ru\in P\}\). Its exposed area is \(A_x=r^2\sigma(H)\). Up to null sets this is the area of its exterior spherical patch. Bisectors are null for volume, and pairwise sphere intersections are null for area.

Hales–McLaughlin's truncation has volume at least \(v_D=10(3-\sqrt5)\sqrt{5-2\sqrt5}\). Their truncation is the intersection of \(P\) with the union of the ball of radius \(t_{\rm dod}=\sqrt3\tan(\pi/5)<t\) and specified tetrahedra. Each tetrahedron has vertices \(0,v_1,v_2,v_3\) at original packing centres with all mutual distances at most \(2t_{\rm dod}\). Their additional triangle-circumradius constraint can be dropped for the following disjointness argument. [The dodecahedral conjecture, Theorem 2.1 and §2.1](https://www.cs.cmu.edu/~seanmcl/papers/McLaughlin-Dodec.pdf)

First the entire truncation lies in \(P\cap B(0,r)\). If \(p\in P\) is a convex combination of a tetrahedron's four vertices, with weights \(\lambda_i\), the nearest-centre inequalities give

\[
 |p|^2\le\sum_i\lambda_i|p-v_i|^2
 =\sum_{i<j}\lambda_i\lambda_j|v_i-v_j|^2\le3L/8<r^2.
\]

Next no positive ray in an exposed direction meets any of these tetrahedra. Otherwise on that ray there is a point \(q=|q|u\) in the opposite triangle, obtained by normalizing the three non-origin barycentric weights. Write \(m=\sum_{i=1}^3\eta_i|v_i|^2\in[4,L]\) for those normalized weights. The inequalities at \(ru\) give \(u\cdot v_i\le |v_i|^2/(2r)\), hence \(|q|\le m/(2r)\). The variance identity and \(\sum_{i<j}\eta_i\eta_j\le1/3\) also give \(|q|^2\ge m-L/3\). This contradicts \(m-m^2/(4r^2)>L/3\). The latter concave quadratic is checked at both rational endpoints in `verify_transfer.py`.

By convexity of \(P\), the radial sector \(t<\rho\le r,\ u\in H\) lies in \(P\) and is disjoint from the published truncation. Its volume is \(kA_x\), where

\[
 k=\frac{r^3-t^3}{3r^2}.
\]

Consequently every cell contributes at least \(v_D+kA_x\) to \(\operatorname{vol}U_r(Y)\). This uses actual exposed directions against all centres of the same packing. A contact-only area upper bound cannot be used as the area of this sector.

## 2. Two compatible volume bounds on the ordinary six-core

First let \(Y\) itself have minimum contact degree six. Write \(N=|Y|\), \(D=D(Y)\), and \(A=\sum_x A_x\). The preceding argument gives \(V\ge v_D N+kA\), where \(V=\operatorname{vol}U_r(Y)\).

Write \(n_j\) for the number of degree-\(j\) centres, and \(Z=\{x:d(x)<12\}\). Paper B's native protection proves that a degree-twelve centre with at most one neighbour in \(Z\) has a full native Voronoi cell of volume \(v_F=4\sqrt2\) and circumradius \(\sqrt2<r\). Such a centre has \(A_x=0\), so it supplies \(v_F\) in place of \(v_D+kA_x\). There are at most \(Q=\tfrac12\sum_{j=6}^{11}(j+2)n_j\) centres outside this protected class. In fact there are \(|Z|\) defective centres, and each other unprotected centre uses at least two edges from \(Z\) to its complement. This gives a second bound

\[
 V\ge v_FN-(v_F-v_D)Q+kA.
\]

The exposure prices used here are the following. The degree-six bound is the unrestricted October contact-only estimate at this same radius. Degrees seven through eleven use the split-wheel Paper B estimates, with the genuine marked degree-seven costs funded once by Paper B's simultaneous disk allocation. In particular the budget of \(1.9026161\) in that row is after accounting for the allocated credit. The stored higher-precision per-degree entries are rounded outward in this table.

| Degree \(j\) | Price \(b_j\) per missing contact |
|---|---:|
| 6 | 1.974524 |
| 7 | 1.9026161 |
| 8 | 1.873010 |
| 9 | 1.832564 |
| 10 | 1.832552 |
| 11 | 1.893539 |

These combine to \(A\le\sum_{j=6}^{11} b_j(12-j)n_j\). The October degree-six contact-only price is inserted before the same physical disk debit as the degree-seven price. This works on the full ordinary six-core and needs no native hypothesis on its degree-six sites. At degree twelve the actual area is zero. [October exposure estimate and inherited branches](https://github.com/FusionSandwich/Math/blob/47c4093cbe215c387aa8b3d887bb8facd25e90b5/erdos_1084/continuations/three_d/radius_global_optimum_20261029/PHYSICAL_TAU400_BISECTED_UNRESTRICTED_COEFFICIENT.md) · [Replayed October certificate](../paper_b_scope_compile_audit_20261123/baseline/verify_physical_tau400_bisected_replay.log) · [Paper B price table and wheel proof](../paper_b_split_wheel_candidate_20261116/manuscript/sections/scalar_native.tex) · [Physical debit](../paper_b_split_wheel_candidate_20261116/manuscript/sections/debit_transfer.tex)

## 3. Exact transfer at coefficient 4.03

Let \(a=4.03\), \(n=N^{1/3}\), \(w_j=(12-j)n_j/(2D)\), \(b=\sum w_jb_j\), \(\zeta=v_D/v_F\) and \(K=(36\pi)^{1/3}\). Here \(D>0\) for a nonempty core, because otherwise the area cap would be zero and the positive cell volumes contradict \(KV^{2/3}\le A\). The weights sum to one by the handshake identity. The two volume bounds give, for any \(s\in[0,1]\),

\[
 v_F[\zeta+(1-\zeta)s]N - s(v_F-v_D)Q
 \le (A/K)^{3/2}-kA.
\]

Suppose \(D\le aN^{2/3}\). The left side is positive since \(Q\le13D\), \(v_D/v_F>0.98\), and a nonempty six-core has \(N\ge7\). The convex function \((A/K)^{3/2}-kA\) on \([0,2baN^{2/3}]\) attains its maximum at an endpoint, and its value at zero is zero. Substituting the other endpoint and \(Q/D=\sum w_j(j+2)/(12-j)\) gives the necessary inequality

\[
 \zeta+(1-\zeta)s\le
 \left(\frac{(ab)^3}{144\pi}\right)^{1/2}
 +\frac{a}{n}\left[s(1-\zeta)\sum_j w_j\frac{j+2}{12-j}-\frac{2kb}{v_F}\right]. \tag{*}
\]

For fixed \(n,s\), the right side is convex in the degree weights. Its maximum over allowed prices is therefore bounded by the largest value at a single degree. It is affine in \(1/n\) at each such degree. The [exact verifier](verify_transfer.py) checks the following gates with outward rational bounds, using Machin's formula for \(\pi\).

- All six degrees fail \((*)\) for \(n\le10\) with \(s=0\), and for \(10\le n\le11\) with \(s=3/4\). Thus \(D>4.03N^{2/3}\) on ordinary six-cores of size at most \(1331\).
- With degrees seven through eleven, \((*)\) fails for \(n\le31\) with \(s=0\), and for \(n\ge31\) with \(s=1\), checking \(n=31\) and \(1/n=0\) in the latter case. This holds at every size when the six-core has minimum degree at least seven.
- More generally impose \(w_6=3n_6/D\le31/1000\). This cuts the degree-weight simplex along one plane. Besides the pure vertices of the other degrees, its vertices are mixtures of degree six with one other degree, with degree-six weight exactly \(31/1000\). Jensen's inequality bounds the value at each such mixture by the mixture of the individual degree values. The checked gates are \(n=36\) at \(s=0\) for the small-size half, and \(n=36\) and \(1/n=0\) at \(s=1\) for the large-size half. This gives the target at every size for these six-cores.
- Replacing the degree-six price by \(1.9048\) makes both of the preceding \(n=31\) gates and the limit gate pass with degree six included. Hence a bound \(A_x^{\rm con}\le6\cdot1.9048\) for every real six-contact star would complete the theorem. A weaker sufficient input is that the total of actual degree-six areas **plus any wheel credit allocated at those same endpoints** is at most \(6\cdot1.9048\,n_6\). The latter version still counts each physical debit once. The explicit scalar ceiling for a standalone six-star price in the large-size gate is \((1152\pi)^{1/3}/(2a)=1.9048717545\ldots\).

### Paid pruning back to the original packing

Delete vertices of current degree at most five, retaining a core of size \(M\). Each removal pays at least one deficit, so \(D(X)\ge N-M+D(Y)\). If the core is empty and \(N\ge5\), five-degeneracy gives \(D(X)\ge N+15\). For \(N\le4\), use the complete-graph bound. If \(7\le M\le11\), the contact graph is \(K_5\)-free, since five mutually equidistant points need four dimensions. Turán's bound \(E(Y)\le3M^2/8\) and integrality yield \(D(Y)-M\ge10\). If \(M\ge12\) and the core satisfies the target, the concavity in \(M\) of \(N-M+aM^{2/3}\) bounds it below by its smaller endpoint on \([12,N]\). The endpoint at \(N\) is the target; the endpoint at 12 exceeds \(N+9\), yielding \(D(X)\ge N+10\) by integrality if that endpoint controls. Finally \(N+10\ge 3(10/4)^{1/3}N^{2/3}>aN^{2/3}\) by AM–GM. This proves the advertised small-size and seven-degree cases for the original packing and the conditional extension for every \(N\).

In particular, a minimal-cardinality counterexample must itself be a six-core and have more than \(31D/3000\) degree-six sites. Its core must include an unresolved six-star type from Section 5.

## 4. Unrestricted large-size improvement from the protected residual

For the large-size tail, use the Paper B protected residual \(Y\) and its marked-credit exposure bound \(A(Y)\le2BD'\) with \(D'=D(Y)\le D(X)=D\) and \(B=1.9026161\). It retains at least \(N-13D-\ell\) originally protected centres, where \(\ell\le D-D'\) counts the paid removals. We show that each contributes \(v_F+kA_x(Y)\) in its actual residual cell.

If all original contacts at a protected centre survive, its native cell is unchanged and \(A_x(Y)=0\). Otherwise, choose a deleted contact at \(2u\), with \(u\) a unit vector. The cylinder \(\{zu+w:1<z\le7/6,\ w\perp u,\ |w|\le2/5\}\) is inside \(B(0,t)\) and outside the original cell. Every other original contact direction \(v\) satisfies \((zu+w)\cdot v\le7/12+2/5<1\). Noncontact centres cannot cut the cylinder because the native shell puts them at distance at least \(2\sqrt2\). The cylinder is therefore in the actual residual Voronoi cell.

For FCC the old cell outside the ball of radius \(t\) has volume at most \(8(\sqrt2-1.23)^3\). To see this, let \(a\) be the largest absolute coordinate. If \(a\le1/\sqrt2\), the squared norm is at most \(3/2\). For \(1/\sqrt2\le a\le1.23\), the pair-sum cell constraints give squared norm at most \(a^2+2(\sqrt2-a)^2\), below \(t^2\) at both endpoints and hence throughout. The remaining six coordinate tips have slice area at most \(4(\sqrt2-a)^2\), which gives the stated volume bound. For HCP the radial-clipped volume equals the FCC value. Orient both shells along a close-packed layer. The six equatorial contacts confine horizontal radius to \(2/\sqrt3\). Each off-equator contact vector has horizontal norm \(2/\sqrt3\), so its halfspace is redundant in the opposite vertical half-space, by dot product at most \(4/3<2\). Within each vertical half-space, the three same-side coordinates comprise one of the two congruent triangular hollows of the equatorial hexagon. Rotating by \(\pi/3\) exchanges them and preserves ball clipping. The clipped half-cell volumes thus agree. [Native cell coordinates](../paper_b_completion_20261115/sections/protected.tex)

The cylinder has volume \(2\pi/75>8(\sqrt2-1.23)^3\). It recovers the full \(v_F\) within radius \(t\) in the residual Voronoi cell, disjoint from the exposed sector outside that radius. This proves the protected-survivor bound. The other residual centres have the local bound from Section 1. Discarding their basal volume, and writing \(c=(1152\pi)^{1/3}/(2B)\), gives

\[
 N\le13D+(D-D')+\max\{0,(D'/c)^{3/2}-(2Bk/v_F)D'\}.
\]

The right side is convex in \(D'\in[0,D]\). Evaluating its endpoints gives

\[
 N\le\max\{14D,(13-2Bk/v_F)D+(D/c)^{3/2}\}.
\]

Both terms are increasing in \(D\). The exact check at \(n=29100\) excludes \(D\le 4.03N^{2/3}\) for every larger \(n\), lowering the previous sufficient cutoff from \(31774^3\) to \(29100^3=24{,}642{,}171{,}000{,}000\).

## 5. Remaining six-star domain

Write \(e\) for the number of pairs of contact directions with dot product strictly above \(1/3\). For such an edge \(ij\) put \(p_{ij}=u_i\cdot u_j\), and let \(W=\sum_{ij}(1/2-p_{ij})\). Let \(P=A_x^{\rm con}/6\). The ten-edge case admits the stronger bound \(P<1.898\) below. The other checked branches give \(P<1.9048\) whenever

| Short edges \(e\) | Sufficient condition |
|---|---|
| At most six | All such stars |
| Seven | \(W\ge 11/1000\) |
| Eight | \(W\ge9/50\) |
| Nine | \(W\ge7/20\), or every short edge has angle in \([\pi/3,\pi/3+1/600]\) |
| Ten | All such stars |

The existing contact short-graph bound gives \(e\le10\). Thus the unresolved contact-only price is now confined to seven, eight or nine edges with \(W\) below the corresponding threshold, subject to the additional near-equilateral exclusion at nine edges. The alternative of a joint volume-and-credit bound is still available.

For the first four rows, set \(R_*=\arccos\sqrt{2/3}\) for the auxiliary cap radius and \(L_0\) for the radius-\(R_*\) cap overlap at separation \(\pi/3\). With \(p\) the dot product, the overlap has derivative \(2\sqrt{p-1/3}/[(1+p)\sqrt{1-p}]\) on \([1/3,1/2]\). It is increasing there. In the interior its logarithmic derivative is \(1/[2(p-1/3)]-1/(1+p)+1/[2(1-p)]>0\). The overlap is therefore below the chord \(6L_0(p-1/3)\). As triple overlaps have zero area at \(R_*\), the free-area proxy is at most \(4\pi-6C_{R_*}+(e-6W)L_0\). Paper B's monotone spherical-neighborhood map \(\Phi\) gives \(P\le(r^2/6)\Phi(4\pi-6C_{R_*}+(e-6W)L_0)\). The four outward interval comparisons are in [the six-star verifier](verify_six_star.py).

The nine-edge near-equilateral condition inherits the exclusion of physical \([4,5]\) faces at width \(1/400\) from the October certificate. The \([4,4,4]\) partition is impossible by the earlier spherical area argument. For the remaining \([6]\) face, the inherited oriented development enumerates 14 triangulations and excludes six by forced extra short edges. For the other eight, every grid cell is either proved covered by a spherical cap or charged its full area. The \(180\times360\) grid alone misses the target in one row at width \(1/600\). Refining that row to \(360\times720\) proves a uniform price below \(1.892\) on the stated width. [Fine-grid checker](verify_near_hex.py) · [Original grid result](near_hex_replay_1_600.log) · [Successful refined replay](near_hex_replay_1_600_refined.log)

### The complete ten-edge wheel

The earlier face classification excludes eleven edges and the ten-edge alternative of two quadrilaterals plus four triangles. It excludes the latter by forcing both quadrilaterals onto the small spherical area branch, where the total area is less than \(4\pi\). This leaves the five-wheel. Place the hub at the north pole. Let \(h_i\in[1/3,1/2]\) be the heights of its five rim rays, and let \(g_i\) be the consecutive azimuthal gaps. The triangular hub sectors occur in cyclic azimuthal order and sum to \(2\pi\). The cosine corresponding to a rim product \(q\in[1/3,1/2]\) is

\[
 \frac{q-h_i h_{i+1}}{\sqrt{(1-h_i^2)(1-h_{i+1}^2)}}.
\]

It increases with \(q\) and decreases with either height, since the sign of its first height derivative is the sign of \(qh_i-h_{i+1}<0\). Thus each gap lies in \([\ell,h]=[\arccos(7/16),\arccos(1/9)]\). [Face exclusions, §6](../multiscale_original_surface_20261115/history_foundations/sources/115/erdos_1084/continuations/three_d/unconditional_coefficients/README.md#6-quadrilateral-faces-and-the-degree-six-base-case) · [Earlier wheel admission, §4](../multiscale_original_surface_20261115/history_foundations/sources/115/erdos_1084/continuations/three_d/unconditional_coefficients/STRONGER_BOUNDS.md)

Set \(\alpha=\arccos(1/r)\). In the north the hub covers colatitudes up to \(\alpha\), apart from cap boundaries. For \(\alpha\le\theta\le\pi/2\) there is a rim ray at azimuthal distance at most \(h/2\). Its dot product with the point is at least \(\cos\theta/3+\sqrt{3/4}\cos(h/2)\sin\theta\). This lower envelope is concave on the interval. Its two endpoints exceed \(1/r\) by the exact check, so the northern hemisphere is covered up to null sets.

In the south, increasing every rim height to \(1/2\) at fixed azimuth can only reduce cap coverage. For a negative azimuthal cosine the dot product is nonpositive at every height. For a nonnegative one, both terms in \(-u h_i+\sqrt{1-u^2}\sqrt{1-h_i^2}\cos(\phi-\phi_i)\) are nonincreasing in \(h_i\), where \(u\in[0,1]\) is minus the vertical coordinate of the point. The displaced rays serve only to bound the covered area. At this latitude the equal cap half-width is

\[
 \omega(u)=\arccos\frac{1/r+u/2}{\sqrt{3/4}\sqrt{1-u^2}}
\]

when the ratio is below one, and zero otherwise. The uncovered longitude length is \(\sum_i(g_i-2\omega(u))_+\). This is convex and symmetric in the five gaps at fixed \(u\). On the box \([\ell,h]^5\) with their prescribed sum, every vertex has all but one coordinate at an endpoint. The exact checks \(\ell<2\pi-2(\ell+h)<h\) show that every vertex is a permutation of \((\ell,\ell,2\pi-2(\ell+h),h,h)\). The longitude bound at that tuple is nondecreasing in \(u\). Right endpoint summation over 1,024 intervals, with the outward lower width at each endpoint, gives an upper bound on its integral against \(du\), the spherical area element after integrating longitude. The certified physical price is below \(1.898\). [Exact numerical gates](verify_six_star.py)

These are ordinary finite inequalities and outward interval checks. The remaining seven-, eight- and nine-edge domains are the outstanding local geometry for the contact-only route.
