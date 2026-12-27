# Normal-flux bound

Appendix K uses the exposed-area bound, both volume floors, the estimate for the number of unprotected cells and zero exposure at degree twelve. This proof is analytic. Lean does not formalize it. The independent [rational interval checker](check_flux.py) and its [full output](check_flux.txt) cover both price vectors and all five rows.

## Analytic audit, with equation references

The appendix uses unnumbered displays. References below identify each display by its mathematical left side and its subsection label; these remain unambiguous in the manuscript.

1. **Theorem `thm:flux` (normalization).** The packing has contact distance one. The enlarged union U is in doubled coordinates, with physical sphere radius r=1.58731. Thus S=4*pi*r^2, v_F=4*sqrt(2), and the volume and area constants share the same normalization. `inputs.tex` defines A_out as all exposed sphere area, including any cavity boundaries, so A_out=Per(U) up to null sets. The flux argument does not accidentally substitute the boundary of a filled hull.

2. **Subsection `flux-area-bounds-give-a-smaller-bound-on-total-patch-flux`, display `D >= N-M+d`.** Deleting a vertex of current degree j<=5 changes the deficit by 6-j>=1. Summing the changes gives the inequality, independently of deletion order. When the core is nonempty, its positive volume gives positive perimeter; the area inequality then forces d>0. The degree weights are defined only in this nonempty case.

3. **Same subsection, display `|m_i| <= a_i-a_i^2/S`.** For a fixed sphere area a, rearranging the normal component in the direction of m gives the polar cap of that area. A radius-r cap of opening theta has area a=2*pi*r^2*(1-cos(theta)) and integrated axial normal pi*r^2*sin(theta)^2=a-a^2/S. This is valid throughout 0<=a<=S. No per-site paid area bound is used.

4. **Same subsection, display `F <= 2d(b-b^2/(S*tau))`.** There are at most sum(n_j)=2d*tau positive-area patches, since degree-twelve sites have zero area. Cauchy--Schwarz therefore gives sum(a_i^2)>=A^2/(2d*tau). The function A-A^2/(2d*S*tau) is increasing for A<=d*S*tau. The required endpoint condition follows from b<=B<S/12 and tau>=1/6: 2b<S/6<=S*tau. Consequently substituting A<=2db is legitimate. This is a total-area argument and does not redistribute or count disk credits twice.

5. **Same subsection, tangent display and `F <= 2d*beta`.** The difference between the tangent expression and b-b^2/(S*tau) is exactly `(b-p*tau)^2/(S*tau)>=0`. The tangent is linear in degree weights. Its vertex j has value `(1-2p/S)*b_j+p^2/(S*(12-j))`. At j=11 this equals beta=p-p^2/S. All other vertices are strictly smaller for both price vectors; exact numerical evidence is given below.

6. **Subsection `flux-a-finite-inequality-via-convolution`, the gradient/convolution identity and translation bound.** A finite union of balls has finite perimeter. Convolution of its finite distributional gradient measure with the normalized ball indicator lies in L1, so f is compactly supported and in W^(1,1). The sign in `-gradient f=(nu dS)*eta` is consistent with the outward normal. The directional BV translation bound gives, for a radius-ell ball, `||eta(. -h)-eta||_1 <= 3|h|/(2ell)`: the numerator is 2*pi*ell^2*|h| and the ball volume is 4*pi*ell^3/3.

7. **Same subsection, centroid variance display and the bound `||gradient f||_1 <= F+(3r/(2ell))*sqrt(A^2-F^2)`.** On one supporting sphere, x=c+r*nu, so the area centroid is z=c+r*m/a. Expanding the square gives the stated variance exactly. Translate each kernel to z, split off m*eta, and apply the translation bound followed by Cauchy--Schwarz on the patch. This gives `|m|+(3r/(2ell))*sqrt(a^2-|m|^2)`. Weighted concavity of sqrt(1-t^2), with weights a/A, yields the displayed sum bound. Its hypotheses 0<=|m|/a<=1 hold.

8. **Same subsection, the definition of H_ell.** The preceding expression increases in A for fixed F, so replace A by 2Bd first. At that endpoint it increases in F on 0<=F<=2beta*d provided `B^2-beta^2-(3r*beta/(2ell))^2>=0`. The exact gates are strictly positive at ell=7, and increasing ell relaxes the condition. Thus replacing F by 2beta*d is legitimate. Beta is positive and strictly below B in both versions.

9. **Same subsection, volume-loss display `V-integral(f^(3/2)) <= integral(f(1-f))`.** Since 0<=f<=1, one has f^(3/2)>=f^2. Also integral(f)=V. Fubini and independence give `integral(f(1-f))=(1/2)*E||1_U(. -Z)-1_U(. -Z')||_1`. After the directional translation inequality, rotational invariance reduces the factor to half the expected absolute difference of the two projected coordinates. The projection CDF is G(t)=1/2+3t/4-t^3/4 on [-1,1]; direct rational integration gives integral G(1-G)=9/35 exactly. There is no missing factor two.

10. **Same subsection, volume floor and the display preceding the Sobolev bound.** Equations `eq:two-volume-floors` and `eq:outside-native-count` imply `V-kA>=v_F*M-13(v_F-v_D)*d` because v_F>v_D. Since 9ell/35-k>0 for ell>=7, combining this with the volume-loss estimate and A<=2Bd gives `integral(f^(3/2))>=v_F*M-C_ell*d`. The sign in C_ell and the factor 2B are correct.

11. **Same subsection, Sobolev display `||gradient f||_1 >= (36pi)^(1/3)*(integral(f^(3/2)))^(2/3)`.** Coarea and isoperimetry yield `||gradient f||_1 >= (36pi)^(1/3)*integral |{f>t}|^(2/3) dt`. Layer cake and the integral triangle inequality give `||f||_(3/2) <= integral |{f>t}|^(2/3) dt`. Combining them gives the stated direction and constant. Consequently `integral(f^(3/2)) <= (2H_ell*d)^(3/2)/sqrt(36pi)`. This last use does not require the lower volume expression v_F*M-C_ell*d to be positive.

12. **Same subsection, boxed finite inequality / Theorem `thm:flux` (b).** Put t=N-M>=0. The core inequality plus C_ell>=v_F gives `v_F*N <= C_ell*(d+t)+(2H_ell*d)^(3/2)/sqrt(36pi)`. Since D>=d+t and D>=d, replacing both arguments by D proves the boxed statement. The empty core is covered by d=M=0 and D>=N, using C_ell>=v_F. The empty packing itself gives 0<=0. No small-N exception is needed for this finite inequality.

13. **Subsection `flux-what-the-bound-gives`, the sufficient-conditions display.** Under D<=a*N^(2/3), divide the finite inequality by N. Since N^(1/3)>=n0, its linear term is at most C_ell*a/n0. Provided Vgap=v_F-C_ell*a/n0>0, the strict comparison `(2aH_ell)^3<36pi*Vgap^2` contradicts the finite bound. Positivity justifies squaring; no rounding down of the right side is assumed.

14. **Same subsection, asymptotic passage / Theorem `thm:flux` (a).** On a sequence with bounded D/N^(2/3), choose ell=N^(1/6). Then C_ell=O(N^(1/6)), so C_ell*D/N=O(N^(-1/6))->0, while H_ell->beta. The limiting inequality is `v_F <= (2beta*q)^(3/2)/sqrt(36pi)` along a convergent normalized-deficit subsequence. Since v_F^2=32, this rearranges to `q >= (144pi)^(1/3)/beta`. A finite liminf can be approached on a bounded subsequence; an infinite liminf needs no argument. Thus the choice of ell, limit, and coefficient are correct.

## Independent numerical certificate

All brackets in this section are outward rounded rational enclosures, not floating-point approximations. Constants common to both versions satisfy

| Quantity | Certified enclosure |
|---|---|
| v_F | [5.656854249492, 5.656854249493] |
| v_D | [5.550291028515, 5.550291028516] |
| k | [0.265086005602, 0.265086005603] |
| beta, intermediate prices | [1.7737880966597333863328, 1.7737880966597333863329] |
| beta, final prices | [1.7704844432082545699168, 1.7704844432082545699169] |

For each j=6,...,10 define its tangent gap from the j=11 vertex as

`T_j=(1-2p/S)*(b_j-p)+(p^2/S)*(1/(12-j)-1)`.

| j | Intermediate T_j | Final T_j |
|---|---|---|
| 6 | [-0.087741994056, -0.087741994055] | [-0.086258277080, -0.086258277079] |
| 7 | [-0.083996597278, -0.083996597277] | [-0.082836140963, -0.082836140962] |
| 8 | [-0.095845872900, -0.095845872899] | [-0.092210127987, -0.092210127986] |
| 9 | [-0.122109475202, -0.122109475201] | [-0.118520506673, -0.118520506672] |
| 10 | [-0.103393061582, -0.103393061581] | [-0.099878486987, -0.099878486986] |

The derivative squared margins `B^2-beta^2-(3r*beta/14)^2` lie in [0.072508969642, 0.072508969643] for intermediate prices and [0.076152538586, 0.076152538587] for final prices. The core-transfer margins C_7-v_F lie in [1.539160833516, 1.539160833517] and [1.531516961824, 1.531516961825], respectively. The script also proves B<S/12, beta>0, beta<B, p<S/2, and 9/5>k exactly.

For the table define

`Vgap=v_F-C_ell*a/n0`,

`Margin=36pi*Vgap^2-(2aH_ell)^3`.

Both quantities must be positive. The table records conservative strict rational lower bounds on them. The integers N are checked exactly against n0^3.

| a | n0 | N=n0^3 | ell | Intermediate Vgap > | Intermediate Margin > | Final Vgap > | Final Margin > |
|---|---:|---:|---:|---:|---:|---:|---:|
| 4.06 | 420 | 74,088,000 | 27 | 5.399090393213 | 4.649554743292 | 5.399411861116 | 22.000351808559 |
| 4.10 | 590 | 205,379,000 | 32 | 5.437729892862 | 4.030589867399 | 5.438005483447 | 21.791235723167 |
| 4.20 | 1950 | 7,414,875,000 | 58 | 5.534424240390 | 2.257322243386 | 5.534581369960 | 21.062924632000 |
| 4.25 | 5400 | 157,464,000,000 | 97 | 5.582237261960 | 2.020365593748 | 5.582333985113 | 21.358872611712 |
| 4.30 | 43000 | 79,507,000,000,000 | 274 | 5.630143250726 | 0.664199645045 | 5.630178206371 | 20.543975691750 |

The independent cube comparisons prove

`4.32781863017691916350 < (144pi)^(1/3)/beta_old < 4.32781863017691916351`,

`4.33589416736099626460 < (144pi)^(1/3)/beta_final < 4.33589416736099626461`.

Therefore both quoted versions of the final coefficient, including the 20-decimal expansion, have the correct digits. The intermediate beta expansion in the first subsection is also a correct truncation. It is not the beta used in the final theorem, and the text already distinguishes the two.
