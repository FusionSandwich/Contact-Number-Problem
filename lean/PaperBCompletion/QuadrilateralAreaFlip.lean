import PaperBCompletion.QuadrilateralPhaseGeometry
import PaperBCompletion.QuadrilateralAtanAddition

/-!
# Derived alternate-diagonal additivity of the canonical area formula

The input is an actual signed canonical unit quadrilateral with legal
side products and a long common diagonal. Determinant signs, Gram identities,
phase-product identities and arctan branches are all derived below.
-/

namespace Erdos1084.PaperBCompletion

open scoped RealInnerProductSpace

theorem quad_edge_numerator_pos (x y z : ℝ)
    (hx0 : (1/3 : ℝ) ≤ x) (hx1 : x ≤ 1/2)
    (hy0 : (1/3 : ℝ) ≤ y) (hz : z ≤ 1/3) : 0<y-x*z := by
  have hh := mul_le_mul_of_nonneg_left hz (show 0≤x by linarith)
  nlinarith

theorem actual_shared_cap_nonantipodal (a c d : QuadPt)
    (hc : ‖c‖=1) (hd : ‖d‖=1) (hcap : 0<⟪a,c⟫+⟪a,d⟫) : -1<⟪c,d⟫ := by
  have hne : c+d≠0 := by
    intro hh
    have hi := congrArg (fun v : QuadPt => ⟪a,v⟫) hh
    change ⟪a,c+d⟫=⟪a,0⟫ at hi
    rw [inner_add_right,inner_zero_right] at hi
    linarith
  have hp : 0<‖c+d‖^2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
  have hcc : ⟪c,c⟫=1 := by rw [real_inner_self_eq_norm_sq,hc]; norm_num
  have hdd : ⟪d,d⟫=1 := by rw [real_inner_self_eq_norm_sq,hd]; norm_num
  rw [← real_inner_self_eq_norm_sq,inner_add_left,inner_add_right,inner_add_right,
    hcc,hdd,real_inner_comm c d] at hp
  nlinarith

set_option maxHeartbeats 1200000 in
/-- Genuine alternate-diagonal formula invariance. No area-invariance,
retriangulation, branch or final-floor premise is supplied. -/
theorem canonical_quad_area_flip (x y u v z : ℝ)
    (hx0 : (1/3 : ℝ) ≤ x) (hx1 : x ≤ 1/2)
    (hy0 : (1/3 : ℝ) ≤ y) (hy1 : y ≤ 1/2)
    (hu0 : (1/3 : ℝ) ≤ u) (hu1 : u ≤ 1/2)
    (hv0 : (1/3 : ℝ) ≤ v) (hv1 : v ≤ 1/2)
    (hz0 : -1<z) (hz1 : z≤1/3)
    (hG : 0<quadGram x y z) (hH : 0<quadGram u v z) :
    quadFamilyArea x y u v z =
      quadTriangleArea x u ⟪quadTip x y 1 z,quadTip u v (-1) z⟫+
      quadTriangleArea y v ⟪quadTip x y 1 z,quadTip u v (-1) z⟫ := by
  have hzlt : z<1 := by linarith
  let w := quadDen z
  let C := (y-x*z)/w
  let S := Real.sqrt (quadGram x y z)/w
  let D := (v-u*z)/w
  let T := Real.sqrt (quadGram u v z)/w
  let a := quadCoord 1 0 0
  let b := quadCoord z w 0
  let c := quadCoord x C S
  let d := quadCoord u D (-T)
  let k := ⟪c,d⟫
  have hwpos : 0<w := quadDen_pos z hz0 hzlt
  have hwne : w≠0 := ne_of_gt hwpos
  have hw2 : w^2=1-z^2 := quadDen_sq z hz0 hzlt
  have hcTip : c=quadTip x y 1 z := by
    simp only [c,C,S,w,quadTip,one_mul]
  have hdTip : d=quadTip u v (-1) z := by
    simp only [d,D,T,w,quadTip,neg_mul,one_mul,neg_div]
  have hb : ‖b‖=1 := quadDiagonal_norm z hz0 hzlt
  have hc : ‖c‖=1 := by
    rw [hcTip]
    exact quadTip_norm x y 1 z hz0 hzlt (le_of_lt hG) (by norm_num)
  have hd : ‖d‖=1 := by
    rw [hdTip]
    exact quadTip_norm u v (-1) z hz0 hzlt (le_of_lt hH) (by norm_num)
  have hkEq : k=⟪quadTip x y 1 z,quadTip u v (-1) z⟫ := by
    change ⟪c,d⟫=⟪quadTip x y 1 z,quadTip u v (-1) z⟫
    rw [hcTip,hdTip]
  have hab : ⟪a,b⟫=z := by
    change ⟪quadCoord 1 0 0,quadCoord z w 0⟫=z
    rw [quadCoord_inner]
    ring
  have hax : ⟪a,c⟫=x := by rw [hcTip]; exact quadTip_base_inner x y 1 z
  have hau : ⟪a,d⟫=u := by rw [hdTip]; exact quadTip_base_inner u v (-1) z
  have hby : ⟪b,c⟫=y := by
    rw [hcTip]
    exact quadTip_diagonal_inner x y 1 z hz0 hzlt
  have hbv : ⟪b,d⟫=v := by
    rw [hdTip]
    exact quadTip_diagonal_inner u v (-1) z hz0 hzlt
  have hk0 : -1<k := actual_shared_cap_nonantipodal a c d hc hd
    (by rw [hax,hau]; linarith only [hx0,hu0])
  have hC : 0<C := div_pos (quad_edge_numerator_pos x y z hx0 hx1 hy0 hz1) hwpos
  have hD : 0<D := div_pos (quad_edge_numerator_pos u v z hu0 hu1 hv0 hz1) hwpos
  have hS : 0<S := div_pos (Real.sqrt_pos.2 hG) hwpos
  have hT : 0<T := div_pos (Real.sqrt_pos.2 hH) hwpos
  have hyrep : y=z*x+w*C := by
    have hh := hby
    change ⟪quadCoord z w 0,quadCoord x C S⟫=y at hh
    rw [quadCoord_inner] at hh
    nlinarith only [hh]
  have hvrep : v=z*u+w*D := by
    have hh := hbv
    change ⟪quadCoord z w 0,quadCoord u D (-T)⟫=v at hh
    rw [quadCoord_inner] at hh
    nlinarith only [hh]
  have hcoefX : w*(w*x-z*C)=x-y*z := by
    calc
      _ = x*w^2-z*(w*C) := by ring
      _ = x*(1-z^2)-z*(y-z*x) := by rw [hw2,show w*C=y-z*x by linarith only [hyrep]]
      _ = _ := by ring
  have hcoefU : w*(w*u-z*D)=u-v*z := by
    calc
      _ = u*w^2-z*(w*D) := by ring
      _ = u*(1-z^2)-z*(v-z*u) := by rw [hw2,show w*D=v-z*u by linarith only [hvrep]]
      _ = _ := by ring
  have hX : 0<w*x-z*C := by
    have hp : 0<w*(w*x-z*C) := by rw [hcoefX]; exact quad_edge_numerator_pos y x z hy0 hy1 hx0 hz1
    by_contra hn
    have hh := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hwpos) (le_of_not_gt hn)
    linarith only [hp,hh]
  have hU : 0<w*u-z*D := by
    have hp : 0<w*(w*u-z*D) := by rw [hcoefU]; exact quad_edge_numerator_pos v u z hv0 hv1 hu0 hz1
    by_contra hn
    have hh := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hwpos) (le_of_not_gt hn)
    linarith only [hp,hh]
  let Q1 := actualTrianglePhaseReal a b c
  let Q2 := actualTrianglePhaseReal a d b
  let R1 := actualTrianglePhaseReal a d c
  let R2 := actualTrianglePhaseReal d b c
  let s := actualTrianglePhaseImag a b c
  let t := actualTrianglePhaseImag a d b
  let A := actualTrianglePhaseImag a d c
  let B := actualTrianglePhaseImag d b c
  have hQ1 : Q1=1+x+y+z := by
    dsimp only [Q1,actualTrianglePhaseReal]
    rw [hab,hby,real_inner_comm a c,hax]
    ring
  have hQ2 : Q2=1+u+v+z := by
    dsimp only [Q2,actualTrianglePhaseReal]
    rw [hau,real_inner_comm b d,hbv,real_inner_comm a b,hab]
  have hR1 : R1=1+x+u+k := by
    dsimp only [R1,actualTrianglePhaseReal]
    rw [hau,real_inner_comm c d,real_inner_comm a c,hax]
    change 1+u+k+x=1+x+u+k
    ring
  have hR2 : R2=1+y+v+k := by
    dsimp only [R2,actualTrianglePhaseReal]
    rw [real_inner_comm b d,hbv,hby]
    change 1+v+y+k=1+y+v+k
    ring
  have hsVal : s=Real.sqrt (quadGram x y z) := by
    dsimp only [s,a,b,c]
    rw [actualTrianglePhaseImag_coord]
    dsimp only [S]
    field_simp [hwne] <;> ring
  have htVal : t=Real.sqrt (quadGram u v z) := by
    dsimp only [t,a,d,b]
    rw [actualTrianglePhaseImag_coord]
    dsimp only [T]
    field_simp [hwne] <;> ring
  have hAVal : A=C*T+D*S := by
    dsimp only [A,a,d,c]
    rw [actualTrianglePhaseImag_coord]
    ring
  have hBVal : B=(w*x-z*C)*T+(w*u-z*D)*S := by
    dsimp only [B,d,b,c]
    rw [actualTrianglePhaseImag_coord]
    ring
  have hApos : 0<A := by rw [hAVal]; exact add_pos (mul_pos hC hT) (mul_pos hD hS)
  have hBpos : 0<B := by rw [hBVal]; exact add_pos (mul_pos hX hT) (mul_pos hU hS)
  have hAgram : A^2=quadGram x u k := canonical_base_triangle_phase_gram x C S u D T hc hd
  have hBgram : B^2=quadGram y v k := by
    have hh := canonical_alternate_triangle_phase_gram z w x C S u D T hb hc hd
    change B^2=quadGram ⟪b,c⟫ ⟪b,d⟫ k at hh
    rw [hby,hbv] at hh
    exact hh
  have hq1 : 0<Q1 := by rw [hQ1]; linarith only [hx0,hy0,hz0]
  have hq2 : 0<Q2 := by rw [hQ2]; linarith only [hu0,hv0,hz0]
  have hr1 : 0<R1 := by rw [hR1]; linarith only [hx0,hu0,hk0]
  have hr2 : 0<R2 := by rw [hR2]; linarith only [hy0,hv0,hk0]
  have hsbound : 3*s^2≤Q1^2 := by
    rw [hsVal,hQ1,Real.sq_sqrt (le_of_lt hG)]
    exact canonical_triangle_phase_branch_bound x y z hx0 hx1 hy0 hy1 hz0
  have htbound : 3*t^2≤Q2^2 := by
    rw [htVal,hQ2,Real.sq_sqrt (le_of_lt hH)]
    exact canonical_triangle_phase_branch_bound u v z hu0 hu1 hv0 hv1 hz0
  have hAbound : 3*A^2≤R1^2 := by
    rw [hAgram,hR1]
    exact canonical_triangle_phase_branch_bound x u k hx0 hx1 hu0 hu1 hk0
  have hBbound : 3*B^2≤R2^2 := by
    rw [hBgram,hR2]
    exact canonical_triangle_phase_branch_bound y v k hy0 hy1 hv0 hv1 hk0
  have hM := phase_real_product_pos Q1 Q2 s t hq1 hq2
    (by rw [htVal]; exact Real.sqrt_pos.2 hH) hsbound htbound
  have hN := phase_real_product_pos R1 R2 A B hr1 hr2 hBpos hAbound hBbound
  have hphase := canonical_quad_phase_identities z w x C S u D T hb hc hd
  change (1+z)*(R1*R2-A*B)=(1+k)*(Q1*Q2-s*t) ∧
    (1+z)*(A*R2+B*R1)=(1+k)*(s*Q2+t*Q1) at hphase
  have hAtan := product_phases_arctan_sums Q1 Q2 R1 R2 s t A B (1+z) (1+k)
    hq1 hq2 hr1 hr2 hM hN (by linarith only [hz0]) hphase.1 hphase.2
  have hRootA : Real.sqrt (quadGram x u k)=A := by
    rw [← hAgram,Real.sqrt_sq_eq_abs,abs_of_pos hApos]
  have hRootB : Real.sqrt (quadGram y v k)=B := by
    rw [← hBgram,Real.sqrt_sq_eq_abs,abs_of_pos hBpos]
  have hE1 : quadTriangleArea x y z=2*Real.arctan (s/Q1) := by
    unfold quadTriangleArea
    rw [← hQ1,← hsVal]
  have hE2 : quadTriangleArea u v z=2*Real.arctan (t/Q2) := by
    unfold quadTriangleArea
    rw [← hQ2,← htVal]
  have hE3 : quadTriangleArea x u k=2*Real.arctan (A/R1) := by
    unfold quadTriangleArea
    rw [hRootA,← hR1]
  have hE4 : quadTriangleArea y v k=2*Real.arctan (B/R2) := by
    unfold quadTriangleArea
    rw [hRootB,← hR2]
  rw [← hkEq]
  change quadTriangleArea x y z+quadTriangleArea u v z=
    quadTriangleArea x u k+quadTriangleArea y v k
  rw [hE1,hE2,hE3,hE4]
  linarith only [hAtan]

#print axioms canonical_quad_area_flip

end Erdos1084.PaperBCompletion
