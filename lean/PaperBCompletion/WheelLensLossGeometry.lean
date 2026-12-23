import PaperBCompletion.TriangleArea

/-!
# Actual variable-spoke wheel turn inequality

The normalized tangent-angle formula is reused from actual Euclidean
TriangleArea. Spoke monotonicity is derived by an exact squared-ratio
factorization, not supplied as a hypothesis or a unit-spoke substitution.
-/

namespace Erdos1084.PaperBCompletion

open scoped RealInnerProductSpace

noncomputable def wheelTurnCos (p r q : ℝ) : ℝ := triangleAngleCos q p r

theorem wheel_box_rad_pos (p : ℝ) (hp0 : (1/3 : ℝ)≤p) (hp1 : p≤1/2) :
    0<1-p^2 := by
  have hh := mul_pos (show 0<1-p by linarith) (show 0<1+p by linarith)
  nlinarith only [hh]

theorem wheel_box_difference_pos (q p r : ℝ)
    (hq0 : (1/3 : ℝ)≤q)
    (hp0 : (1/3 : ℝ)≤p) (hp1 : p≤1/2)
    (hr0 : (1/3 : ℝ)≤r) (hr1 : r≤1/2) : 0<q-p*r := by
  have hh := (triangle_cube_product_bounds p r hp0 hp1 hr0 hr1).2
  linarith only [hq0,hh]

set_option maxHeartbeats 800000 in
/-- Increasing a genuine spoke product decreases the actual normalized
turn cosine. The proof retains every variable spoke. -/
theorem wheelTurnCos_spoke_antitone (p P r q : ℝ)
    (hp0 : (1/3 : ℝ)≤p) (hp1 : p≤1/2)
    (hP0 : (1/3 : ℝ)≤P) (hP1 : P≤1/2)
    (hr0 : (1/3 : ℝ)≤r) (hr1 : r≤1/2)
    (hq0 : (1/3 : ℝ)≤q) (hq1 : q≤1/2) (hpP : p≤P) :
    wheelTurnCos P r q≤wheelTurnCos p r q := by
  have hpr := wheel_box_rad_pos p hp0 hp1
  have hPr := wheel_box_rad_pos P hP0 hP1
  have hrr := wheel_box_rad_pos r hr0 hr1
  have hsp : 0<Real.sqrt (1-p^2) := Real.sqrt_pos.2 hpr
  have hsP : 0<Real.sqrt (1-P^2) := Real.sqrt_pos.2 hPr
  have hnP := wheel_box_difference_pos q P r hq0 hP0 hP1 hr0 hr1
  have hnp := wheel_box_difference_pos q p r hq0 hp0 hp1 hr0 hr1
  have h1 := wheel_box_difference_pos r p q hr0 hp0 hp1 hq0 hq1
  have h2 := wheel_box_difference_pos q P r hq0 hP0 hP1 hr0 hr1
  have h3 := wheel_box_difference_pos q p r hq0 hp0 hp1 hr0 hr1
  have h4 := wheel_box_difference_pos r P q hr0 hP0 hP1 hq0 hq1
  have hprod := mul_nonneg (sub_nonneg.mpr hpP)
    (add_nonneg (mul_nonneg h1.le h2.le) (mul_nonneg h3.le h4.le))
  have hid : (q-p*r)^2*(1-P^2)-(q-P*r)^2*(1-p^2) =
      (P-p)*((r-p*q)*(q-P*r)+(q-p*r)*(r-P*q)) := by ring
  have hsq : ((q-P*r)*Real.sqrt (1-p^2))^2≤
      ((q-p*r)*Real.sqrt (1-P^2))^2 := by
    rw [mul_pow,mul_pow,Real.sq_sqrt hpr.le,Real.sq_sqrt hPr.le]
    linarith only [hprod,hid]
  have hcross := triangle_nonneg_le_of_sq_le
    (mul_nonneg hnP.le hsp.le) (mul_nonneg hnp.le hsP.le) hsq
  have hratio : (q-P*r)/Real.sqrt (1-P^2)≤(q-p*r)/Real.sqrt (1-p^2) :=
    (div_le_div_iff₀ hsP hsp).2 hcross
  have hh := div_le_div_of_nonneg_right hratio (Real.sqrt_nonneg (1-r^2))
  have hdiv (a b c : ℝ) : a/(b*c)=a/b/c := by
    simp [div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc]
  simpa only [wheelTurnCos,triangleAngleCos,triangleAngleDen,hdiv] using hh

theorem wheelTurnCos_spoke_swap (p r q : ℝ) :
    wheelTurnCos p r q=wheelTurnCos r p q := by
  simp [wheelTurnCos,triangleAngleCos,triangleAngleDen,mul_comm]

theorem wheelTurnCos_unit_spokes (q : ℝ) :
    wheelTurnCos (1/2) (1/2) q=(4*q-1)/3 := by
  have hs : (Real.sqrt (1-(1/2 : ℝ)^2))^2=1-(1/2 : ℝ)^2 :=
    Real.sq_sqrt (by norm_num)
  have hd : Real.sqrt (1-(1/2 : ℝ)^2)*Real.sqrt (1-(1/2 : ℝ)^2)=(3/4 : ℝ) := by
    nlinarith only [hs]
  change (q-(1/2 : ℝ)*(1/2))/(Real.sqrt (1-(1/2 : ℝ)^2)*Real.sqrt (1-(1/2 : ℝ)^2))=(4*q-1)/3
  rw [hd]
  ring

theorem wheelTurnCos_ge_unit_spokes (p r q : ℝ)
    (hp0 : (1/3 : ℝ)≤p) (hp1 : p≤1/2)
    (hr0 : (1/3 : ℝ)≤r) (hr1 : r≤1/2)
    (hq0 : (1/3 : ℝ)≤q) (hq1 : q≤1/2) :
    (4*q-1)/3≤wheelTurnCos p r q := by
  have h1 := wheelTurnCos_spoke_antitone p (1/2) r q hp0 hp1
    (by norm_num) (by norm_num) hr0 hr1 hq0 hq1 hp1
  have h2 := wheelTurnCos_spoke_antitone r (1/2) (1/2) q hr0 hr1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hq0 hq1 hr1
  rw [wheelTurnCos_spoke_swap r (1/2) q] at h2
  rw [wheelTurnCos_unit_spokes] at h2
  exact h2.trans h1

/-- The inequality is instantiated on ACTUAL unit tangent angles, not an
asserted spherical Gram fixture. Actual fan closure is a later local input. -/
theorem actual_wheel_turn_cos_ge (h a b : QuadPt)
    (hh : ‖h‖=1) (ha : ‖a‖=1) (hb : ‖b‖=1)
    (hp0 : (1/3 : ℝ)≤⟪h,a⟫) (hp1 : ⟪h,a⟫≤1/2)
    (hr0 : (1/3 : ℝ)≤⟪h,b⟫) (hr1 : ⟪h,b⟫≤1/2)
    (hq0 : (1/3 : ℝ)≤⟪a,b⟫) (hq1 : ⟪a,b⟫≤1/2) :
    (4*⟪a,b⟫-1)/3≤Real.cos (actualTriangleAngle h a b) := by
  rw [actualTriangleAngle_cos h a b hh ha hb]
  exact wheelTurnCos_ge_unit_spokes _ _ _ hp0 hp1 hr0 hr1 hq0 hq1

#print axioms wheelTurnCos_spoke_antitone
#print axioms actual_wheel_turn_cos_ge

end Erdos1084.PaperBCompletion
