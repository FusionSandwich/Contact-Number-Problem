import PaperBCompletion.ActualShortTriangleRegionsCone

/-! A physical cap overlap occupies a narrower bearing at either
endpoint than any legal short triangular corner. This gives the
half-lens containment required for the triangle overlap calculation. -/
namespace Erdos1084.PaperBUniform

open Set Chain3D Chain3D.PaperB PaperBCompletion
open scoped RealInnerProductSpace

noncomputable section

theorem physical_lens_bearing_cos_gt {p z y : ℝ}
    (hp : p ∈ Icc (1/3:ℝ) (1/2))
    (hz₀ : (100000/158731:ℝ) ≤ z) (hz₁ : z < 1)
    (hy : (100000/158731:ℝ) ≤ y) :
    (7/16:ℝ) < triangleAngleCos y p z := by
  let c : ℝ := 100000/158731
  have hp₀ : 0 ≤ p := by linarith only [hp.1]
  have hz : 0 ≤ z := by linarith only [hz₀]
  have hp₂ := pow_le_pow_left₀ hp₀ hp.2 2
  have hP : 0 < 1-p^2 := by nlinarith only [hp₂]
  have hZ : 0 < 1-z^2 := by
    nlinarith only [mul_pos (sub_pos.mpr hz₁) (show 0 < 1+z by linarith only [hz])]
  let D := triangleAngleDen p z
  have hD : 0 < D := mul_pos (Real.sqrt_pos.mpr hP) (Real.sqrt_pos.mpr hZ)
  have hD₂ : D^2 = (1-p^2)*(1-z^2) := by
    unfold D triangleAngleDen
    rw [mul_pow,Real.sq_sqrt hP.le,Real.sq_sqrt hZ.le]
  have hSep : (7/16:ℝ)^2*(1-p^2) < c^2-p^2 := by
    unfold c
    nlinarith only [hp₂]
  have hSq : ((7/16:ℝ)*D)^2 < (c-p*z)^2 := by
    calc
      _ = ((7/16:ℝ)^2*(1-p^2))*(1-z^2) := by rw [mul_pow,hD₂]; ring
      _ < (c^2-p^2)*(1-z^2) := mul_lt_mul_of_pos_right hSep hZ
      _ ≤ _ := by nlinarith only [sq_nonneg (c*z-p)]
  have hCmp : (7/16:ℝ)*D < c-p*z := by
    by_contra! H
    have h₀ : (0:ℝ) ≤ (7/16)*D := by positivity
    have h₁ : 0 < c-p*z := by
      have hz' : p*z ≤ (1/2:ℝ)*1 := mul_le_mul hp.2 hz₁.le hz (by norm_num)
      unfold c
      linarith only [hz']
    nlinarith only [hSq,mul_nonneg (sub_nonneg.mpr H) (add_nonneg h₀ h₁.le)]
  unfold triangleAngleCos
  exact (lt_div_iff₀ hD).mpr (hCmp.trans_le (sub_le_sub_right hy _))

/-- If a positive bearing points into a two-ray plane with a
nonpositive coefficient at the base ray, it is at least as far from
the base as the other ray is. -/
theorem bearing_bound_of_nonpositive_coefficient (b c q : Pt) {B C : ℝ}
    (hq : q = B • b+C • c) (hB : B ≤ 0) (hC : 0 ≤ C) (hPos : 0 < ⟪b,q⟫) :
    ⟪b,q⟫*‖c‖ ≤ ⟪b,c⟫*‖q‖ := by
  let U := ‖b‖^2
  let V := ‖c‖^2
  let S := ⟪b,c⟫
  let P := ⟪b,q⟫
  let Q := ‖q‖^2
  have hP : P = B*U+C*S := by
    unfold P S U
    rw [hq,inner_add_right,real_inner_smul_right,real_inner_smul_right,real_inner_self_eq_norm_sq]
  have hQ : Q = B^2*U+2*B*C*S+C^2*V := by
    unfold Q U V S
    rw [←real_inner_self_eq_norm_sq q,hq]
    simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
      real_inner_self_eq_norm_sq,real_inner_comm c b]
    simp only [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
    ring
  have hGram : S^2 ≤ U*V := by
    have H := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm b c) 2
    simpa only [sq_abs,mul_pow] using H
  have hCS : 0 < C*S := by
    have hbU := mul_nonpos_of_nonpos_of_nonneg hB (show 0 ≤ U from sq_nonneg _)
    linarith only [hP,hPos,hbU]
  have hS : 0 ≤ S := by
    by_contra! H
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hC H.le)) hCS
  have hDelta : S^2*Q-V*P^2 = (-B)*(U*V-S^2)*(P+C*S) := by
    rw [hP,hQ]
    ring
  have hnon : 0 ≤ S^2*Q-V*P^2 := by
    rw [hDelta]
    exact mul_nonneg (mul_nonneg (neg_nonneg.mpr hB) (sub_nonneg.mpr hGram))
      (add_nonneg hPos.le hCS.le)
  have hSq : (P*‖c‖)^2 ≤ (S*‖q‖)^2 := by
    rw [mul_pow,mul_pow]
    change P^2*V ≤ S^2*Q
    linarith only [hnon]
  have hR : 0 ≤ S*‖q‖ := mul_nonneg hS (norm_nonneg _)
  change P*‖c‖ ≤ S*‖q‖
  by_contra! H
  nlinarith only [hSq,mul_pos (sub_pos.mpr H) (add_pos_of_pos_of_nonneg (hR.trans_lt H) hR)]

private theorem short_tangent_inner (a b q : Pt) (ha : ‖a‖ = 1) :
    ⟪shortTangent a b,shortTangent a q⟫ = ⟪b,q⟫-⟪a,b⟫*⟪a,q⟫ := by
  unfold shortTangent
  simp only [inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,
    real_inner_comm b a,real_inner_self_eq_norm_sq,ha,one_pow,mul_one]
  ring

/-- Once the point lies on the third ray's side of the base plane,
membership in the two physical caps forces it to stay on the
interior side of the other edge at the first endpoint. -/
theorem physical_half_lens_positive_side_coeff {a b c : Pt} (q : UnitDirections)
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1)
    (hab : ⟪a,b⟫ ∈ Set.Icc (1/3:ℝ) (1/2))
    (hac : ⟪a,c⟫ ∈ Set.Icc (1/3:ℝ) (1/2))
    (hbc : ⟪b,c⟫ ∈ Set.Icc (1/3:ℝ) (1/2))
    (hqa : (100000/158731:ℝ) ≤ ⟪a,(q:Pt)⟫)
    (hqb : (100000/158731:ℝ) ≤ ⟪b,(q:Pt)⟫)
    {A B C : ℝ} (hRep : (q:Pt) = A • a+B • b+C • c) (hC : 0 ≤ C) :
    0 < B := by
  let bt := shortTangent a b
  let ct := shortTangent a c
  let qt := shortTangent a (q:Pt)
  have hqNorm : ‖(q:Pt)‖ = 1 := by
    simpa only [Metric.mem_sphere,dist_zero_right] using q.property
  have hneq : a ≠ (q:Pt) := by
    intro H
    rw [←H,real_inner_comm a b] at hqb
    linarith only [hqb,hab.2]
  have hz : ⟪a,(q:Pt)⟫ < 1 := by
    have H := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hneq))
    rw [norm_sub_sq_real,ha,hqNorm] at H
    linarith only [H]
  have hQT : qt = B • bt+C • ct := by
    unfold qt bt ct shortTangent
    rw [hRep]
    simp only [inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,ha,one_pow,mul_one]
    module
  have hDq : 0 < ‖bt‖*‖qt‖ := by
    unfold bt qt
    rw [shortTangent_norm_root _ _ ha hb,shortTangent_norm_root _ _ ha hqNorm]
    have hp := pow_le_pow_left₀ (show 0 ≤ ⟪a,b⟫ by linarith only [hab.1]) hab.2 2
    have hzz := mul_pos (sub_pos.mpr hz) (show 0 < 1+⟪a,(q:Pt)⟫ by linarith only [hqa])
    exact mul_pos (Real.sqrt_pos.mpr (by nlinarith only [hp]))
      (Real.sqrt_pos.mpr (by nlinarith only [hzz]))
  have hDc : 0 < ‖bt‖*‖ct‖ := by
    unfold bt ct
    rw [shortTangent_norm_root _ _ ha hb,shortTangent_norm_root _ _ ha hc]
    exact triangle_angle_den_pos _ _ hab.1 hab.2 hac.1 hac.2
  have hLower : (7/16:ℝ)*(‖bt‖*‖qt‖) < ⟪bt,qt⟫ := by
    apply (lt_div_iff₀ hDq).mp
    unfold bt qt
    rw [shortTangent_norm_root _ _ ha hb,shortTangent_norm_root _ _ ha hqNorm,short_tangent_inner _ _ _ ha]
    exact physical_lens_bearing_cos_gt hab hqa hz hqb
  have hUpper : ⟪bt,ct⟫ ≤ (7/16:ℝ)*(‖bt‖*‖ct‖) := by
    apply (div_le_iff₀ hDc).mp
    unfold bt ct
    rw [shortTangent_norm_root _ _ ha hb,shortTangent_norm_root _ _ ha hc,short_tangent_inner _ _ _ ha]
    have H := (actualTriangleAngle_cos_bounds a b c ha hb hc hab.1 hab.2 hac.1 hac.2 hbc.1 hbc.2).2
    rwa [actualTriangleAngle_cos a b c ha hb hc] at H
  have hp : 0 < ⟪bt,qt⟫ := (mul_nonneg (by norm_num) hDq.le).trans_lt hLower
  by_contra! hB
  have hW := bearing_bound_of_nonpositive_coefficient bt ct qt hQT hB hC hp
  have hcPos : 0 < ‖ct‖ := by
    by_contra! h
    have hct : ‖ct‖ = 0 := le_antisymm h (norm_nonneg _)
    rw [hct,mul_zero] at hDc
    exact (lt_irrefl _) hDc
  have hL := mul_lt_mul_of_pos_right hLower hcPos
  have hU := mul_le_mul_of_nonneg_right hUpper (norm_nonneg qt)
  nlinarith only [hL,hW,hU]

/-- The half of the physical lens on the third ray's side is contained
in the closed short triangle. The side is written in the existing
triangle coordinates, so it also includes points on the base plane. -/
theorem physical_half_lens_subset_short_triangle_closed {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (t : ActualShortTriangle X o) (q : UnitDirections)
    (hqa : (100000/158731:ℝ) ≤ ⟪contactStarRay t.a,(q:Pt)⟫)
    (hqb : (100000/158731:ℝ) ≤ ⟪contactStarRay t.b,(q:Pt)⟫)
    (hC : 0 ≤ shortTriangleCoord hX t (q:Pt) 2) :
    q ∈ actualShortTriangleClosed hX t := by
  have hRep := shortTriangleCoord_reconstruct_three hX t (q:Pt)
  have hab : ⟪contactStarRay t.a,contactStarRay t.b⟫ ∈ Icc (1/3:ℝ) (1/2) :=
    ⟨t.ab.2.le,contactStarRay_inner_le_half hX _ _ t.ab.1⟩
  have hac : ⟪contactStarRay t.a,contactStarRay t.c⟫ ∈ Icc (1/3:ℝ) (1/2) :=
    ⟨t.ac.2.le,contactStarRay_inner_le_half hX _ _ t.ac.1⟩
  have hbc : ⟪contactStarRay t.b,contactStarRay t.c⟫ ∈ Icc (1/3:ℝ) (1/2) :=
    ⟨t.bc.2.le,contactStarRay_inner_le_half hX _ _ t.bc.1⟩
  have hB := physical_half_lens_positive_side_coeff q (contactStarRay_norm t.a)
    (contactStarRay_norm t.b) (contactStarRay_norm t.c) hab hac hbc hqa hqb hRep hC
  have hRep' : (q:Pt) = shortTriangleCoord hX t (q:Pt) 1 • contactStarRay t.b +
      shortTriangleCoord hX t (q:Pt) 0 • contactStarRay t.a +
      shortTriangleCoord hX t (q:Pt) 2 • contactStarRay t.c := by
    rw [add_comm (_ • contactStarRay t.b) (_ • contactStarRay t.a)]
    exact hRep
  have hab' : ⟪contactStarRay t.b,contactStarRay t.a⟫ ∈ Set.Icc (1/3:ℝ) (1/2) := by
    rwa [real_inner_comm]
  have hA := physical_half_lens_positive_side_coeff q (contactStarRay_norm t.b)
    (contactStarRay_norm t.a) (contactStarRay_norm t.c) hab' hbc hac hqb hqa hRep' hC
  change ∀ i, 0 ≤ shortTriangleCoord hX t (q:Pt) i
  intro i
  fin_cases i
  · exact hA.le
  · exact hB.le
  · exact hC

#print axioms physical_lens_bearing_cos_gt
#print axioms physical_half_lens_subset_short_triangle_closed

end
end Erdos1084.PaperBUniform
