import Chain3D.PaperBGeometry

/-! Planarity of the longer arcs used by the two intermediate caps in the
current arbitrary degree-six price proof. Both cutoffs exceed 6/25. -/

namespace Erdos1084.PaperBUniform

open Chain3D Chain3D.PaperB
open scoped RealInnerProductSpace

noncomputable section

private theorem intermediate_arc_norm_lower (v w : Pt)
    (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (hvw : (6 / 25 : ℝ) ≤ ⟪v, w⟫)
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 0 < a + b) :
    (3 / 4 : ℝ) * (a + b) < ‖a • v + b • w‖ := by
  have hn := norm_add_sq_real (a • v) (b • w)
  simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha, abs_of_nonneg hb,
    hv, hw, mul_one, real_inner_smul_left, real_inner_smul_right] at hn
  have hp := mul_nonneg (mul_nonneg ha hb) (sub_nonneg.mpr hvw)
  by_contra h
  have hle : ‖a • v + b • w‖ ≤ (3 / 4 : ℝ) * (a + b) := le_of_not_gt h
  have hs := pow_le_pow_left₀ (norm_nonneg (a • v + b • w)) hle 2
  nlinarith [sq_nonneg (a - b), sq_pos_of_pos hab]

private theorem intermediate_arc_endpoint (v w : Pt) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (hvw : (6 / 25 : ℝ) ≤ ⟪v, w⟫) (p : Pt) (hp : p ∈ minorArc v w) :
    (3 / 4 : ℝ) < ⟪v, p⟫ ∨ (3 / 4 : ℝ) < ⟪w, p⟫ := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hp
  have hn := intermediate_arc_norm_lower v w hv hw hvw a b ha hb hab
  have hi := rayPoint_self_inner (a • v + b • w) (by linarith)
  simp only [inner_add_left, real_inner_smul_left] at hi
  by_contra h
  push_neg at h
  nlinarith [mul_le_mul_of_nonneg_left h.1 ha, mul_le_mul_of_nonneg_left h.2 hb]

theorem intermediate_arc_clearance (u v w : Pt) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (hvw : (6 / 25 : ℝ) ≤ ⟪v, w⟫) (huv : ⟪u, v⟫ ≤ 1 / 2)
    (huw : ⟪u, w⟫ ≤ 1 / 2) (p : Pt) (hp : p ∈ minorArc v w) :
    ⟪u, p⟫ < (2 / 3 : ℝ) := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hp
  have hn := intermediate_arc_norm_lower v w hv hw hvw a b ha hb hab
  rw [rayPoint_inner, div_lt_iff₀ (by linarith : 0 < ‖a • v + b • w‖)]
  simp only [inner_add_right, real_inner_smul_right]
  nlinarith [mul_le_mul_of_nonneg_left huv ha, mul_le_mul_of_nonneg_left huw hb]

theorem intermediate_arc_excludes_vertex (u v w : Pt) (hu : ‖u‖ = 1)
    (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (hvw : (6 / 25 : ℝ) ≤ ⟪v, w⟫)
    (huv : ⟪u, v⟫ ≤ 1 / 2) (huw : ⟪u, w⟫ ≤ 1 / 2) :
    u ∉ minorArc v w := by
  intro hp
  have h := intermediate_arc_clearance u v w hv hw hvw huv huw u hp
  rw [real_inner_self_eq_norm_sq, hu] at h
  norm_num at h

theorem intermediate_arcs_disjoint (v w u z : Pt)
    (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (hu : ‖u‖ = 1) (hz : ‖z‖ = 1)
    (hvw : (6 / 25 : ℝ) ≤ ⟪v, w⟫) (huz : (6 / 25 : ℝ) ≤ ⟪u, z⟫)
    (hvu : ⟪v, u⟫ ≤ 1 / 2) (hvz : ⟪v, z⟫ ≤ 1 / 2)
    (hwu : ⟪w, u⟫ ≤ 1 / 2) (hwz : ⟪w, z⟫ ≤ 1 / 2) :
    Disjoint (minorArc v w) (minorArc u z) := by
  apply Set.disjoint_left.mpr
  intro p hp hq
  have h1 := intermediate_arc_clearance v u z hu hz huz hvu hvz p hq
  have h2 := intermediate_arc_clearance w u z hu hz huz hwu hwz p hq
  rcases intermediate_arc_endpoint v w hv hw hvw p hp with h | h <;> linarith

#print axioms intermediate_arc_excludes_vertex
#print axioms intermediate_arcs_disjoint

end
end Erdos1084.PaperBUniform
