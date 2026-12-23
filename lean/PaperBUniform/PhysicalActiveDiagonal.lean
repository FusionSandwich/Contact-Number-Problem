import PaperBUniform.PhysicalLensRegions

/-! An active physical lens forces its whole minor diagonal to be
covered by the two endpoint caps. Thus no nonincident original short
arc can cross it, even below the short-graph threshold. -/
namespace Erdos1084.PaperBUniform

open Set Chain3D Chain3D.PaperB PaperBCompletion
open scoped RealInnerProductSpace

noncomputable section

local notation "c₀" => (100000/158731:ℝ)

private theorem active_arc_norm_lower (u v : Pt) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hDot : 2*c₀^2-1 ≤ ⟪u,v⟫) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    c₀*(a+b) ≤ ‖a • u+b • v‖ := by
  have H := norm_add_sq_real (a • u) (b • v)
  simp only [norm_smul,Real.norm_eq_abs,abs_of_nonneg ha,abs_of_nonneg hb,
    hu,hv,mul_one,real_inner_smul_left,real_inner_smul_right] at H
  have hBound := mul_nonneg (mul_nonneg ha hb) (sub_nonneg.mpr hDot)
  have hSq : (c₀*(a+b))^2 ≤ ‖a • u+b • v‖^2 := by
    nlinarith only [H,hBound,sq_nonneg (a-b)]
  have h := Real.le_sqrt_of_sq_le hSq
  rwa [Real.sqrt_sq (norm_nonneg _)] at h

theorem physical_active_arc_subset_union_caps {u v : Pt} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hDot : 2*c₀^2-1 ≤ ⟪u,v⟫) :
    sphericalMinorArc u v ⊆ unitCap u c₀ ∪ unitCap v c₀ := by
  intro p hp
  obtain ⟨a,b,ha,hb,hab,he⟩ := hp
  let W := a • u+b • v
  have hL := active_arc_norm_lower u v hu hv hDot ha hb
  change c₀*(a+b) ≤ ‖W‖ at hL
  have hW : 0 < ‖W‖ := (mul_pos (by norm_num) hab).trans_le hL
  have H := rayPoint_self_inner W hW
  change (p:Pt) = rayPoint W at he
  rw [←he] at H
  simp only [W,inner_add_left,real_inner_smul_left] at H
  change c₀ ≤ ⟪(p:Pt),u⟫ ∨ c₀ ≤ ⟪(p:Pt),v⟫
  by_contra! h
  rw [real_inner_comm u (p:Pt),real_inner_comm v (p:Pt)] at h
  replace hL : c₀*(a+b) ≤ ‖a • u+b • v‖ := hL
  rcases ha.eq_or_lt with ha0 | ha0
  · have hb0 : 0 < b := by linarith only [ha0,hab]
    have hStrict := mul_lt_mul_of_pos_left h.2 hb0
    have ha1 : a * ⟪u,(p:Pt)⟫ = 0 := by rw [←ha0]; ring
    nlinarith only [ha0,hStrict,H,hL,ha1]
  · have hStrict := mul_lt_mul_of_pos_left h.1 ha0
    have hWeak := mul_le_mul_of_nonneg_left h.2.le hb
    nlinarith only [hStrict,hWeak,H,hL]

theorem physical_active_diagonal_disjoint_nonincident {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (a b : ContactStarVertex X o) (d : ActualStarDart X o)
    (ha : a ≠ d.fst ∧ a ≠ d.snd) (hb : b ≠ d.fst ∧ b ≠ d.snd)
    (hDot : 2*c₀^2-1 ≤ ⟪contactStarRay a,contactStarRay b⟫) :
    Disjoint (sphericalMinorArc (contactStarRay a) (contactStarRay b))
      (sphericalMinorArc (contactStarRay d.fst) (contactStarRay d.snd)) := by
  apply Set.disjoint_left.mpr
  intro p hp hTrace
  have H := physical_active_arc_subset_union_caps (contactStarRay_norm a) (contactStarRay_norm b) hDot hp
  rcases H with hA | hB
  · exact physical_cap_excludes_nonincident_arc hX a d ha.1 ha.2 p hTrace hA
  · exact physical_cap_excludes_nonincident_arc hX b d hb.1 hb.2 p hTrace hB

theorem physical_active_midpoint_mem_lens {u v : Pt} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hDot : 2*c₀^2-1 ≤ ⟪u,v⟫) :
    ∃ p ∈ unitLens u v c₀, (p:Pt) = rayPoint (u+v) := by
  have hL := active_arc_norm_lower u v hu hv hDot (a:=1) (b:=1) (by norm_num) (by norm_num)
  simp only [one_smul] at hL
  have hPos : 0 < ‖u+v‖ := (by norm_num : 0 < c₀*(1+1)).trans_le hL
  let p : UnitDirections := ⟨rayPoint (u+v),by
    simpa only [Metric.mem_sphere,dist_zero_right] using PaperBCompletion.rayPoint_norm_one _ hPos⟩
  have hEq : ⟪u,u+v⟫ = ⟪v,u+v⟫ := by
    rw [inner_add_right,inner_add_right,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,
      hu,hv,real_inner_comm v u,add_comm]
  have hSum := rayPoint_self_inner (u+v) hPos
  have hU : ⟪u,(p:Pt)⟫ = ⟪v,(p:Pt)⟫ := by
    change ⟪u,rayPoint (u+v)⟫ = ⟪v,rayPoint (u+v)⟫
    rw [rayPoint_inner,rayPoint_inner,hEq]
  change ⟪u+v,(p:Pt)⟫ = ‖u+v‖ at hSum
  rw [inner_add_left] at hSum
  refine ⟨p,?_,rfl⟩
  change c₀ ≤ ⟪(p:Pt),u⟫ ∧ c₀ ≤ ⟪(p:Pt),v⟫
  rw [real_inner_comm u (p:Pt),real_inner_comm v (p:Pt)]
  constructor <;> linarith only [hU,hSum,hL]

#print axioms physical_active_diagonal_disjoint_nonincident
#print axioms physical_active_midpoint_mem_lens

end
end Erdos1084.PaperBUniform
