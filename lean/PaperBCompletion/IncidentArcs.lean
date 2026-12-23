import PaperBCompletion.ActualShortGraph

/-!
# Actual short-edge tangent directions

The rotation system must order actual tangent directions at a packing ray.
This file derives their nonzero norm and injectivity from unit separation.
No cyclic order or favorable facial incidence is assumed.
-/
namespace Erdos1084.PaperBCompletion

open Erdos1084.Chain3D Erdos1084.Chain3D.PaperB
open scoped RealInnerProductSpace

noncomputable def shortTangent (u v : Pt) : Pt := v - ⟪u,v⟫ • u

theorem shortTangent_norm_sq (u v : Pt) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ‖shortTangent u v‖^2 = 1 - ⟪u,v⟫^2 := by
  have huu : ⟪u,u⟫ = 1 := by rw [real_inner_self_eq_norm_sq,hu]; norm_num
  have hvv : ⟪v,v⟫ = 1 := by rw [real_inner_self_eq_norm_sq,hv]; norm_num
  rw [← real_inner_self_eq_norm_sq]
  simp only [shortTangent, inner_sub_left, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right]
  rw [huu,hvv,real_inner_comm v u]
  ring

theorem shortTangent_inner (u v w : Pt) (hu : ‖u‖ = 1) :
    ⟪shortTangent u v, shortTangent u w⟫ = ⟪v,w⟫ - ⟪u,v⟫*⟪u,w⟫ := by
  have huu : ⟪u,u⟫ = 1 := by rw [real_inner_self_eq_norm_sq,hu]; norm_num
  simp only [shortTangent, inner_sub_left, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right]
  rw [huu,real_inner_comm v u]
  ring

theorem shortTangent_norm_lower (u v : Pt) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hlo : (1/3 : ℝ) ≤ ⟪u,v⟫) (hhi : ⟪u,v⟫ ≤ (1/2 : ℝ)) :
    (4/5 : ℝ) ≤ ‖shortTangent u v‖ := by
  have hi := shortTangent_norm_sq u v hu hv
  have hs : ⟪u,v⟫^2 ≤ (1/4 : ℝ) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hhi)
      (show 0 ≤ (1/2 : ℝ)+⟪u,v⟫ by linarith)]
  by_contra H
  have hn : ‖shortTangent u v‖ ≤ (4/5 : ℝ) := (lt_of_not_ge H).le
  have hm := mul_nonneg (sub_nonneg.mpr hn)
    (show 0 ≤ (4/5 : ℝ)+‖shortTangent u v‖ by positivity)
  nlinarith

theorem shortTangent_ray_distinct (u v w : Pt)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (huv0 : (1/3 : ℝ) ≤ ⟪u,v⟫) (huv1 : ⟪u,v⟫ ≤ (1/2 : ℝ))
    (huw0 : (1/3 : ℝ) ≤ ⟪u,w⟫) (huw1 : ⟪u,w⟫ ≤ (1/2 : ℝ))
    (hvw : ⟪v,w⟫ ≤ (1/2 : ℝ)) :
    rayPoint (shortTangent u v) ≠ rayPoint (shortTangent u w) := by
  have hn := shortTangent_norm_lower u v hu hv huv0 huv1
  have hm := shortTangent_norm_lower u w hu hw huw0 huw1
  have hn0 : 0 < ‖shortTangent u v‖ := by linarith
  have hm0 : 0 < ‖shortTangent u w‖ := by linarith
  intro he
  have hi := congrArg (fun p : Pt => ⟪shortTangent u v,p⟫) he
  change ⟪shortTangent u v,rayPoint (shortTangent u v)⟫ =
    ⟪shortTangent u v,rayPoint (shortTangent u w)⟫ at hi
  rw [rayPoint_self_inner _ hn0,rayPoint_inner] at hi
  have hip : ‖shortTangent u v‖ * ‖shortTangent u w‖ =
      ⟪shortTangent u v,shortTangent u w⟫ := (eq_div_iff hm0.ne').mp hi
  have hprod := mul_le_mul hn hm (by norm_num : (0 : ℝ) ≤ 4/5) (norm_nonneg _)
  have hab : 0 ≤ ⟪u,v⟫ * ⟪u,w⟫ := mul_nonneg (by linarith) (by linarith)
  rw [shortTangent_inner u v w hu] at hip
  nlinarith

/-- Distinct actual edges at one vertex have distinct oriented tangents. -/
theorem actual_incident_tangent_distinct {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (u v w : ContactStarVertex X o)
    (huv : (contactShortGraph X o).Adj u v)
    (huw : (contactShortGraph X o).Adj u w) (hvw : v ≠ w) :
    rayPoint (shortTangent (contactStarRay u) (contactStarRay v)) ≠
      rayPoint (shortTangent (contactStarRay u) (contactStarRay w)) := by
  exact shortTangent_ray_distinct _ _ _
    (contactStarRay_norm u) (contactStarRay_norm v) (contactStarRay_norm w)
    huv.2.le (contactStarRay_inner_le_half hX u v huv.1)
    huw.2.le (contactStarRay_inner_le_half hX u w huw.1)
    (contactStarRay_inner_le_half hX v w hvw)

theorem rayPoint_pos_smul (k : ℝ) (hk : 0 < k) (q : Pt) :
    rayPoint (k • q) = rayPoint q := by
  simp only [rayPoint, norm_smul, Real.norm_eq_abs, abs_of_pos hk, smul_smul,
    mul_inv_rev, mul_assoc, inv_mul_cancel₀ hk.ne', mul_one]

theorem shortTangent_self (u : Pt) (hu : ‖u‖ = 1) : shortTangent u u = 0 := by
  have huu : ⟪u,u⟫ = 1 := by rw [real_inner_self_eq_norm_sq,hu]; norm_num
  unfold shortTangent
  rw [huu,one_smul,sub_self]

theorem shortTangent_add (u v w : Pt) :
    shortTangent u (v+w) = shortTangent u v + shortTangent u w := by
  simp only [shortTangent,inner_add_right,add_smul]
  abel

theorem shortTangent_smul (u v : Pt) (k : ℝ) :
    shortTangent u (k • v) = k • shortTangent u v := by
  simp only [shortTangent,real_inner_smul_right,smul_sub,smul_smul]

/-- An interior arc point has the edge's actual oriented tangent direction. -/
theorem minorArc_tangent_ray (u v : Pt) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (huv : (1/3 : ℝ) ≤ ⟪u,v⟫) (p : Pt)
    (hp : p ∈ minorArc u v) (hpu : p ≠ u) :
    rayPoint (shortTangent u p) = rayPoint (shortTangent u v) := by
  obtain ⟨a,b,ha,hb,hs,rfl⟩ := hp
  have hbp : 0 < b := by
    by_contra H
    have hb0 : b = 0 := by linarith
    have ha0 : 0 < a := by linarith
    apply hpu
    simpa only [hb0,zero_smul,add_zero,rayPoint,hu,inv_one,one_smul] using
      rayPoint_pos_smul a ha0 u
  have hqn : 0 < ‖a • u + b • v‖ := by
    have H := short_arc_norm_lower u v hu hv huv a b ha hb hs
    exact lt_trans (mul_pos (by norm_num : (0 : ℝ) < 4/5) hs) H
  have he : shortTangent u (rayPoint (a • u+b • v)) =
      (‖a • u+b • v‖⁻¹*b) • shortTangent u v := by
    rw [rayPoint,shortTangent_smul,shortTangent_add,shortTangent_smul,
      shortTangent_smul,shortTangent_self u hu,smul_zero,zero_add,smul_smul]
  rw [he]
  exact rayPoint_pos_smul _ (mul_pos (inv_pos.mpr hqn) hbp) _

/-- Incident minor arcs have no shared point away from their common vertex. -/
theorem incident_short_arcs_meet_only_at_vertex (u v w : Pt)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (huv0 : (1/3 : ℝ) ≤ ⟪u,v⟫) (huv1 : ⟪u,v⟫ ≤ (1/2 : ℝ))
    (huw0 : (1/3 : ℝ) ≤ ⟪u,w⟫) (huw1 : ⟪u,w⟫ ≤ (1/2 : ℝ))
    (hvw : ⟪v,w⟫ ≤ (1/2 : ℝ)) (p : Pt)
    (hpv : p ∈ minorArc u v) (hpw : p ∈ minorArc u w) : p = u := by
  by_contra hpu
  have hvp := minorArc_tangent_ray u v hu hv huv0 p hpv hpu
  have hwp := minorArc_tangent_ray u w hu hw huw0 p hpw hpu
  exact shortTangent_ray_distinct u v w hu hv hw huv0 huv1 huw0 huw1 hvw
    (hvp.symm.trans hwp)

theorem actual_incident_arcs_meet_only_at_vertex {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (u v w : ContactStarVertex X o)
    (huv : (contactShortGraph X o).Adj u v)
    (huw : (contactShortGraph X o).Adj u w) (hvw : v ≠ w)
    (p : Pt) (hpv : p ∈ contactShortArc u v) (hpw : p ∈ contactShortArc u w) :
    p = contactStarRay u := by
  exact incident_short_arcs_meet_only_at_vertex _ _ _
    (contactStarRay_norm u) (contactStarRay_norm v) (contactStarRay_norm w)
    huv.2.le (contactStarRay_inner_le_half hX u v huv.1)
    huw.2.le (contactStarRay_inner_le_half hX u w huw.1)
    (contactStarRay_inner_le_half hX v w hvw) p hpv hpw

#print axioms shortTangent_ray_distinct
#print axioms actual_incident_tangent_distinct
#print axioms actual_incident_arcs_meet_only_at_vertex

end Erdos1084.PaperBCompletion
