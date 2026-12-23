import PaperBCompletion.ActualRegionHoleAdmissionPath

/-! UNQUALIFIED OFFLINE candidate. Generic positive gamma-cap paths.
This file proves no isolated-contact placement by assumption: the generic
component lemma takes trace avoidance, which the actual restriction
consumer must DERIVE from original contact geometry. -/
namespace Erdos1084.PaperBCompletion
open Set MeasureTheory Erdos1084.Chain3D Erdos1084.Chain3D.PaperB
open scoped RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 600000

private theorem isolatedCap_gamma_lower : (1/3:ℝ)≤Real.sqrt (2/3) := by
  have HS := Real.sq_sqrt (by norm_num : (0:ℝ)≤2/3)
  have HN := Real.sqrt_nonneg (2/3:ℝ)
  nlinarith only [HS,HN]

private theorem isolatedCap_gamma_le_one : Real.sqrt (2/3:ℝ)≤1 := by
  have HS := Real.sq_sqrt (by norm_num : (0:ℝ)≤2/3)
  have HN := Real.sqrt_nonneg (2/3:ℝ)
  nlinarith only [HS,HN]

theorem isolatedCap_inner_lower (u p : UnitDirections)
    (hp : p∈unitCap (u:Pt) (Real.sqrt (2/3))) :
    (1/3:ℝ)≤⟪(u:Pt),(p:Pt)⟫ := by
  change Real.sqrt (2/3)≤⟪(p:Pt),(u:Pt)⟫ at hp
  rw [real_inner_comm (u:Pt) (p:Pt)] at hp
  exact isolatedCap_gamma_lower.trans hp

def isolatedCapArc (u p : UnitDirections)
    (hp : p∈unitCap (u:Pt) (Real.sqrt (2/3))) :
    ComplementaryArcInterval→UnitDirections :=
  complementarySphereArcPoint (u:Pt) (p:Pt) (direction_norm u) (direction_norm p)
    (isolatedCap_inner_lower u p hp)

theorem isolatedCapArc_mem (u p : UnitDirections)
    (hp : p∈unitCap (u:Pt) (Real.sqrt (2/3))) (t : ComplementaryArcInterval) :
    isolatedCapArc u p hp t∈unitCap (u:Pt) (Real.sqrt (2/3)) := by
  have hp' : Real.sqrt (2/3)≤⟪(u:Pt),(p:Pt)⟫ := by
    change Real.sqrt (2/3)≤⟪(p:Pt),(u:Pt)⟫ at hp
    rw [real_inner_comm (u:Pt) (p:Pt)] at hp
    exact hp
  let v := complementaryArcVector (u:Pt) (p:Pt) t
  have hnpos : 0<‖v‖ := complementaryArcVector_norm_pos _ _ (direction_norm u)
    (direction_norm p) (isolatedCap_inner_lower u p hp) t
  have hnorm : ‖v‖≤1 := by
    have H := norm_add_le ((1-(t:ℝ)) • (u:Pt)) ((t:ℝ) • (p:Pt))
    change ‖v‖≤_ at H
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr t.2.2),abs_of_nonneg t.2.1,
      direction_norm u,direction_norm p] at H
    linarith only [H]
  have huu : ⟪(u:Pt),(u:Pt)⟫=(1:ℝ) := by
    rw [real_inner_self_eq_norm_sq,direction_norm];norm_num
  have hup : ⟪(u:Pt),(p:Pt)⟫≤1 := by
    simpa only [direction_norm,one_mul] using real_inner_le_norm (u:Pt) (p:Pt)
  have hnum : ⟪(u:Pt),(p:Pt)⟫≤⟪(u:Pt),v⟫ := by
    change _≤⟪(u:Pt),(1-(t:ℝ)) • (u:Pt)+(t:ℝ) • (p:Pt)⟫
    rw [inner_add_right,real_inner_smul_right,real_inner_smul_right,huu]
    nlinarith only [mul_nonneg (sub_nonneg.mpr t.2.2) (sub_nonneg.mpr hup)]
  have hnum0 : 0≤⟪(u:Pt),v⟫ := (Real.sqrt_nonneg (2/3:ℝ)).trans (hp'.trans hnum)
  have hdiv : ⟪(u:Pt),v⟫≤⟪(u:Pt),v⟫/‖v‖ := by
    apply (le_div_iff₀ hnpos).2
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hnorm hnum0
  change Real.sqrt (2/3)≤⟪rayPoint v,(u:Pt)⟫
  rw [real_inner_comm (u:Pt) (rayPoint v),rayPoint_inner]
  exact hp'.trans (hnum.trans hdiv)

/-- Generic cap connected-component consequence. Actual consumers must prove
hclear using original nonincident-arc clearance, including all trace vertices. -/
theorem isolatedCap_subset_one_actual_region (X : Finset Pt) (o : Pt)
    (u : UnitDirections)
    (hclear : unitCap (u:Pt) (Real.sqrt (2/3))⊆actualComplement X o) :
    ∃F : ActualComplementaryFace X o,
      unitCap (u:Pt) (Real.sqrt (2/3))⊆F.val := by
  have huCap : u∈unitCap (u:Pt) (Real.sqrt (2/3)) := by
    change Real.sqrt (2/3)≤⟪(u:Pt),(u:Pt)⟫
    rw [real_inner_self_eq_norm_sq,direction_norm]
    simpa only [one_pow] using isolatedCap_gamma_le_one
  have huC := hclear huCap
  let F : ActualComplementaryFace X o :=
    ⟨actualComplementaryRegion X o u,⟨u,huC,rfl⟩⟩
  refine ⟨F,?_⟩
  intro p hp
  let f := isolatedCapArc u p hp
  have hc : Continuous f :=
    (complementaryArcPoint_continuous _ _ (direction_norm u) (direction_norm p)
      (isolatedCap_inner_lower u p hp)).subtype_mk _
  have huR : u∈Set.range f := by
    refine ⟨⟨0,by norm_num⟩,?_⟩
    apply Subtype.ext
    exact complementaryArcPoint_zero _ _ (direction_norm u)
  have hpR : p∈Set.range f := by
    refine ⟨⟨1,by norm_num⟩,?_⟩
    apply Subtype.ext
    exact complementaryArcPoint_one _ _ (direction_norm p)
  have hsub : Set.range f⊆actualComplement X o := by
    rintro z ⟨t,rfl⟩
    exact hclear (isolatedCapArc_mem u p hp t)
  letI : PreconnectedSpace ComplementaryArcInterval :=
    isPreconnected_iff_preconnectedSpace.mp (convex_Icc (0:ℝ) 1).isPreconnected
  exact (isPreconnected_range hc).subset_connectedComponentIn huR hsub hpR

#print axioms isolatedCapArc_mem
#print axioms isolatedCap_subset_one_actual_region
end
end Erdos1084.PaperBCompletion
