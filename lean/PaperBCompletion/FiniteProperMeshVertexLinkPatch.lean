import PaperBCompletion.ActualDartRegionSurjectiveChart

/-! A genuine connected punctured gnomonic neighbourhood at ANY unit ray.
Its full angular range is explicit; no punctured-cap connectivity assumed. -/
namespace Erdos1084.PaperBCompletion
open Set Erdos1084.Chain3D Erdos1084.Chain3D.PaperB
open scoped RealInnerProductSpace
noncomputable section

abbrev MeshVertexLinkParameters (δ : ℝ) := Ioo (0:ℝ) δ × ℝ

def meshVertexLinkTangent (u : Pt) (hu : ‖u‖=1) (δ : ℝ) (hδ : δ≤(1/2:ℝ))
    (s : MeshVertexLinkParameters δ) : DartTangentDisk u :=
  ⟨(s.1:ℝ) • dartAngularTangent u s.2,by
    constructor
    · rw [real_inner_smul_right,dartAngularTangent_orthogonal u hu s.2,mul_zero]
    · rw [norm_smul,Real.norm_eq_abs,abs_of_pos s.1.property.1,dartAngularTangent_norm,mul_one]
      exact s.1.property.2.trans_le hδ⟩

def meshVertexLinkPoint (u : Pt) (hu : ‖u‖=1) (δ : ℝ) (hδ : δ≤(1/2:ℝ))
    (s : MeshVertexLinkParameters δ) : UnitDirections :=
  dartGnomonicInverse u hu (meshVertexLinkTangent u hu δ hδ s)

def meshVertexLinkPatch (u : Pt) (hu : ‖u‖=1) (δ : ℝ) (hδ : δ≤(1/2:ℝ)) : Set UnitDirections :=
  Set.range (meshVertexLinkPoint u hu δ hδ)

theorem meshVertexLinkPoint_continuous (u : Pt) (hu : ‖u‖=1) (δ : ℝ) (hδ : δ≤(1/2:ℝ)) :
    Continuous (meshVertexLinkPoint u hu δ hδ) := by
  apply (dartGnomonicInverse_continuous u hu).comp
  apply Continuous.subtype_mk
  exact (continuous_subtype_val.comp continuous_fst).smul
    ((dartAngularTangent_continuous u).comp continuous_snd)

theorem meshVertexLinkPatch_isPreconnected (u : Pt) (hu : ‖u‖=1) (δ : ℝ) (hδ : δ≤(1/2:ℝ)) :
    IsPreconnected (meshVertexLinkPatch u hu δ hδ) := by
  letI : PreconnectedSpace (Ioo (0:ℝ) δ) := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioo
  exact isPreconnected_range (meshVertexLinkPoint_continuous u hu δ hδ)

theorem meshVertexLinkPatch_ne_vertex (u : Pt) (hu : ‖u‖=1) (δ : ℝ) (hδ : δ≤(1/2:ℝ))
    (p : UnitDirections) (hp : p∈meshVertexLinkPatch u hu δ hδ) : (p:Pt)≠u := by
  obtain ⟨s,rfl⟩ := hp
  intro he
  have H := dartGnomonic_inverse u hu (meshVertexLinkTangent u hu δ hδ s)
  change dartGnomonic u (meshVertexLinkPoint u hu δ hδ s:Pt)=_ at H
  rw [he,dartGnomonic,real_inner_self_eq_norm_sq,hu] at H
  norm_num only [one_pow,inv_one,one_smul,sub_self] at H
  have Hn := congrArg norm H
  change ‖(0:Pt)‖=‖(s.1:ℝ) • dartAngularTangent u s.2‖ at Hn
  rw [norm_zero,norm_smul,Real.norm_eq_abs,abs_of_pos s.1.property.1,dartAngularTangent_norm,mul_one] at Hn
  exact s.1.property.1.ne' Hn.symm

/-- The patch lies in an ACTUAL cap whenever the scalar radius is small.
The final mesh caller derives this scalar bound from finite clearance. -/
theorem meshVertexLinkPatch_cap (u : Pt) (hu : ‖u‖=1) (δ C : ℝ)
    (hδ : δ≤(1/2:ℝ)) (hC : 0≤C) (hC1 : C≤1) (hδC : δ≤1-C)
    (p : UnitDirections) (hp : p∈meshVertexLinkPatch u hu δ hδ) : C≤⟪(p:Pt),u⟫ := by
  obtain ⟨s,rfl⟩ := hp
  let q := meshVertexLinkTangent u hu δ hδ s
  have hn := dartTangentDisk_norm_pos u hu q
  have hq : ‖(q:Pt)‖=(s.1:ℝ) := by
    change ‖(s.1:ℝ) • dartAngularTangent u s.2‖=_
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos s.1.property.1,dartAngularTangent_norm,mul_one]
  have hN : ‖u+(q:Pt)‖≤1+(s.1:ℝ) := by
    simpa only [hu,hq] using norm_add_le u (q:Pt)
  have hi : ⟪u+(q:Pt),u⟫=1 := by
    rw [inner_add_left,real_inner_self_eq_norm_sq,hu,real_inner_comm u (q:Pt),q.property.1]
    norm_num
  change C≤⟪rayPoint (u+(q:Pt)),u⟫
  rw [rayPoint,real_inner_smul_left,hi,mul_one,←one_div]
  apply (le_div_iff₀ hn).mpr
  calc
    C*‖u+(q:Pt)‖≤C*(1+(s.1:ℝ)) := mul_le_mul_of_nonneg_left hN hC
    _=C+C*(s.1:ℝ) := by ring
    _≤C+(s.1:ℝ) := add_le_add_right (mul_le_of_le_one_left s.1.property.1.le hC1) C
    _≤1 := by linarith only [s.1.property.2,hδC]

#print axioms meshVertexLinkPatch_isPreconnected
#print axioms meshVertexLinkPatch_ne_vertex
#print axioms meshVertexLinkPatch_cap
end
end Erdos1084.PaperBCompletion
