import PaperBCompletion.ActualDartRegionInjectiveInitialOctants

/-! The actual initial octant triangles are closed and distinct triangles
have null overlap; no boundary points are dropped. -/
namespace Erdos1084.PaperBCompletion
open Set MeasureTheory Erdos1084.Chain3D Erdos1084.Chain3D.PaperB
open scoped RealInnerProductSpace
noncomputable section

theorem injectiveInitialOctant_eq_hemispheres (τ : Fin 3→Bool) :
    injectiveInitialOctant τ=⋂i : Fin 3,triangleHemisphere (injectiveInitialVertex τ i) := by
  ext p
  change ((p:Pt)∈triangleRayCone (injectiveInitialVertex τ 0) (injectiveInitialVertex τ 1)
    (injectiveInitialVertex τ 2))↔_
  rw [injectiveInitialCone_iff]
  simp only [mem_iInter]
  constructor
  · intro H i
    change 0≤⟪(p:Pt),injectiveInitialVertex τ i⟫
    simpa [injectiveInitialVertex,real_inner_smul_right,EuclideanSpace.inner_single_right,mul_comm] using H i
  · intro H i
    have h := H i
    change 0≤⟪(p:Pt),injectiveInitialVertex τ i⟫ at h
    simpa [injectiveInitialVertex,real_inner_smul_right,EuclideanSpace.inner_single_right,mul_comm] using h

theorem injectiveInitialOctant_isClosed (τ : Fin 3→Bool) : IsClosed (injectiveInitialOctant τ) := by
  rw [injectiveInitialOctant_eq_hemispheres]
  exact isClosed_iInter (fun i=>triangleHemisphere_isClosed _)

theorem injectiveInitialOctant_overlap_null (τ ρ : Fin 3→Bool) (hne : τ≠ρ) :
    solidAngle (injectiveInitialOctant τ ∩ injectiveInitialOctant ρ)=0 := by
  classical
  have hi : ∃i : Fin 3,τ i≠ρ i := by
    by_contra h
    apply hne
    funext i
    by_contra hi
    exact h ⟨i,hi⟩
  obtain ⟨i,hi⟩ := hi
  have hsub : injectiveInitialOctant τ ∩ injectiveInitialOctant ρ⊆
      triangleEquator (EuclideanSpace.single i 1) := by
    intro p hp
    have Hτ := (injectiveInitialCone_iff τ (p:Pt)).mp hp.1 i
    have Hρ := (injectiveInitialCone_iff ρ (p:Pt)).mp hp.2 i
    have he : (p:Pt) i=0 := by
      cases hτ : τ i <;> cases hρ : ρ i <;> simp_all [injectiveInitialSign] <;> linarith
    change ⟪(p:Pt),(EuclideanSpace.single i 1:Pt)⟫=0
    simpa [EuclideanSpace.inner_single_right,mul_comm] using he
  apply measure_mono_null hsub
  apply solidAngle_equator_zero
  intro h
  have H := congrArg (fun q:Pt=>q i) h
  simp [PiLp.single_apply] at H

#print axioms injectiveInitialOctant_eq_hemispheres
#print axioms injectiveInitialOctant_overlap_null
end
end Erdos1084.PaperBCompletion
