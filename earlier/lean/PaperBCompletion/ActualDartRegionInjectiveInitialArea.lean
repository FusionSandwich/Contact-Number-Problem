import PaperBCompletion.ActualDartRegionInjectiveInitialPartition
import PaperBCompletion.HemisphereLensGeneralEvaluation

/-! Exact ORIGINAL solid-angle area pi/2 of each actual initial octant
triangle, derived by the already qualified actual hemisphere-lune account. -/
namespace Erdos1084.PaperBCompletion
open Set MeasureTheory Erdos1084.Chain3D Erdos1084.Chain3D.PaperB
open scoped RealInnerProductSpace
noncomputable section

theorem injectiveInitialOctant_eq_triple (τ : Fin 3→Bool) :
    injectiveInitialOctant τ=hemisphereTriple (triangleHemisphere (injectiveInitialVertex τ 0))
      (triangleHemisphere (injectiveInitialVertex τ 1)) (triangleHemisphere (injectiveInitialVertex τ 2)) := by
  ext p
  rw [injectiveInitialOctant_eq_hemispheres]
  simp only [mem_iInter,hemisphereTriple,mem_inter_iff]
  constructor
  · intro H;exact ⟨⟨H 0,H 1⟩,H 2⟩
  · rintro ⟨⟨H0,H1⟩,H2⟩ i
    fin_cases i <;> simp_all

private theorem initial_hemisphere_pair_area (τ : Fin 3→Bool) (i j : Fin 3) (hij : i≠j) :
    (solidAngle (triangleHemisphere (injectiveInitialVertex τ i) ∩
      triangleHemisphere (injectiveInitialVertex τ j))).toReal=Real.pi := by
  change solidAngle.real (unitLens (injectiveInitialVertex τ i) (injectiveInitialVertex τ j) 0)=Real.pi
  have hi : ⟪injectiveInitialVertex τ i,injectiveInitialVertex τ j⟫=Real.cos (Real.pi/2) := by
    rw [injectiveInitialVertex_pair_inner τ i j hij,Real.cos_pi_div_two]
  have H := actual_hemisphere_lens_general_real_area _ _ (injectiveInitialVertex_norm τ i)
    (injectiveInitialVertex_norm τ j) (Real.pi/2) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) hi
  linarith

theorem injectiveInitialOctant_real_area (τ : Fin 3→Bool) :
    solidAngle.real (injectiveInitialOctant τ)=Real.pi/2 := by
  have hn (i : Fin 3) : injectiveInitialVertex τ i≠0 := by
    apply norm_pos_iff.mp
    rw [injectiveInitialVertex_norm]
    norm_num
  have H := solidAngle_three_lune_account (injectiveInitialVertex τ 0)
    (injectiveInitialVertex τ 1) (injectiveInitialVertex τ 2) (hn 0) (hn 1) (hn 2)
  rw [initial_hemisphere_pair_area τ 0 1 (by decide),initial_hemisphere_pair_area τ 0 2 (by decide),
    initial_hemisphere_pair_area τ 1 2 (by decide),←injectiveInitialOctant_eq_triple τ] at H
  change (solidAngle (injectiveInitialOctant τ)).toReal=Real.pi/2
  linarith

#print axioms injectiveInitialOctant_real_area
end
end Erdos1084.PaperBCompletion
