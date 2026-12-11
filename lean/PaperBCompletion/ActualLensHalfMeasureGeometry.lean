import Chain3D.PaperBLensEvaluation
import PaperBCompletion.SphericalTriangleMeasureIsometry

/-! Reflection geometry of the actual closed equal-R lens halves. -/
namespace Erdos1084.PaperBCompletion
open Erdos1084.Chain3D Erdos1084.Chain3D.PaperB Set MeasureTheory Classical
open scoped RealInnerProductSpace

noncomputable def lensPlaneReflection (n : Pt) : Pt ≃ₗᵢ[ℝ] Pt := (ℝ ∙ n)ᗮ.reflection

theorem lensPlaneReflection_fix (n u : Pt) (hnu : ⟪n,u⟫=0) :
    lensPlaneReflection n u=u := by
  apply Submodule.reflection_mem_subspace_eq_self
  rw [Submodule.mem_orthogonal_singleton_iff_inner_left,real_inner_comm]
  exact hnu

theorem lensPlaneReflection_normal (n : Pt) : lensPlaneReflection n n= -n :=
  Submodule.reflection_orthogonalComplement_singleton_eq_neg n

theorem lensPlaneReflection_normal_inner (n p : Pt) :
    ⟪lensPlaneReflection n p,n⟫= -⟪p,n⟫ := by
  have H := (lensPlaneReflection n).inner_map_map p n
  rw [lensPlaneReflection_normal,inner_neg_right] at H
  linarith only [H]

theorem lensPlaneReflection_fixed_inner (n u p : Pt) (hnu : ⟪n,u⟫=0) :
    ⟪lensPlaneReflection n p,u⟫=⟪p,u⟫ := by
  have H := (lensPlaneReflection n).inner_map_map p u
  rwa [lensPlaneReflection_fix n u hnu] at H

noncomputable def actualRLensHalfPos (u v n : Pt) : Set UnitDirections :=
  unitLens u v (Real.sqrt (2/3)) ∩ {p|0≤⟪(p:Pt),n⟫}

noncomputable def actualRLensHalfNeg (u v n : Pt) : Set UnitDirections :=
  unitLens u v (Real.sqrt (2/3)) ∩ {p|⟪(p:Pt),n⟫≤0}

theorem actualRLensHalfPos_measurable (u v n : Pt) : MeasurableSet (actualRLensHalfPos u v n) :=
  ((unitCap_isClosed u _).inter (unitCap_isClosed v _)).measurableSet.inter
    (isClosed_le continuous_const (continuous_subtype_val.inner continuous_const)).measurableSet

theorem actualRLensHalfNeg_measurable (u v n : Pt) : MeasurableSet (actualRLensHalfNeg u v n) :=
  ((unitCap_isClosed u _).inter (unitCap_isClosed v _)).measurableSet.inter
    (isClosed_le (continuous_subtype_val.inner continuous_const) continuous_const).measurableSet

/-- The constructed reflection preserves the full actual lens and exchanges
its closed supporting-plane halves, including the common great-circle seam. -/
theorem actualRLensHalf_reflection_preimage (u v n : Pt)
    (hnu : ⟪n,u⟫=0) (hnv : ⟪n,v⟫=0) :
    triangleSphereMap (lensPlaneReflection n) ⁻¹' actualRLensHalfNeg u v n=
      actualRLensHalfPos u v n := by
  ext p
  change ((Real.sqrt (2/3)≤⟪lensPlaneReflection n (p:Pt),u⟫ ∧
    Real.sqrt (2/3)≤⟪lensPlaneReflection n (p:Pt),v⟫) ∧
    ⟪lensPlaneReflection n (p:Pt),n⟫≤0) ↔
      ((Real.sqrt (2/3)≤⟪(p:Pt),u⟫ ∧ Real.sqrt (2/3)≤⟪(p:Pt),v⟫) ∧ 0≤⟪(p:Pt),n⟫)
  rw [lensPlaneReflection_fixed_inner n u _ hnu,lensPlaneReflection_fixed_inner n v _ hnv,
    lensPlaneReflection_normal_inner]
  simp only [neg_nonpos]

theorem actualRLensHalf_union (u v n : Pt) :
    actualRLensHalfPos u v n∪actualRLensHalfNeg u v n=unitLens u v (Real.sqrt (2/3)) := by
  ext p
  constructor
  · exact fun h=>h.elim (fun h=>h.1) (fun h=>h.1)
  · intro hp
    rcases le_total 0 ⟪(p:Pt),n⟫ with h|h
    · exact Or.inl ⟨hp,h⟩
    · exact Or.inr ⟨hp,h⟩

theorem actualRLensHalf_seam_null (u v n : Pt) (hn : n≠0) :
    solidAngle (actualRLensHalfPos u v n∩actualRLensHalfNeg u v n)=0 := by
  apply measure_mono_null (t:=triangleEquator n) _ (solidAngle_equator_zero n hn)
  intro p hp
  change ⟪(p:Pt),n⟫=0
  exact le_antisymm hp.2.2 hp.1.2

#print axioms lensPlaneReflection_fix
#print axioms lensPlaneReflection_normal_inner
#print axioms actualRLensHalf_reflection_preimage
#print axioms actualRLensHalf_union
#print axioms actualRLensHalf_seam_null
end Erdos1084.PaperBCompletion
