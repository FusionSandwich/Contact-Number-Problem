import PaperBCompletion.ActualLensHalfMeasureGeometry

/-! Radius-independent form of the reflection argument for closed
cap-lens halves. The great-circle seam has zero solid angle. -/
namespace Erdos1084.PaperBUniform

open Set MeasureTheory Chain3D Chain3D.PaperB PaperBCompletion
open scoped RealInnerProductSpace

noncomputable section

theorem unit_lens_positive_half_real_area (u v n : Pt) (c : ℝ) (hn : n ≠ 0)
    (hnu : ⟪n,u⟫ = 0) (hnv : ⟪n,v⟫ = 0) :
    solidAngle.real (unitLens u v c ∩ {p : UnitDirections | 0 ≤ ⟪(p:Pt),n⟫}) =
      solidAngle.real (unitLens u v c)/2 := by
  let P := unitLens u v c ∩ {p : UnitDirections | 0 ≤ ⟪(p:Pt),n⟫}
  let N := unitLens u v c ∩ {p : UnitDirections | ⟪(p:Pt),n⟫ ≤ 0}
  have hN : MeasurableSet N :=
    ((unitCap_isClosed u c).inter (unitCap_isClosed v c)).measurableSet.inter
      (isClosed_le (continuous_subtype_val.inner continuous_const) continuous_const).measurableSet
  have hInv : triangleSphereMap (lensPlaneReflection n) ⁻¹' N = P := by
    ext p
    change ((c ≤ ⟪lensPlaneReflection n (p:Pt),u⟫ ∧ c ≤ ⟪lensPlaneReflection n (p:Pt),v⟫) ∧
      ⟪lensPlaneReflection n (p:Pt),n⟫ ≤ 0) ↔
        ((c ≤ ⟪(p:Pt),u⟫ ∧ c ≤ ⟪(p:Pt),v⟫) ∧ 0 ≤ ⟪(p:Pt),n⟫)
    rw [lensPlaneReflection_fixed_inner _ _ _ hnu,lensPlaneReflection_fixed_inner _ _ _ hnv,
      lensPlaneReflection_normal_inner,neg_nonpos]
  have hMeasure := solidAngle_isometry_preimage (lensPlaneReflection n) N hN
  rw [hInv] at hMeasure
  have hEq : solidAngle.real P = solidAngle.real N := congrArg ENNReal.toReal hMeasure
  have hUnion : P ∪ N = unitLens u v c := by
    ext p
    constructor
    · exact fun h => h.elim (fun h => h.1) (fun h => h.1)
    · intro h
      rcases le_total 0 ⟪(p:Pt),n⟫ with hp | hp
      · exact Or.inl ⟨h,hp⟩
      · exact Or.inr ⟨h,hp⟩
  have hSeam : solidAngle (P ∩ N) = 0 := by
    apply measure_mono_null (t:=triangleEquator n) _ (solidAngle_equator_zero n hn)
    intro p hp
    change ⟪(p:Pt),n⟫ = 0
    exact le_antisymm hp.2.2 hp.1.2
  have hSum := measure_union_add_inter (μ:=solidAngle) P hN
  rw [hUnion,hSeam,add_zero] at hSum
  have hS := congrArg ENNReal.toReal hSum
  rw [ENNReal.toReal_add (measure_ne_top solidAngle _) (measure_ne_top solidAngle _)] at hS
  change solidAngle.real (unitLens u v c) = solidAngle.real P+solidAngle.real N at hS
  change solidAngle.real P = _
  linarith only [hS,hEq]

#print axioms unit_lens_positive_half_real_area

end
end Erdos1084.PaperBUniform
