import PaperBCompletion.ActualStrictArcSideLabelsPoint

/-! The actual two local side labels are constant along the WHOLE strict
original arc. Thresholds need not vary continuously or have a uniform bound. -/
namespace Erdos1084.PaperBCompletion
open Set Erdos1084.Chain3D Erdos1084.Chain3D.PaperB Classical
open scoped RealInnerProductSpace
noncomputable section

theorem actual_strict_arc_positive_locally_constant {X : Finset Pt} {o : Pt} (hX : UnitSeparated X)
    (d : ActualStarDart X o) :
    IsLocallyConstant (fun t : StrictArcInterval=>(actualStrictArcSidePackage hX d t).positive) := by
  apply (IsLocallyConstant.iff_exists_open _).mpr
  intro t
  let K := actualStrictArcSidePackage hX d t
  let U : Set StrictArcInterval := {s|K.threshold<⟪(strictArcUnitPoint d s:Pt),(strictArcUnitPoint d t:Pt)⟫}
  have hP : Continuous (fun s : StrictArcInterval=>(strictArcUnitPoint d s:Pt)) :=
    continuous_subtype_val.comp (strictArcUnitPoint_continuous d)
  have hU : IsOpen U := isOpen_lt continuous_const (hP.inner continuous_const)
  have ht : t∈U := by
    have hn : ‖(strictArcUnitPoint d t:Pt)‖=1 := by
      simpa only [Metric.mem_sphere,dist_zero_right] using (strictArcUnitPoint d t).property
    change K.threshold<⟪(strictArcUnitPoint d t:Pt),(strictArcUnitPoint d t:Pt)⟫
    rw [real_inner_self_eq_norm_sq,hn,one_pow]
    exact K.threshold_lt_one
  refine ⟨U,hU,ht,?_⟩
  intro s hs
  let L := actualStrictArcSidePackage hX d s
  exact (auxiliary_positive_labels_near (strictArcUnitPoint d t) (strictArcUnitPoint d s)
    (complementaryEdgeNormal hX d) (complementaryEdgeNormal_spec hX d).1
    (strictArcUnitPoint_normal_zero hX d s) K.threshold L.threshold L.threshold_pos L.threshold_lt_one
    K.positive L.positive K.positive_subset L.positive_subset hs).symm

theorem actual_strict_arc_negative_locally_constant {X : Finset Pt} {o : Pt} (hX : UnitSeparated X)
    (d : ActualStarDart X o) :
    IsLocallyConstant (fun t : StrictArcInterval=>(actualStrictArcSidePackage hX d t).negative) := by
  apply (IsLocallyConstant.iff_exists_open _).mpr
  intro t
  let K := actualStrictArcSidePackage hX d t
  let U : Set StrictArcInterval := {s|K.threshold<⟪(strictArcUnitPoint d s:Pt),(strictArcUnitPoint d t:Pt)⟫}
  have hP : Continuous (fun s : StrictArcInterval=>(strictArcUnitPoint d s:Pt)) :=
    continuous_subtype_val.comp (strictArcUnitPoint_continuous d)
  have hU : IsOpen U := isOpen_lt continuous_const (hP.inner continuous_const)
  have ht : t∈U := by
    have hn : ‖(strictArcUnitPoint d t:Pt)‖=1 := by
      simpa only [Metric.mem_sphere,dist_zero_right] using (strictArcUnitPoint d t).property
    change K.threshold<⟪(strictArcUnitPoint d t:Pt),(strictArcUnitPoint d t:Pt)⟫
    rw [real_inner_self_eq_norm_sq,hn,one_pow]
    exact K.threshold_lt_one
  refine ⟨U,hU,ht,?_⟩
  intro s hs
  let L := actualStrictArcSidePackage hX d s
  exact (auxiliary_negative_labels_near (strictArcUnitPoint d t) (strictArcUnitPoint d s)
    (complementaryEdgeNormal hX d) (complementaryEdgeNormal_spec hX d).1
    (strictArcUnitPoint_normal_zero hX d s) K.threshold L.threshold L.threshold_pos L.threshold_lt_one
    K.negative L.negative K.negative_subset L.negative_subset hs).symm

theorem actual_strict_arc_labels_constant {X : Finset Pt} {o : Pt} (hX : UnitSeparated X)
    (d : ActualStarDart X o) (s t : StrictArcInterval) :
    (actualStrictArcSidePackage hX d s).positive=(actualStrictArcSidePackage hX d t).positive ∧
      (actualStrictArcSidePackage hX d s).negative=(actualStrictArcSidePackage hX d t).negative := by
  letI : PreconnectedSpace StrictArcInterval := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioo
  exact ⟨(actual_strict_arc_positive_locally_constant hX d).apply_eq_of_preconnectedSpace s t,
    (actual_strict_arc_negative_locally_constant hX d).apply_eq_of_preconnectedSpace s t⟩

#print axioms actual_strict_arc_positive_locally_constant
#print axioms actual_strict_arc_negative_locally_constant
#print axioms actual_strict_arc_labels_constant
end
end Erdos1084.PaperBCompletion
