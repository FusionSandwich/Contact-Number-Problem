import PaperBCompletion.ActualOriginalFaceFrontierVertex

/-! A strict original-arc frontier point belongs to one of the two actual
original dart sides. All local trace and region placements are derived. -/
namespace Erdos1084.PaperBCompletion
open Set Erdos1084.Chain3D Erdos1084.Chain3D.PaperB Classical
open scoped RealInnerProductSpace
noncomputable section

theorem actual_original_strict_arc_frontier_dart {X : Finset Pt} {o : Pt} (hX : UnitSeparated X)
    (F : ActualComplementaryFace X o) (p : UnitDirections) (hpF : p∈frontier F.val)
    (d : ActualStarDart X o) (hpArc : p.val∈contactShortArc d.fst d.snd)
    (hp0 : p.val≠contactStarRay d.fst) (hp1 : p.val≠contactStarRay d.snd) :
    ∃e : ActualWholeWalkFaceDart hX F,
      p∈sphericalMinorArc (contactStarRay e.val.fst) (contactStarRay e.val.snd) := by
  obtain ⟨c0,Fp,Fn,hc0,hc1,Htrace,hPlace,_⟩ := actual_auxiliary_trace_cap_account hX d p hpArc hp0 hp1
  let U : Set UnitDirections := {q|c0<⟪(q:Pt),(p:Pt)⟫}
  have hU : IsOpen U := isOpen_lt continuous_const (continuous_subtype_val.inner continuous_const)
  have hpU : p∈U := by
    have hpN : ‖(p:Pt)‖=1 := by simpa only [Metric.mem_sphere,dist_zero_right] using p.property
    change c0<⟪(p:Pt),(p:Pt)⟫
    rw [real_inner_self_eq_norm_sq,hpN,one_pow]
    exact hc1
  obtain ⟨q,hqU,hqF⟩ := mem_closure_iff.mp (frontier_subset_closure hpF) U hU hpU
  have hqC : q∈actualComplement X o := originalFrontier_face_subset_complement F hqF
  have hqNear : c0<⟪(q:Pt),(p:Pt)⟫ := hqU
  have hqN : ⟪(q:Pt),complementaryEdgeNormal hX d⟫≠0 := by
    intro hzero
    apply hqC
    apply (Htrace c0 le_rfl hc1.le q hqNear.le).mpr
    rwa [real_inner_comm] at hzero
  have hLabels : F=Fp ∨ F=Fn := by
    rcases lt_or_gt_of_ne hqN with hneg|hpos
    · exact Or.inr (originalFrontier_region_eq_of_mem F Fn q hqF (hPlace.2 ⟨hqNear.le,hneg⟩))
    · exact Or.inl (originalFrontier_region_eq_of_mem F Fp q hqF (hPlace.1 ⟨hqNear.le,hpos⟩))
  have hSides := actual_strict_arc_cap_side_labels hX d p hpArc hp0 hp1 c0 hc0 hc1 Fp Fn hPlace.1 hPlace.2
  have hRight : F=actualDartRightRegion hX d ∨ F=actualDartRightRegion hX d.symm := by
    rcases hSides with ⟨hP,hN⟩|⟨hP,hN⟩
    · rcases hLabels with h|h
      · exact Or.inl (h.trans hP)
      · exact Or.inr (h.trans hN)
    · rcases hLabels with h|h
      · exact Or.inr (h.trans hP)
      · exact Or.inl (h.trans hN)
  rcases hRight with h|h
  · exact ⟨⟨d,h⟩,hpArc⟩
  · refine ⟨⟨d.symm,h⟩,?_⟩
    change p.val∈contactShortArc d.snd d.fst
    rwa [actualTraceSubdivision_arc_comm]

#print axioms actual_original_strict_arc_frontier_dart
end
end Erdos1084.PaperBCompletion
