import PaperBCompletion.ActualStrictArcSideLabelsMidpoint

/-! Universal elimination of the derived local side labels, plus a natural
actual-only small-cap formula using the SAME original dart-side regions. -/
namespace Erdos1084.PaperBCompletion
open Set MeasureTheory Erdos1084.Chain3D Erdos1084.Chain3D.PaperB Classical
open scoped RealInnerProductSpace
noncomputable section

theorem actual_strict_arc_package_labels {X : Finset Pt} {o : Pt} (hX : UnitSeparated X)
    (d : ActualStarDart X o) (t : StrictArcInterval) :
    let K := actualStrictArcSidePackage hX d t
    (K.positive=actualDartRightRegion hX d ∧ K.negative=actualDartRightRegion hX d.symm) ∨
      (K.positive=actualDartRightRegion hX d.symm ∧ K.negative=actualDartRightRegion hX d) := by
  have H := actual_strict_arc_labels_constant hX d t strictArcHalf
  rcases actual_strict_arc_midpoint_labels hX d with ⟨hP,hN⟩|⟨hP,hN⟩
  · exact Or.inl ⟨H.1.trans hP,H.2.trans hN⟩
  · exact Or.inr ⟨H.1.trans hP,H.2.trans hN⟩

theorem actual_strict_arc_point_parameter {X : Finset Pt} {o : Pt} (hX : UnitSeparated X)
    (d : ActualStarDart X o) (p : UnitDirections) (hp : p.val∈contactShortArc d.fst d.snd)
    (hp0 : p.val≠contactStarRay d.fst) (hp1 : p.val≠contactStarRay d.snd) :
    ∃t : StrictArcInterval,strictArcUnitPoint d t=p := by
  let a := actualOriginalArcParameter hX d p.val
  have haP := actualOriginalArcParameter_point hX d p.val hp
  have ha0 : (a:ℝ)≠0 := by
    intro H
    have He : a=(⟨0,by norm_num⟩:ComplementaryArcInterval) := Subtype.ext H
    change complementaryArcPoint (contactStarRay d.fst) (contactStarRay d.snd) a=p.val at haP
    rw [He,complementaryArcPoint_zero _ _ (contactStarRay_norm _)] at haP
    exact hp0 haP.symm
  have ha1 : (a:ℝ)≠1 := by
    intro H
    have He : a=(⟨1,by norm_num⟩:ComplementaryArcInterval) := Subtype.ext H
    change complementaryArcPoint (contactStarRay d.fst) (contactStarRay d.snd) a=p.val at haP
    rw [He,complementaryArcPoint_one _ _ (contactStarRay_norm _)] at haP
    exact hp1 haP.symm
  let t : StrictArcInterval := ⟨a,lt_of_le_of_ne a.property.1 (Ne.symm ha0),lt_of_le_of_ne a.property.2 ha1⟩
  exact ⟨t,Subtype.ext haP⟩

theorem actual_strict_arc_cap_side_labels {X : Finset Pt} {o : Pt} (hX : UnitSeparated X)
    (d : ActualStarDart X o) (p : UnitDirections) (hp : p.val∈contactShortArc d.fst d.snd)
    (hp0 : p.val≠contactStarRay d.fst) (hp1 : p.val≠contactStarRay d.snd)
    (c0 : ℝ) (_hc0 : 0<c0) (hc1 : c0<1) (Fp Fn : ActualComplementaryFace X o)
    (hPos : auxiliaryCapStrictPos p.val (complementaryEdgeNormal hX d) c0⊆Fp.val)
    (hNeg : auxiliaryCapStrictNeg p.val (complementaryEdgeNormal hX d) c0⊆Fn.val) :
    (Fp=actualDartRightRegion hX d ∧ Fn=actualDartRightRegion hX d.symm) ∨
      (Fp=actualDartRightRegion hX d.symm ∧ Fn=actualDartRightRegion hX d) := by
  obtain ⟨t,ht⟩ := actual_strict_arc_point_parameter hX d p hp hp0 hp1
  let K := actualStrictArcSidePackage hX d t
  have hn := (complementaryEdgeNormal_spec hX d).1
  have hnp : ⟪complementaryEdgeNormal hX d,p.val⟫=0 := (complementaryEdgeNormal_spec hX d).2 hp
  have hPK : auxiliaryCapStrictPos p.val (complementaryEdgeNormal hX d) K.threshold⊆K.positive.val := by
    rw [←ht];exact K.positive_subset
  have hNK : auxiliaryCapStrictNeg p.val (complementaryEdgeNormal hX d) K.threshold⊆K.negative.val := by
    rw [←ht];exact K.negative_subset
  have hFp := auxiliary_positive_labels_unique p (complementaryEdgeNormal hX d) hn hnp c0 K.threshold hc1
    K.threshold_pos K.threshold_lt_one Fp K.positive hPos hPK
  have hFn := auxiliary_negative_labels_unique p (complementaryEdgeNormal hX d) hn hnp c0 K.threshold hc1
    K.threshold_pos K.threshold_lt_one Fn K.negative hNeg hNK
  rcases actual_strict_arc_package_labels hX d t with ⟨hP,hN⟩|⟨hP,hN⟩
  · exact Or.inl ⟨hFp.trans hP,hFn.trans hN⟩
  · exact Or.inr ⟨hFp.trans hP,hFn.trans hN⟩

theorem actual_strict_arc_cap_side_indicators {X : Finset Pt} {o : Pt} (hX : UnitSeparated X)
    (d : ActualStarDart X o) (p : UnitDirections) (hp : p.val∈contactShortArc d.fst d.snd)
    (hp0 : p.val≠contactStarRay d.fst) (hp1 : p.val≠contactStarRay d.snd)
    (c0 : ℝ) (hc0 : 0<c0) (hc1 : c0<1) (Fp Fn : ActualComplementaryFace X o)
    (hPos : auxiliaryCapStrictPos p.val (complementaryEdgeNormal hX d) c0⊆Fp.val)
    (hNeg : auxiliaryCapStrictNeg p.val (complementaryEdgeNormal hX d) c0⊆Fn.val)
    (F : ActualComplementaryFace X o) :
    ((if F=Fp then (1:ℝ) else 0)+(if F=Fn then (1:ℝ) else 0))=
      ((if F=actualDartRightRegion hX d then (1:ℝ) else 0)+
        (if F=actualDartRightRegion hX d.symm then (1:ℝ) else 0)) := by
  rcases actual_strict_arc_cap_side_labels hX d p hp hp0 hp1 c0 hc0 hc1 Fp Fn hPos hNeg with ⟨hP,hN⟩|⟨hP,hN⟩
  · rw [hP,hN]
  · rw [hP,hN];ring

theorem actual_auxiliary_trace_cap_dart_account {X : Finset Pt} {o : Pt} (hX : UnitSeparated X)
    (d : ActualStarDart X o) (p : UnitDirections) (hp : p.val∈contactShortArc d.fst d.snd)
    (hp0 : p.val≠contactStarRay d.fst) (hp1 : p.val≠contactStarRay d.snd) :
    ∃c0 : ℝ,0<c0 ∧ c0<1 ∧ ∀c : ℝ,c0≤c → c≤1 → ∀F : ActualComplementaryFace X o,
      solidAngle.real (F.val∩unitCap p.val c)=(1-c)*Real.pi*
        ((if F=actualDartRightRegion hX d then (1:ℝ) else 0)+
          (if F=actualDartRightRegion hX d.symm then (1:ℝ) else 0)) := by
  obtain ⟨c0,Fp,Fn,hc0,hc1,_,hPlace,Harea⟩ := actual_auxiliary_trace_cap_account hX d p hp hp0 hp1
  refine ⟨c0,hc0,hc1,?_⟩
  intro c hc hc' F
  rw [Harea c hc hc' F,actual_strict_arc_cap_side_indicators hX d p hp hp0 hp1 c0 hc0 hc1 Fp Fn hPlace.1 hPlace.2 F]

#print axioms actual_strict_arc_package_labels
#print axioms actual_strict_arc_point_parameter
#print axioms actual_strict_arc_cap_side_labels
#print axioms actual_strict_arc_cap_side_indicators
#print axioms actual_auxiliary_trace_cap_dart_account
end
end Erdos1084.PaperBCompletion
