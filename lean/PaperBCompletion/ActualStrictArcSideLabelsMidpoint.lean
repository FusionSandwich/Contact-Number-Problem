import PaperBCompletion.ActualStrictArcSideLabelsNormal

/-! Actual midpoint identification with the already qualified strict-lens
dart-side regions. The supporting-normal sign is derived by cases. -/
namespace Erdos1084.PaperBCompletion
open Set Erdos1084.Chain3D Erdos1084.Chain3D.PaperB Classical
open scoped RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 600000

theorem actual_strict_arc_midpoint_strict_lens {X : Finset Pt} {o : Pt} (_hX : UnitSeparated X)
    (d : ActualStarDart X o) :
    Real.sqrt (2/3)<⟪(strictArcUnitPoint d strictArcHalf:Pt),contactStarRay d.fst⟫ ∧
      Real.sqrt (2/3)<⟪(strictArcUnitPoint d strictArcHalf:Pt),contactStarRay d.snd⟫ := by
  let u := contactStarRay d.fst
  let v := contactStarRay d.snd
  let c := ⟪u,v⟫
  have hc : (1/3:ℝ)<c := d.adj.2
  have hu := contactStarRay_norm d.fst
  have hv := contactStarRay_norm d.snd
  have hN2 : ‖u+v‖^2=2+2*c := by
    have H := rightTransportMidpoint_norm_sq u v hu hv 0
    simpa only [rightTransportMidpointVector,zero_smul,sub_zero,zero_pow (by norm_num : (2:ℕ)≠0),zero_mul,add_zero] using H
  have hN : 0<‖u+v‖ := by nlinarith only [hN2,hc,norm_nonneg (u+v)]
  have hGap : 0<(1+c)*(c-1/3) := mul_pos (by linarith only [hc]) (sub_pos.mpr hc)
  have hSq : (Real.sqrt (2/3)*‖u+v‖)^2<(1+c)^2 := by
    rw [mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ)≤2/3)]
    nlinarith only [hN2,hGap]
  have hlt : Real.sqrt (2/3)*‖u+v‖<1+c :=
    lt_of_pow_lt_pow_left₀ 2 (by linarith only [hc]) hSq
  have hCap : Real.sqrt (2/3)<(1+c)/‖u+v‖ := (lt_div_iff₀ hN).mpr hlt
  have hL : ⟪u,u+v⟫=1+c := by
    rw [inner_add_right,real_inner_self_eq_norm_sq,hu]
    norm_num [c]
  have hR : ⟪v,u+v⟫=1+c := by
    rw [inner_add_right,real_inner_self_eq_norm_sq,hv,real_inner_comm u v]
    norm_num [c];ring
  constructor
  · rw [strictArcUnitPoint_half,real_inner_comm,rayPoint_inner,hL]
    exact hCap
  · rw [strictArcUnitPoint_half,real_inner_comm,rayPoint_inner,hR]
    exact hCap

theorem actual_strict_arc_midpoint_half_lens_witnesses {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (d : ActualStarDart X o) :
    let K := actualStrictArcSidePackage hX d strictArcHalf
    ∃qp qn : UnitDirections,qp∈K.positive.val ∧ qn∈K.negative.val ∧
      qp∈unitLens (contactStarRay d.fst) (contactStarRay d.snd) (Real.sqrt (2/3)) ∧
      qn∈unitLens (contactStarRay d.fst) (contactStarRay d.snd) (Real.sqrt (2/3)) ∧
      0<⟪(qp:Pt),complementaryEdgeNormal hX d⟫ ∧ ⟪(qn:Pt),complementaryEdgeNormal hX d⟫<0 := by
  let p := strictArcUnitPoint d strictArcHalf
  let K := actualStrictArcSidePackage hX d strictArcHalf
  let O : Set UnitDirections := {q|Real.sqrt (2/3)<⟪(q:Pt),contactStarRay d.fst⟫ ∧
    Real.sqrt (2/3)<⟪(q:Pt),contactStarRay d.snd⟫}
  have hOL : IsOpen {q : UnitDirections|Real.sqrt (2/3)<⟪(q:Pt),contactStarRay d.fst⟫} :=
    isOpen_lt continuous_const (continuous_subtype_val.inner continuous_const)
  have hOR : IsOpen {q : UnitDirections|Real.sqrt (2/3)<⟪(q:Pt),contactStarRay d.snd⟫} :=
    isOpen_lt continuous_const (continuous_subtype_val.inner continuous_const)
  have hO : IsOpen O := hOL.inter hOR
  obtain ⟨C,_,hC1,Hcap⟩ := finiteMesh_closed_cap_subset_open p O hO (actual_strict_arc_midpoint_strict_lens hX d)
  let c := max K.threshold C
  have hc0 : 0<c := K.threshold_pos.trans_le (le_max_left _ _)
  have hc1 : c<1 := max_lt K.threshold_lt_one hC1
  have hpN : ‖(p:Pt)‖=1 := by simpa only [Metric.mem_sphere,dist_zero_right] using p.property
  have hn := (complementaryEdgeNormal_spec hX d).1
  have hnp := strictArcUnitPoint_normal_zero hX d strictArcHalf
  obtain ⟨qp,hqp⟩ := auxiliaryCapStrictPos_nonempty p.val (complementaryEdgeNormal hX d) hpN hn hnp c hc0 hc1
  obtain ⟨qn,hqn⟩ := auxiliaryCapStrictNeg_nonempty p.val (complementaryEdgeNormal hX d) hpN hn hnp c hc0 hc1
  have hpCaps := Hcap qp ((le_max_right K.threshold C).trans hqp.1)
  have hnCaps := Hcap qn ((le_max_right K.threshold C).trans hqn.1)
  exact ⟨qp,qn,K.positive_subset ⟨(le_max_left K.threshold C).trans hqp.1,hqp.2⟩,
    K.negative_subset ⟨(le_max_left K.threshold C).trans hqn.1,hqn.2⟩,
    ⟨hpCaps.1.le,hpCaps.2.le⟩,⟨hnCaps.1.le,hnCaps.2.le⟩,hqp.2,hqn.2⟩

private theorem sideFace_eq_of_mem {X : Finset Pt} {o : Pt} (F G : ActualComplementaryFace X o)
    (p : UnitDirections) (hpF : p∈F.val) (hpG : p∈G.val) : F=G := by
  by_contra hn
  exact Set.disjoint_left.mp (actualComplementaryFace_pairwiseDisjoint X o hn) hpF hpG

theorem actual_strict_arc_midpoint_labels {X : Finset Pt} {o : Pt} (hX : UnitSeparated X)
    (d : ActualStarDart X o) :
    let K := actualStrictArcSidePackage hX d strictArcHalf
    (K.positive=actualDartRightRegion hX d ∧ K.negative=actualDartRightRegion hX d.symm) ∨
      (K.positive=actualDartRightRegion hX d.symm ∧ K.negative=actualDartRightRegion hX d) := by
  let K := actualStrictArcSidePackage hX d strictArcHalf
  obtain ⟨qp,qn,hpRegion,hnRegion,hpLens,hnLens,hpN,hnN⟩ := actual_strict_arc_midpoint_half_lens_witnesses hX d
  obtain ⟨k,hk,he⟩ := actual_supporting_normal_cross_multiple hX d
  have hpK : 0<k*⟪(qp:Pt),actualDartLensNormal d⟫ := by rwa [he,real_inner_smul_right] at hpN
  have hnK : k*⟪(qn:Pt),actualDartLensNormal d⟫<0 := by rwa [he,real_inner_smul_right] at hnN
  rcases lt_or_gt_of_ne hk with hkneg|hkpos
  · have hpCross : ⟪(qp:Pt),actualDartLensNormal d⟫<0 := by
      rcases mul_pos_iff.mp hpK with H|H
      · exact (lt_asymm hkneg H.1).elim
      · exact H.2
    have hnCross : 0<⟪(qn:Pt),actualDartLensNormal d⟫ := by
      rcases mul_neg_iff.mp hnK with H|H
      · exact (lt_asymm hkneg H.1).elim
      · exact H.2
    exact Or.inl ⟨sideFace_eq_of_mem K.positive _ qp hpRegion
      (actualDartLensStrictNeg_subset_rightRegion hX d ⟨hpLens,hpCross⟩),
      sideFace_eq_of_mem K.negative _ qn hnRegion
      (actualDartLensStrictPos_subset_reverse_rightRegion hX d ⟨hnLens,hnCross⟩)⟩
  · have hpCross : 0<⟪(qp:Pt),actualDartLensNormal d⟫ := by
      rcases mul_pos_iff.mp hpK with H|H
      · exact H.2
      · exact (lt_asymm hkpos H.1).elim
    have hnCross : ⟪(qn:Pt),actualDartLensNormal d⟫<0 := by
      rcases mul_neg_iff.mp hnK with H|H
      · exact H.2
      · exact (lt_asymm hkpos H.1).elim
    exact Or.inr ⟨sideFace_eq_of_mem K.positive _ qp hpRegion
      (actualDartLensStrictPos_subset_reverse_rightRegion hX d ⟨hpLens,hpCross⟩),
      sideFace_eq_of_mem K.negative _ qn hnRegion
      (actualDartLensStrictNeg_subset_rightRegion hX d ⟨hnLens,hnCross⟩)⟩

#print axioms actual_strict_arc_midpoint_strict_lens
#print axioms actual_strict_arc_midpoint_half_lens_witnesses
#print axioms actual_strict_arc_midpoint_labels
end
end Erdos1084.PaperBCompletion
