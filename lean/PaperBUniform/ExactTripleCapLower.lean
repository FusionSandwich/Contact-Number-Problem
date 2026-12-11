import PaperBCompletion.ActualProperTriangleMeasure
import PaperBCompletion.ActualSparseLocalPricesCosine
import Mathlib.Analysis.Real.Pi.Bounds

/-! An inscribed spherical triangle in the three caps of an exact contact
triangle. The new corners are rational linear combinations of the three
original contact rays. Its measured Girard area suffices for the price. -/
namespace Erdos1084.PaperBUniform

open Set MeasureTheory Chain3D Chain3D.PaperB PaperBCompletion
open scoped RealInnerProductSpace

noncomputable section

private def insetCorner (q u : Pt) : Pt :=
  (44/129 : ℝ) • q + (25/129 : ℝ) • u

private def insetCornerDot : ℝ := 32657/33282

private theorem insetCorner_inner (q u v : Pt) (hqq : ⟪q,q⟫ = 6)
    (hqu : ⟪q,u⟫ = 2) (hqv : ⟪q,v⟫ = 2) :
    ⟪insetCorner q u,insetCorner q v⟫ =
      6*(44/129 : ℝ)^2+4*(44/129)*(25/129)+(25/129)^2*⟪u,v⟫ := by
  have huq := (real_inner_comm q u).trans hqu
  simp only [insetCorner,inner_add_left,inner_add_right,real_inner_smul_left,
    real_inner_smul_right,hqq,hqu,hqv,huq]
  ring

private theorem insetCorner_unit (q u : Pt) (hqq : ⟪q,q⟫ = 6) (hqu : ⟪q,u⟫ = 2)
    (huu : ⟪u,u⟫ = 1) : ‖insetCorner q u‖ = 1 := by
  have H := insetCorner_inner q u u hqq hqu hqu
  rw [real_inner_self_eq_norm_sq,huu] at H
  norm_num at H
  rcases H with H | H
  · exact H
  · linarith only [H,norm_nonneg (insetCorner q u)]

private theorem insetCorner_inner_bound (q u v : Pt) (hqv : ⟪q,v⟫ = 2)
    (huv : (1/2 : ℝ) ≤ ⟪u,v⟫) : (0.779 : ℝ) ≤ ⟪insetCorner q u,v⟫ := by
  simp only [insetCorner,inner_add_left,real_inner_smul_left,hqv]
  linarith only [huv]

private theorem insetCorner_angle_floor :
    (1.05265 : ℝ) ≤ triangleCornerAngle insetCornerDot insetCornerDot insetCornerDot := by
  have hcos : (32657/65939 : ℝ) ≤ Real.cos (1.05265 : ℝ) := by
    refine le_trans ?_ (sparse_cos_lower_fourteen 1.05265 (by norm_num))
    norm_num
  have H := Real.arccos_le_arccos hcos
  rw [Real.arccos_cos (by norm_num) (by linarith only [Real.pi_gt_three])] at H
  unfold triangleCornerAngle triangleAngleCos triangleAngleDen
  rw [Real.mul_self_sqrt (by norm_num [insetCornerDot] : (0:ℝ) ≤ 1 - insetCornerDot^2)]
  convert H using 1 <;> norm_num [insetCornerDot]

private theorem insetCorner_independent (a b c : Pt)
    (ha : ⟪a,a⟫ = 1) (hb : ⟪b,b⟫ = 1) (hc : ⟪c,c⟫ = 1)
    (hab : ⟪a,b⟫ = insetCornerDot) (hac : ⟪a,c⟫ = insetCornerDot)
    (hbc : ⟪b,c⟫ = insetCornerDot) : LinearIndependent ℝ ![a,b,c] := by
  apply properSplit_li_of_coeff
  intro A B C h
  have hba := (real_inner_comm a b).trans hab
  have hca := (real_inner_comm a c).trans hac
  have hcb := (real_inner_comm b c).trans hbc
  have hA := congrArg (fun x : Pt => ⟪x,a⟫) h
  have hB := congrArg (fun x : Pt => ⟪x,b⟫) h
  have hC := congrArg (fun x : Pt => ⟪x,c⟫) h
  simp only [inner_add_left,real_inner_smul_left,inner_zero_left,ha,hb,hc,hab,hac,hbc,hba,hca,hcb]
    at hA hB hC
  norm_num [insetCornerDot] at hA hB hC
  exact ⟨by linarith only [hA,hB,hC],by linarith only [hA,hB,hC],by linarith only [hA,hB,hC]⟩

private theorem cap_contains_minor_triangle (a b c u : Pt)
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1)
    (hua : (0.779 : ℝ) ≤ ⟪a,u⟫) (hub : (0.779 : ℝ) ≤ ⟪b,u⟫)
    (huc : (0.779 : ℝ) ≤ ⟪c,u⟫) :
    sphericalMinorTriangle a b c ⊆ unitCap u 0.779 := by
  intro p hp
  obtain ⟨A,B,C,hA,hB,hC,hp'⟩ := hp
  have hsum : 1 ≤ A+B+C := by
    calc
      _ = ‖(p : Pt)‖ := (by simpa only [Metric.mem_sphere,dist_zero_right] using p.property : ‖(p : Pt)‖ = 1).symm
      _ = ‖A • a+B • b+C • c‖ := congrArg norm hp'
      _ ≤ ‖A • a+B • b‖+‖C • c‖ := norm_add_le _ _
      _ ≤ ‖A • a‖+‖B • b‖+‖C • c‖ := add_le_add_left (norm_add_le _ _) _
      _ = _ := by simp [norm_smul,Real.norm_eq_abs,abs_of_nonneg hA,abs_of_nonneg hB,abs_of_nonneg hC,
        ha,hb,hc]
  change (0.779 : ℝ) ≤ ⟪(p : Pt),u⟫
  rw [hp',inner_add_left,inner_add_left,real_inner_smul_left,real_inner_smul_left,real_inner_smul_left]
  have hprod := mul_le_mul_of_nonneg_left hsum (by norm_num : (0:ℝ) ≤ 0.779)
  linarith only [hprod,mul_le_mul_of_nonneg_left hua hA,mul_le_mul_of_nonneg_left hub hB,
    mul_le_mul_of_nonneg_left huc hC]

/-- Each exact contact triangle supplies a measured triple-cap correction
of at least 0.01635 at the intermediate cosine 0.779. -/
theorem exact_triangle_triple_cap_floor (u v w : Pt) (hu : ‖u‖ = 1)
    (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (huv : ⟪u,v⟫ = 1/2) (huw : ⟪u,w⟫ = 1/2) (hvw : ⟪v,w⟫ = 1/2) :
    (0.01635 : ℝ) ≤ solidAngle.real (unitCap u 0.779 ∩ unitCap v 0.779 ∩ unitCap w 0.779) := by
  let q := u+v+w
  let a := insetCorner q u
  let b := insetCorner q v
  let c := insetCorner q w
  have hdiag (x : Pt) (hx : ‖x‖=1) : ⟪x,x⟫ = (1:ℝ) := by rw [real_inner_self_eq_norm_sq,hx,one_pow]
  have huu := hdiag u hu
  have hvv := hdiag v hv
  have hww := hdiag w hw
  have hvu := (real_inner_comm u v).trans huv
  have hwu := (real_inner_comm u w).trans huw
  have hwv := (real_inner_comm v w).trans hvw
  have hqu : ⟪q,u⟫ = 2 := by norm_num [hu,hv,hw,q,inner_add_left,huu,hvu,hwu]
  have hqv : ⟪q,v⟫ = 2 := by norm_num [hu,hv,hw,q,inner_add_left,huv,hvv,hwv]
  have hqw : ⟪q,w⟫ = 2 := by norm_num [hu,hv,hw,q,inner_add_left,huw,hvw,hww]
  have hqq : ⟪q,q⟫ = 6 := by
    calc
      _ = ⟪q,u⟫+⟪q,v⟫+⟪q,w⟫ := by conv_lhs => change ⟪q,u+v+w⟫; rw [inner_add_right,inner_add_right]
      _ = _ := by norm_num [hu,hv,hw,hqu,hqv,hqw]
  have ha : ‖a‖=1 := insetCorner_unit q u hqq hqu huu
  have hb : ‖b‖=1 := insetCorner_unit q v hqq hqv hvv
  have hc : ‖c‖=1 := insetCorner_unit q w hqq hqw hww
  have hab : ⟪a,b⟫ = insetCornerDot := by norm_num [hu,hv,hw,a,b,insetCorner_inner q u v hqq hqu hqv,huv,insetCornerDot]
  have hac : ⟪a,c⟫ = insetCornerDot := by norm_num [hu,hv,hw,a,c,insetCorner_inner q u w hqq hqu hqw,huw,insetCornerDot]
  have hbc : ⟪b,c⟫ = insetCornerDot := by norm_num [hu,hv,hw,b,c,insetCorner_inner q v w hqq hqv hqw,hvw,insetCornerDot]
  have hdot : 0 ≤ insetCornerDot := by norm_num [hu,hv,hw,insetCornerDot]
  have hproper : ActualProperConeTriangle a b c :=
    ⟨ha,hb,hc,insetCorner_independent a b c (hdiag a ha) (hdiag b hb) (hdiag c hc) hab hac hbc,
      hab.symm ▸ hdot,hac.symm ▸ hdot,hbc.symm ▸ hdot⟩
  have hU := cap_contains_minor_triangle a b c u ha hb hc
    (insetCorner_inner_bound q u u hqu (by norm_num [hu,hv,hw,huu]))
    (insetCorner_inner_bound q v u hqu (by norm_num [hu,hv,hw,hvu]))
    (insetCorner_inner_bound q w u hqu (by norm_num [hu,hv,hw,hwu]))
  have hV := cap_contains_minor_triangle a b c v ha hb hc
    (insetCorner_inner_bound q u v hqv (by norm_num [hu,hv,hw,huv]))
    (insetCorner_inner_bound q v v hqv (by norm_num [hu,hv,hw,hvv]))
    (insetCorner_inner_bound q w v hqv (by norm_num [hu,hv,hw,hwv]))
  have hW := cap_contains_minor_triangle a b c w ha hb hc
    (insetCorner_inner_bound q u w hqw (by norm_num [hu,hv,hw,huw]))
    (insetCorner_inner_bound q v w hqw (by norm_num [hu,hv,hw,hvw]))
    (insetCorner_inner_bound q w w hqw (by norm_num [hu,hv,hw,hww]))
  have hsub : sphericalMinorTriangle a b c ⊆ unitCap u 0.779 ∩ unitCap v 0.779 ∩ unitCap w 0.779 :=
    fun p hp => ⟨⟨hU hp,hV hp⟩,hW hp⟩
  refine le_trans ?_ (measureReal_mono hsub)
  rw [actual_proper_triangle_girard hproper,hab,hac,hbc]
  linarith only [insetCorner_angle_floor,Real.pi_lt_d20]

#print axioms exact_triangle_triple_cap_floor

end
end Erdos1084.PaperBUniform
