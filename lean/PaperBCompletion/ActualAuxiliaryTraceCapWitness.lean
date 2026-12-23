import PaperBCompletion.ActualAuxiliaryTraceCapCone

/-! Actual nonempty strict halfcaps, including arbitrarily small caps. -/
namespace Erdos1084.PaperBCompletion
open Set Erdos1084.Chain3D Erdos1084.Chain3D.PaperB Classical
open scoped RealInnerProductSpace
noncomputable section

theorem auxiliaryCapStrictPos_nonempty (a n : Pt) (ha : ‖a‖=1) (hn : n≠0)
    (hna : ⟪n,a⟫=0) (c : ℝ) (hc0 : 0<c) (hc1 : c<1) :
    (auxiliaryCapStrictPos a n c).Nonempty := by
  let δ : ℝ := (1-c)/(‖n‖+1)
  have hden : 0<‖n‖+1 := by linarith [norm_nonneg n]
  have hδ : 0<δ := div_pos (sub_pos.mpr hc1) hden
  have hδeq : δ*(‖n‖+1)=1-c := by dsimp only [δ];exact div_mul_cancel₀ _ hden.ne'
  have hδn : δ*‖n‖<1-c := by nlinarith only [hδeq,hδ]
  let y := a+δ • n
  have hya : ⟪y,a⟫=1 := by
    dsimp only [y]
    rw [inner_add_left,real_inner_smul_left,hna,real_inner_self_eq_norm_sq,ha]
    ring
  have hy0 : y≠0 := by intro H;rw [H,inner_zero_left] at hya;norm_num at hya
  have hyN : 0<‖y‖ := norm_pos_iff.mpr hy0
  have hyBound : ‖y‖≤1+δ*‖n‖ := by
    simpa only [y,norm_smul,Real.norm_eq_abs,abs_of_pos hδ,ha] using norm_add_le a (δ • n)
  have hcY : c*‖y‖<1 := by
    have H := mul_le_mul_of_nonneg_left hyBound hc0.le
    have H2 := mul_lt_mul_of_pos_left hδn hc0
    nlinarith only [H,H2,sq_pos_of_pos (sub_pos.mpr hc1)]
  let q : UnitDirections := ⟨rayPoint y,by simpa only [Metric.mem_sphere,dist_zero_right] using (rayPoint_norm_one y hyN)⟩
  refine ⟨q,?_,?_⟩
  · change c≤⟪‖y‖⁻¹ • y,a⟫
    rw [real_inner_smul_left,hya,mul_one]
    have H := (le_div_iff₀ hyN).mpr hcY.le
    simpa only [one_div] using H
  · change 0<⟪‖y‖⁻¹ • y,n⟫
    rw [real_inner_smul_left]
    apply mul_pos (inv_pos.mpr hyN)
    have han : ⟪a,n⟫=0 := by rwa [real_inner_comm]
    dsimp only [y]
    rw [inner_add_left,real_inner_smul_left,han,zero_add,real_inner_self_eq_norm_sq]
    exact mul_pos hδ (sq_pos_of_pos (norm_pos_iff.mpr hn))

theorem auxiliaryCapStrictNeg_nonempty (a n : Pt) (ha : ‖a‖=1) (hn : n≠0)
    (hna : ⟪n,a⟫=0) (c : ℝ) (hc0 : 0<c) (hc1 : c<1) :
    (auxiliaryCapStrictNeg a n c).Nonempty := by
  rw [auxiliaryCapStrictNeg_eq]
  exact auxiliaryCapStrictPos_nonempty a (-n) ha (neg_ne_zero.mpr hn)
    (by rw [inner_neg_left,hna,neg_zero]) c hc0 hc1

#print axioms auxiliaryCapStrictPos_nonempty
#print axioms auxiliaryCapStrictNeg_nonempty
end
end Erdos1084.PaperBCompletion
