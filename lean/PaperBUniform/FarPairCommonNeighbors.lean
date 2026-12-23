import PaperBCompletion.PairAxisIsometry
import PaperBCompletion.ActualDartRegionInjectiveVertexPlanes

/-! Three original short neighbours of a far pair are impossible.
Project away the normalized difference axis of the endpoints. On one
side of the endpoint plane, the ratio of the sum coordinates alone
gives the needed lower bound for the planar dot. -/
namespace Erdos1084.PaperBUniform

open Chain3D Chain3D.PaperB PaperBCompletion
open scoped RealInnerProductSpace

noncomputable section

local notation "!₂[" a "," b "," c "]" =>
  (Equiv.symm (WithLp.equiv 2 (Fin 3 → ℝ)) ![a,b,c])

private theorem planar_dot_of_order {x X z Z : ℝ}
    (hX : 0 < X) (hZ : 0 ≤ Z) (hRatio : (2/3:ℝ)*X ≤ x)
    (hOrder : x*Z ≤ X*z) :
    (2/3:ℝ)*(X^2+Z^2) ≤ x*X+z*Z := by
  have hOrder' := mul_le_mul_of_nonneg_right hOrder hZ
  have hBase : x*(X^2+Z^2) ≤ X*(x*X+z*Z) := by nlinarith only [hOrder']
  have hScaled := mul_le_mul_of_nonneg_right hRatio (add_nonneg (sq_nonneg X) (sq_nonneg Z))
  apply (mul_le_mul_iff_of_pos_left hX).mp
  linarith only [hBase,hScaled]

private theorem same_side_far_neighbours_dot {x y z X Y Z : ℝ}
    (hx : 0 < x) (hX : 0 < X) (hr₁ : (2/3:ℝ)*X ≤ x) (hr₂ : (2/3:ℝ)*x ≤ X)
    (hy : |y| ≤ (1/9:ℝ)) (hY : |Y| ≤ (1/9:ℝ))
    (hn : x^2+y^2+z^2 = 1) (hN : X^2+Y^2+Z^2 = 1)
    (hSame : 0 ≤ z*Z) :
    (1/2:ℝ) < x*X+y*Y+z*Z := by
  have hyy : y^2 ≤ (1/9:ℝ)^2 := by
    rw [←sq_abs y]
    exact pow_le_pow_left₀ (abs_nonneg y) hy 2
  have hYY : Y^2 ≤ (1/9:ℝ)^2 := by
    rw [←sq_abs Y]
    exact pow_le_pow_left₀ (abs_nonneg Y) hY 2
  have hDiff : -(1/81:ℝ) ≤ y*Y := by
    have H := mul_le_mul hy hY (abs_nonneg Y) (by norm_num : (0:ℝ) ≤ 1/9)
    rw [←abs_mul] at H
    exact (abs_le.mp (show |y*Y| ≤ (1/81:ℝ) by linarith only [H])).1
  have hProd : |z| * |Z| = z*Z := by rw [←abs_mul,abs_of_nonneg hSame]
  rcases le_total (x*|Z|) (X*|z|) with h | h
  · have H := planar_dot_of_order hX (abs_nonneg Z) hr₁ h
    rw [sq_abs,hProd] at H
    linarith only [H,hYY,hN,hDiff]
  · have H := planar_dot_of_order hx (abs_nonneg z) hr₂ h
    rw [sq_abs,mul_comm (|Z|) (|z|),hProd] at H
    linarith only [H,hyy,hn,hDiff]

/-- At dot at most `-1/4`, two original contact rays cannot have three
distinct common short neighbours. -/
theorem far_pair_no_three_common_short_neighbours {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (a b c d f : ContactStarVertex X o)
    (hab : ⟪contactStarRay a,contactStarRay b⟫ ≤ -(1/4:ℝ))
    (hac : (contactShortGraph X o).Adj a c) (hbc : (contactShortGraph X o).Adj b c)
    (had : (contactShortGraph X o).Adj a d) (hbd : (contactShortGraph X o).Adj b d)
    (haf : (contactShortGraph X o).Adj a f) (hbf : (contactShortGraph X o).Adj b f)
    (hcd : c ≠ d) (hcf : c ≠ f) (hdf : d ≠ f) : False := by
  let u := contactStarRay a
  let v := contactStarRay b
  let l := ‖u+v‖
  let m := ‖u-v‖
  have hu : ‖u‖ = 1 := contactStarRay_norm a
  have hv : ‖v‖ = 1 := contactStarRay_norm b
  have hM2 : m^2 ≥ (5/2:ℝ) := by
    have H := norm_sub_sq_real u v
    rw [hu,hv] at H
    change ‖u-v‖^2 ≥ (5/2:ℝ)
    change ⟪u,v⟫ ≤ -(1/4:ℝ) at hab
    linarith only [H,hab]
  have hm : (3/2:ℝ) ≤ m := by
    by_contra! h
    have H := pow_lt_pow_left₀ h (show 0 ≤ m from norm_nonneg _) two_ne_zero
    linarith only [H,hM2]
  have hm₀ : 0 < m := by linarith only [hm]
  have hSumInner : ⟪u+v,contactStarRay c⟫ = ⟪u,contactStarRay c⟫ + ⟪v,contactStarRay c⟫ :=
    inner_add_left _ _ _
  have hl : 0 < l := by
    by_contra! h
    have hzero : l = 0 := le_antisymm h (norm_nonneg _)
    have hUV : u+v = 0 := norm_eq_zero.mp hzero
    rw [hUV,inner_zero_left] at hSumInner
    exact (not_le_of_gt (show 0 < ⟪u,contactStarRay c⟫ + ⟪v,contactStarRay c⟫ from
      add_pos ((by norm_num : (0:ℝ) < 1/3).trans hac.2)
        ((by norm_num : (0:ℝ) < 1/3).trans hbc.2))) hSumInner.symm.le
  let U := l⁻¹ • (u+v)
  let V := m⁻¹ • (u-v)
  have hU : ‖U‖ = 1 := by
    change ‖l⁻¹ • (u+v)‖ = 1
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hl)]
    exact inv_mul_cancel₀ hl.ne'
  have hV : ‖V‖ = 1 := by
    change ‖m⁻¹ • (u-v)‖ = 1
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hm₀)]
    exact inv_mul_cancel₀ hm₀.ne'
  have hUV : ⟪U,V⟫ = 0 := by
    change ⟪l⁻¹ • (u+v),m⁻¹ • (u-v)⟫ = 0
    rw [real_inner_smul_left,real_inner_smul_right]
    have H : ⟪u+v,u-v⟫ = 0 := by
      simp only [inner_add_left,inner_sub_right,real_inner_self_eq_norm_sq,hu,hv]
      rw [real_inner_comm v u]
      ring
    simp only [H,mul_zero]
  obtain ⟨e,heU,heV⟩ := exists_pair_axis_isometry U V hU hV 0 (by norm_num) (by norm_num) hUV
  have heV' : e (EuclideanSpace.single 1 1) = V := by
    have H : (!₂[0,Real.sqrt (1-(0:ℝ)^2),0] : Pt) = EuclideanSpace.single 1 1 := by
      ext i
      fin_cases i <;> norm_num [PiLp.single_apply]
    rwa [←H]
  have hEU : e.symm U = EuclideanSpace.single 0 1 := by rw [←heU,e.symm_apply_apply]
  have hEV : e.symm V = EuclideanSpace.single 1 1 := by rw [←heV',e.symm_apply_apply]
  let w (q : ContactStarVertex X o) := e.symm (contactStarRay q)
  have hXCoord (q : ContactStarVertex X o) :
      l*w q 0 = ⟪u,contactStarRay q⟫+⟪v,contactStarRay q⟫ := by
    have H := e.symm.inner_map_map (contactStarRay q) U
    rw [hEU,EuclideanSpace.inner_single_right,real_inner_comm U (contactStarRay q)] at H
    have h : w q 0 = l⁻¹*(⟪u,contactStarRay q⟫+⟪v,contactStarRay q⟫) := by
      simpa only [w,U,mul_one,one_mul,conj_trivial,real_inner_smul_left,inner_add_left] using H
    rw [h,←mul_assoc,mul_inv_cancel₀ hl.ne',one_mul]
  have hYCoord (q : ContactStarVertex X o) :
      m*w q 1 = ⟪u,contactStarRay q⟫-⟪v,contactStarRay q⟫ := by
    have H := e.symm.inner_map_map (contactStarRay q) V
    rw [hEV,EuclideanSpace.inner_single_right,real_inner_comm V (contactStarRay q)] at H
    have h : w q 1 = m⁻¹*(⟪u,contactStarRay q⟫-⟪v,contactStarRay q⟫) := by
      simpa only [w,V,mul_one,one_mul,conj_trivial,real_inner_smul_left,inner_sub_left] using H
    rw [h,←mul_assoc,mul_inv_cancel₀ hm₀.ne',one_mul]
  have hRad (q : ContactStarVertex X o) : (w q 0)^2+(w q 1)^2+(w q 2)^2 = 1 := by
    have H := EuclideanSpace.real_norm_sq_eq (w q)
    rw [show ‖w q‖ = 1 from (e.symm.norm_map _).trans (contactStarRay_norm q),one_pow] at H
    simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero] at H
    change 1 = (w q 0)^2+((w q 1)^2+(w q 2)^2) at H
    linarith only [H]
  have hBand (q : ContactStarVertex X o)
      (ha : (contactShortGraph X o).Adj a q) (hb : (contactShortGraph X o).Adj b q) :
      0 < w q 0 ∧ (2/3:ℝ) ≤ l*w q 0 ∧ l*w q 0 ≤ 1 ∧ |w q 1| ≤ (1/9:ℝ) := by
    have ha₀ : (1/3:ℝ) < ⟪u,contactStarRay q⟫ := ha.2
    have hb₀ : (1/3:ℝ) < ⟪v,contactStarRay q⟫ := hb.2
    have ha₁ : ⟪u,contactStarRay q⟫ ≤ (1/2:ℝ) := contactStarRay_inner_le_half hX _ _ ha.1
    have hb₁ : ⟪v,contactStarRay q⟫ ≤ (1/2:ℝ) := contactStarRay_inner_le_half hX _ _ hb.1
    have hlow : (2/3:ℝ) ≤ l*w q 0 := by linarith only [hXCoord q,ha₀,hb₀]
    have hhigh : l*w q 0 ≤ 1 := by linarith only [hXCoord q,ha₁,hb₁]
    have hpos : 0 < w q 0 := by
      apply (mul_lt_mul_iff_of_pos_left hl).mp
      rw [mul_zero]
      linarith only [hlow]
    have hAbs : |m*w q 1| ≤ (1/6:ℝ) := by
      rw [hYCoord q]
      exact abs_le.mpr ⟨by linarith only [ha₀,hb₁],by linarith only [ha₁,hb₀]⟩
    rw [abs_mul,abs_of_pos hm₀] at hAbs
    have H := mul_le_mul_of_nonneg_right hm (abs_nonneg (w q 1))
    exact ⟨hpos,hlow,hhigh,by linarith only [hAbs,H]⟩
  have hOpp (q r : ContactStarVertex X o) (hne : q ≠ r)
      (haq : (contactShortGraph X o).Adj a q) (hbq : (contactShortGraph X o).Adj b q)
      (har : (contactShortGraph X o).Adj a r) (hbr : (contactShortGraph X o).Adj b r) :
      w q 2*w r 2 < 0 := by
    have hq := hBand q haq hbq
    have hr := hBand r har hbr
    have ratio (x y : ℝ) (hx : (2/3:ℝ) ≤ l*x) (hy : l*y ≤ 1) :
        (2/3:ℝ)*y ≤ x := by
      apply (mul_le_mul_iff_of_pos_left hl).mp
      linarith only [hx,hy]
    by_contra! hSame
    have H := same_side_far_neighbours_dot hq.1 hr.1
      (ratio _ _ hq.2.1 hr.2.2.1) (ratio _ _ hr.2.1 hq.2.2.1)
      hq.2.2.2 hr.2.2.2 (hRad q) (hRad r) hSame
    have hDot : ⟪contactStarRay q,contactStarRay r⟫ = w q 0*w r 0+w q 1*w r 1+w q 2*w r 2 := by
      rw [←e.symm.inner_map_map,rightTransport_inner_coords]
    have hSep := contactStarRay_inner_le_half hX q r hne
    rw [hDot] at hSep
    exact (not_le_of_gt H) hSep
  have hCD := hOpp c d hcd hac hbc had hbd
  have hCF := hOpp c f hcf hac hbc haf hbf
  have hDF := hOpp d f hdf had hbd haf hbf
  have H := mul_pos_of_neg_of_neg hCD hCF
  have J := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (w c 2)) hDF.le
  have hSame : (w c 2*w d 2)*(w c 2*w f 2) = (w c 2)^2*(w d 2*w f 2) := by ring
  linarith only [H,J,hSame]

#print axioms far_pair_no_three_common_short_neighbours

end
end Erdos1084.PaperBUniform
