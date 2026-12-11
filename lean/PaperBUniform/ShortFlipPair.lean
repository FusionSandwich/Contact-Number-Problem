import PaperBCompletion.PairAxisIsometry
import PaperBCompletion.ActualDartRegionInjectiveVertexPlanes

/-! If two rays are short to both ends of a short base, their residual
components perpendicular to the base span have opposite signs. Working in
the frame with the first base ray as axis keeps both planar coordinates
of each tip nonnegative. -/
namespace Erdos1084.PaperBUniform

open Chain3D Chain3D.PaperB PaperBCompletion
open scoped RealInnerProductSpace

noncomputable section

local notation "!₂[" a "," b "," c "]" =>
  (Equiv.symm (WithLp.equiv 2 (Fin 3 → ℝ)) ![a,b,c])

private theorem flip_tip_planar_bound {p s x y t : ℝ}
    (hp₁ : (1/3:ℝ) ≤ p) (hp₂ : p ≤ 1/2)
    (hs : 0 < s) (hsq : s^2 = 1-p^2)
    (hx₁ : (1/3:ℝ) ≤ x) (hx₂ : x ≤ 1/2)
    (hy₁ : (1/3:ℝ) ≤ y) (hy₂ : y ≤ 1/2)
    (hCoord : x*p+t*s = y) :
    0 ≤ t ∧ x^2+t^2 ≤ (3/8:ℝ) := by
  have hp₀ : 0 ≤ p := by linarith only [hp₁]
  have hx₀ : 0 ≤ x := by linarith only [hx₁]
  have hy₀ : 0 ≤ y := by linarith only [hy₁]
  have hxp : x*p ≤ (1/4:ℝ) := by
    have H := mul_le_mul hx₂ hp₂ hp₀ (by norm_num : (0:ℝ) ≤ 1/2)
    linarith only [H]
  have hyp : p*y ≤ (1/4:ℝ) := by
    have H := mul_le_mul hp₂ hy₂ hy₀ (by norm_num : (0:ℝ) ≤ 1/2)
    linarith only [H]
  have ht : 0 ≤ t := by
    by_contra! ht
    linarith only [mul_neg_of_neg_of_pos ht hs,hCoord,hxp,hy₁]
  have hxy : x^2+y^2-2*p*x*y ≤ (1-p)/2 := by
    have H := mul_nonneg (sub_nonneg.mpr hx₂)
      (show 0 ≤ 1/2+x-2*p*y by linarith only [hx₀,hyp])
    have J := mul_nonneg (sub_nonneg.mpr hy₂)
      (show 0 ≤ 1/2+y-p by linarith only [hy₀,hp₂])
    nlinarith only [H,J]
  have hproj : s^2*(x^2+t^2) = x^2+y^2-2*p*x*y := by
    rw [show y = x*p+t*s from hCoord.symm]
    linear_combination x^2*hsq
  have hTop : (1-p)/2 ≤ s^2*(3/8:ℝ) := by
    have H := mul_nonneg (show 0 ≤ 1-p by linarith only [hp₂])
      (show 0 ≤ 3*p-1 by linarith only [hp₁])
    nlinarith only [hsq,H]
  have H : s^2*(x^2+t^2) ≤ s^2*(3/8:ℝ) := hproj.le.trans (hxy.trans hTop)
  exact ⟨ht,(mul_le_mul_iff_of_pos_left (sq_pos_of_pos hs)).mp H⟩

private theorem short_base_coordinates {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (a b : ContactStarVertex X o) (hab : (contactShortGraph X o).Adj a b) :
    let p := ⟪contactStarRay a,contactStarRay b⟫
    ∃ (s : ℝ) (w : ContactStarVertex X o → Pt),
      0 < s ∧ s^2 = 1-p^2 ∧
      (∀ z, w z 0 = ⟪contactStarRay a,contactStarRay z⟫) ∧
      (∀ z, w z 0*p+w z 1*s = ⟪contactStarRay b,contactStarRay z⟫) ∧
      (∀ z, (w z 0)^2+(w z 1)^2+(w z 2)^2 = 1) ∧
      ∀ z t, ⟪contactStarRay z,contactStarRay t⟫ =
        w z 0*w t 0+w z 1*w t 1+w z 2*w t 2 := by
  let u := contactStarRay a
  let v := contactStarRay b
  let p := ⟪u,v⟫
  let s := Real.sqrt (1-p^2)
  have hp₁ : (1/3:ℝ) ≤ p := hab.2.le
  have hp₂ : p ≤ 1/2 := contactStarRay_inner_le_half hX _ _ hab.1
  have hs₀ : 0 < 1-p^2 := by
    have H := mul_pos (show 0 < 1-p by linarith only [hp₂])
      (show 0 < 1+p by linarith only [hp₁])
    nlinarith only [H]
  have hs : 0 < s := Real.sqrt_pos.mpr hs₀
  have hsq : s^2 = 1-p^2 := Real.sq_sqrt hs₀.le
  obtain ⟨e,he₀,he₁⟩ := exists_pair_axis_isometry u v (contactStarRay_norm a)
    (contactStarRay_norm b) p (by linarith only [hp₁]) (by linarith only [hp₂]) rfl
  have hU : e.symm u = EuclideanSpace.single 0 1 := by rw [←he₀,e.symm_apply_apply]
  have hV : e.symm v = !₂[p,s,0] := by rw [←he₁,e.symm_apply_apply]
  let w (z : ContactStarVertex X o) := e.symm (contactStarRay z)
  have hXCoord (z : ContactStarVertex X o) : w z 0 = ⟪u,contactStarRay z⟫ := by
    have H := e.symm.inner_map_map (contactStarRay z) u
    rw [hU,EuclideanSpace.inner_single_right,real_inner_comm u (contactStarRay z)] at H
    simpa only [w,mul_one,one_mul,conj_trivial] using H
  have hYCoord (z : ContactStarVertex X o) : w z 0*p+w z 1*s = ⟪v,contactStarRay z⟫ := by
    have H := e.symm.inner_map_map (contactStarRay z) v
    rw [hV,rightTransport_inner_coords,real_inner_comm v (contactStarRay z)] at H
    change w z 0*p+w z 1*s+w z 2*0 = _ at H
    simpa only [mul_zero,add_zero] using H
  have hRadius (z : ContactStarVertex X o) : (w z 0)^2+(w z 1)^2+(w z 2)^2 = 1 := by
    have H := EuclideanSpace.real_norm_sq_eq (w z)
    rw [show ‖w z‖ = 1 from (e.symm.norm_map _).trans (contactStarRay_norm z),one_pow] at H
    simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero] at H
    change 1 = (w z 0)^2+((w z 1)^2+(w z 2)^2) at H
    linarith only [H]
  refine ⟨s,w,hs,hsq,hXCoord,hYCoord,hRadius,?_⟩
  intro z t
  rw [←e.symm.inner_map_map,rightTransport_inner_coords]

/-- The flip-pair dot is at most `-1/4` for any four actual rays with
the required five short edges. -/
theorem short_flip_pair_dot_le {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (a b c f : ContactStarVertex X o)
    (hab : (contactShortGraph X o).Adj a b)
    (hac : (contactShortGraph X o).Adj a c)
    (hbc : (contactShortGraph X o).Adj b c)
    (haf : (contactShortGraph X o).Adj a f)
    (hbf : (contactShortGraph X o).Adj b f)
    (hcf : c ≠ f) :
    ⟪contactStarRay c,contactStarRay f⟫ ≤ -(1/4:ℝ) := by
  let p := ⟪contactStarRay a,contactStarRay b⟫
  have hp₁ : (1/3:ℝ) ≤ p := hab.2.le
  have hp₂ : p ≤ 1/2 := contactStarRay_inner_le_half hX _ _ hab.1
  obtain ⟨s,w,hs,hsq,hXCoord,hYCoord,hRadius,hInner⟩ := short_base_coordinates hX a b hab
  have hTip (z : ContactStarVertex X o)
      (haz : (contactShortGraph X o).Adj a z) (hbz : (contactShortGraph X o).Adj b z) :
      0 ≤ w z 0 ∧ 0 ≤ w z 1 ∧ (w z 0)^2+(w z 1)^2 ≤ (3/8:ℝ) := by
    have hx₁ : (1/3:ℝ) ≤ w z 0 := by rw [hXCoord]; exact haz.2.le
    have hx₂ : w z 0 ≤ (1/2:ℝ) := by rw [hXCoord]; exact contactStarRay_inner_le_half hX _ _ haz.1
    exact ⟨by linarith only [hx₁],flip_tip_planar_bound hp₁ hp₂ hs hsq hx₁ hx₂
      hbz.2.le (contactStarRay_inner_le_half hX _ _ hbz.1) (hYCoord z)⟩
  have hC := hTip c hac hbc
  have hF := hTip f haf hbf
  have hNormal (z : ContactStarVertex X o) (hz : (w z 0)^2+(w z 1)^2 ≤ (3/8:ℝ)) :
      (5/8:ℝ) ≤ (w z 2)^2 := by linarith only [hz,hRadius z]
  have hAbs : (5/8:ℝ) ≤ |w c 2*w f 2| := by
    rw [←Real.sqrt_sq_eq_abs]
    apply Real.le_sqrt_of_sq_le
    rw [mul_pow]
    exact (show (5/8:ℝ)^2 = (5/8)*(5/8) by ring).le.trans
      (mul_le_mul (hNormal c hC.2.2) (hNormal f hF.2.2) (by norm_num) (sq_nonneg _))
  have hDot := hInner c f
  have hNeg : w c 2*w f 2 < 0 := by
    by_contra! h
    rw [abs_of_nonneg h] at hAbs
    have H := contactStarRay_inner_le_half hX c f hcf
    linarith only [hAbs,hDot,H,mul_nonneg hC.1 hF.1,mul_nonneg hC.2.1 hF.2.1]
  rw [abs_of_neg hNeg] at hAbs
  nlinarith only [hDot,hAbs,hC.2.2,hF.2.2,sq_nonneg (w c 0-w f 0),sq_nonneg (w c 1-w f 1)]

private theorem mixed_projection_le_quarter {p s x y x' y' proj : ℝ}
    (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1/2) (hs : 0 < s)
    (hx : (1/3:ℝ) ≤ x ∧ x ≤ 1/2) (hx' : (1/3:ℝ) ≤ x' ∧ x' ≤ 1/2)
    (hy : y ≤ 0) (hy' : (1/3:ℝ) ≤ y')
    (hProj : s^2*proj = s^2*x*x'+(y-p*x)*(y'-p*x')) :
    proj ≤ (1/4:ℝ) := by
  have hx₀ : 0 ≤ x := by linarith only [hx.1]
  have hx₀' : 0 ≤ x' := by linarith only [hx'.1]
  have hProd := mul_le_mul hx.2 hx'.2 hx₀' (by norm_num : (0:ℝ) ≤ 1/2)
  have hpX := mul_le_mul hp₁ hx'.2 hx₀' (by norm_num : (0:ℝ) ≤ 1/2)
  have hErr := mul_nonpos_of_nonpos_of_nonneg
    (show y-p*x ≤ 0 by linarith only [hy,mul_nonneg hp₀ hx₀])
    (show 0 ≤ y'-p*x' by linarith only [hy',hpX])
  apply (mul_le_mul_iff_of_pos_left (sq_pos_of_pos hs)).mp
  have H := mul_le_mul_of_nonneg_left hProd (sq_nonneg s)
  linarith only [H,hErr,hProj]

/-- Attach one ray to each opposite tip of a short flip. When each new
ray is short to the corresponding base end and has nonpositive dot with
the other base end, the two new rays have nonpositive dot. -/
theorem short_flip_attached_pair_dot_le_zero {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (a b c f z t : ContactStarVertex X o)
    (hab : (contactShortGraph X o).Adj a b)
    (hac : (contactShortGraph X o).Adj a c) (hbc : (contactShortGraph X o).Adj b c)
    (haf : (contactShortGraph X o).Adj a f) (hbf : (contactShortGraph X o).Adj b f)
    (hcf : c ≠ f)
    (haz : (contactShortGraph X o).Adj a z) (hbt : (contactShortGraph X o).Adj b t)
    (hcz : (contactShortGraph X o).Adj c z) (hft : (contactShortGraph X o).Adj f t)
    (hbz : ⟪contactStarRay b,contactStarRay z⟫ ≤ 0)
    (hat : ⟪contactStarRay a,contactStarRay t⟫ ≤ 0) :
    ⟪contactStarRay z,contactStarRay t⟫ ≤ 0 := by
  let p := ⟪contactStarRay a,contactStarRay b⟫
  let A (q : ContactStarVertex X o) := ⟪contactStarRay a,contactStarRay q⟫
  let B (q : ContactStarVertex X o) := ⟪contactStarRay b,contactStarRay q⟫
  have hp₀ : 0 ≤ p := (by norm_num : (0:ℝ) ≤ 1/3).trans hab.2.le
  have hp₁ : p ≤ 1/2 := contactStarRay_inner_le_half hX _ _ hab.1
  obtain ⟨s,w,hs,hsq,hA,hB,_,hInner⟩ := short_base_coordinates hX a b hab
  let P (q r : ContactStarVertex X o) := w q 0*w r 0+w q 1*w r 1
  let N (q r : ContactStarVertex X o) := w q 2*w r 2
  have hDot (q r : ContactStarVertex X o) :
      ⟪contactStarRay q,contactStarRay r⟫ = P q r+N q r := hInner q r
  have projA (q r : ContactStarVertex X o) :
      s^2*P q r = s^2*A q*A r+(B q-p*A q)*(B r-p*A r) := by
    change _ = s^2*⟪contactStarRay a,contactStarRay q⟫*⟪contactStarRay a,contactStarRay r⟫ +
      (⟪contactStarRay b,contactStarRay q⟫-p*⟪contactStarRay a,contactStarRay q⟫) *
      (⟪contactStarRay b,contactStarRay r⟫-p*⟪contactStarRay a,contactStarRay r⟫)
    rw [←hA q,←hA r,←hB q,←hB r]
    unfold P
    ring
  have projNum (q r : ContactStarVertex X o) :
      s^2*P q r = A q*A r+B q*B r-p*(A q*B r+B q*A r) := by
    linear_combination projA q r + (A q*A r)*hsq
  have projB (q r : ContactStarVertex X o) :
      s^2*P q r = s^2*B q*B r+(A q-p*B q)*(A r-p*B r) := by
    linear_combination projNum q r - (B q*B r)*hsq
  have hShort (q r : ContactStarVertex X o) (h : (contactShortGraph X o).Adj q r) :
      (1/3:ℝ) ≤ ⟪contactStarRay q,contactStarRay r⟫ ∧ ⟪contactStarRay q,contactStarRay r⟫ ≤ 1/2 :=
    ⟨h.2.le,contactStarRay_inner_le_half hX _ _ h.1⟩
  have hPzc := mixed_projection_le_quarter hp₀ hp₁ hs (hShort a z haz) (hShort a c hac)
    hbz (hShort b c hbc).1 (projA z c)
  have hPtf := mixed_projection_le_quarter hp₀ hp₁ hs (hShort b t hbt) (hShort b f hbf)
    hat (hShort a f haf).1 (projB t f)
  have hZ : 0 < N z c := by
    have H := hcz.symm.2
    linarith only [hPzc,hDot z c,H]
  have hT : 0 < N t f := by
    have H := hft.symm.2
    linarith only [hPtf,hDot t f,H]
  have hPlanarNonneg (q : ContactStarVertex X o)
      (haq : (contactShortGraph X o).Adj a q) (hbq : (contactShortGraph X o).Adj b q) :
      0 ≤ w q 0 ∧ 0 ≤ w q 1 :=
    ⟨by rw [hA]; linarith only [haq.2],
      (flip_tip_planar_bound hab.2.le hp₁ hs hsq
        (by rw [hA]; exact (hShort a q haq).1) (by rw [hA]; exact (hShort a q haq).2)
        (hShort b q hbq).1 (hShort b q hbq).2 (hB q)).1⟩
  have hC := hPlanarNonneg c hac hbc
  have hF := hPlanarNonneg f haf hbf
  have hPcf : 0 ≤ P c f := add_nonneg (mul_nonneg hC.1 hF.1) (mul_nonneg hC.2 hF.2)
  have hNcf : N c f ≤ 0 := by
    linarith only [hPcf,hDot c f,short_flip_pair_dot_le hX a b c f hab hac hbc haf hbf hcf]
  have hNzt : N z t ≤ 0 := by
    by_contra! h
    have hp' := mul_pos (mul_pos hZ hT) h
    have hn := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (N z t)) hNcf
    have H : N z c*N t f*N z t = (N z t)^2*N c f := by unfold N; ring
    linarith only [hp',hn,H]
  have hPzt : P z t ≤ 0 := by
    have ha₀ : 0 ≤ A z := (by norm_num : (0:ℝ) ≤ 1/3).trans haz.2.le
    have hb₀ : 0 ≤ B t := (by norm_num : (0:ℝ) ≤ 1/3).trans hbt.2.le
    have H₀ : A z*A t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ha₀ hat
    have H₁ : B z*B t ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hbz hb₀
    have H₂ : 0 ≤ p*(A z*B t+B z*A t) := mul_nonneg hp₀
      (add_nonneg (mul_nonneg ha₀ hb₀) (mul_nonneg_of_nonpos_of_nonpos hbz hat))
    apply (mul_le_mul_iff_of_pos_left (sq_pos_of_pos hs)).mp
    rw [mul_zero]
    linarith only [H₀,H₁,H₂,projNum z t]
  linarith only [hDot z t,hPzt,hNzt]

#print axioms short_flip_pair_dot_le
#print axioms short_flip_attached_pair_dot_le_zero

end
end Erdos1084.PaperBUniform
