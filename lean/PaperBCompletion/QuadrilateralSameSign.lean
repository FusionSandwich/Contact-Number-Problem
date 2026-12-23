import PaperBCompletion.QuadrilateralAreaFlip

/-!
# Same-sign canonical tips have a uniform actual inner-product gap

The rational lower bound excludes same-side registration for actual legal
four-ray data whose other diagonal has product at most one third.
-/

namespace Erdos1084.PaperBCompletion

open scoped RealInnerProductSpace

theorem long_gram_first_to_half (x y z : ℝ)
    (hx0 : (1/3 : ℝ)≤x) (hx1 : x≤1/2)
    (hy0 : (1/3 : ℝ)≤y) (hy1 : y≤1/2) (hz : z≤1/3) :
    quadGram (1/2) y z≤quadGram x y z := by
  have hm := mul_le_mul_of_nonneg_left hz (show 0≤y by linarith)
  have hp := mul_nonneg (show 0≤(1/2 : ℝ)-x by linarith)
    (show 0≤(1/2 : ℝ)+x-2*y*z by nlinarith only [hm,hx0,hy1])
  have hid : quadGram x y z-quadGram (1/2) y z =
      ((1/2 : ℝ)-x)*((1/2 : ℝ)+x-2*y*z) := by unfold quadGram; ring
  linarith only [hp,hid]

theorem long_gram_lower (x y z : ℝ)
    (hx0 : (1/3 : ℝ)≤x) (hx1 : x≤1/2)
    (hy0 : (1/3 : ℝ)≤y) (hy1 : y≤1/2) (hz : z≤1/3) :
    (1-z)*(z+1/2)≤quadGram x y z := by
  have h1 := long_gram_first_to_half x y z hx0 hx1 hy0 hy1 hz
  have h2 := long_gram_first_to_half y (1/2) z hy0 hy1 (by norm_num) (by norm_num) hz
  have hs : quadGram y (1/2) z=quadGram (1/2) y z := by unfold quadGram; ring
  rw [hs] at h2
  have he : quadGram (1/2) (1/2) z=(1-z)*(z+1/2) := by unfold quadGram; ring
  rw [he] at h2
  exact h2.trans h1

theorem sqrt_product_lower (G H r : ℝ) (hr : 0≤r) (hG : r≤G) (hH : r≤H) :
    r≤Real.sqrt G*Real.sqrt H := by
  have hp := mul_le_mul (Real.sqrt_le_sqrt hG) (Real.sqrt_le_sqrt hH)
    (Real.sqrt_nonneg r) (Real.sqrt_nonneg G)
  have hs : Real.sqrt r*Real.sqrt r=r := by nlinarith [Real.sq_sqrt hr]
  rw [hs] at hp
  exact hp

set_option maxHeartbeats 1200000 in
/-- Same-sign actual canonical tips always have inner product at least
4/9, strictly above the admissible long-diagonal threshold 1/3. -/
theorem canonical_same_sign_inner_ge (x y u v z : ℝ)
    (hx0 : (1/3 : ℝ)≤x) (hx1 : x≤1/2)
    (hy0 : (1/3 : ℝ)≤y) (hy1 : y≤1/2)
    (hu0 : (1/3 : ℝ)≤u) (hu1 : u≤1/2)
    (hv0 : (1/3 : ℝ)≤v) (hv1 : v≤1/2)
    (hz0 : -1<z) (hz1 : z≤1/3) :
    (4/9 : ℝ)≤⟪quadTip x y 1 z,quadTip u v 1 z⟫ := by
  have hzlt : z<1 := by linarith only [hz1]
  let w := quadDen z
  let C := (y-x*z)/w
  let D := (v-u*z)/w
  let S := Real.sqrt (quadGram x y z)/w
  let T := Real.sqrt (quadGram u v z)/w
  let k := ⟪quadTip x y 1 z,quadTip u v 1 z⟫
  change (4/9 : ℝ)≤k
  have hw : 0<w := quadDen_pos z hz0 hzlt
  have hwne : w≠0 := ne_of_gt hw
  have hw2 : w^2=1-z^2 := quadDen_sq z hz0 hzlt
  have hzpos : 0<1+z := by linarith only [hz0]
  have hC : 0≤C := le_of_lt (div_pos (quad_edge_numerator_pos x y z hx0 hx1 hy0 hz1) hw)
  have hD : 0≤D := le_of_lt (div_pos (quad_edge_numerator_pos u v z hu0 hu1 hv0 hz1) hw)
  have hS : 0≤S := div_nonneg (Real.sqrt_nonneg _) (le_of_lt hw)
  have hT : 0≤T := div_nonneg (Real.sqrt_nonneg _) (le_of_lt hw)
  have hSTeq : S*T=(Real.sqrt (quadGram x y z)*Real.sqrt (quadGram u v z))/w^2 := by
    dsimp only [S,T]
    rw [div_mul_div_comm,pow_two]
  have hxu : (1/9 : ℝ)≤x*u := by
    have hh := mul_le_mul hx0 hu0 (by norm_num : (0 : ℝ)≤1/3) (show 0≤x by linarith)
    nlinarith only [hh]
  have hk : k=x*u+C*D+S*T := by
    dsimp only [k,quadTip]
    simp only [one_mul]
    rw [quadCoord_inner]
  have hG := long_gram_lower x y z hx0 hx1 hy0 hy1 hz1
  have hH := long_gram_lower u v z hu0 hu1 hv0 hv1 hz1
  by_cases hneg : z≤0
  · have hClo : ((1-z)/3)/w≤C := by
      apply div_le_div_of_nonneg_right _ (le_of_lt hw)
      have hh := mul_nonneg (show 0≤x-(1/3 : ℝ) by linarith only [hx0])
        (show 0≤-z by linarith only [hneg])
      nlinarith only [hh,hy0]
    have hDlo : ((1-z)/3)/w≤D := by
      apply div_le_div_of_nonneg_right _ (le_of_lt hw)
      have hh := mul_nonneg (show 0≤u-(1/3 : ℝ) by linarith only [hu0])
        (show 0≤-z by linarith only [hneg])
      nlinarith only [hh,hv0]
    have hL : 0≤((1-z)/3)/w := div_nonneg (by linarith only [hz1]) (le_of_lt hw)
    have hCD := mul_le_mul hClo hDlo hL hC
    have hLsq : (((1-z)/3)/w)^2=(1-z)/(9*(1+z)) := by
      field_simp [hwne,ne_of_gt hzpos]
      rw [hw2]
      ring
    have hsplit : (1/9 : ℝ)+(1-z)/(9*(1+z))+S*T≤k := by
      rw [← hLsq,hk]
      nlinarith only [hxu,hCD]
    have hcombine : (1/9 : ℝ)+(1-z)/(9*(1+z))=2/(9*(1+z)) := by
      field_simp [ne_of_gt hzpos]
      ring
    by_cases hfar : z≤-(1/2 : ℝ)
    · have hb : (4/9 : ℝ)≤2/(9*(1+z)) := by
        apply (le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ)<9) hzpos)).2
        nlinarith only [hfar]
      have hbase : 2/(9*(1+z))≤k := by
        rw [← hcombine]
        have hp := mul_nonneg hS hT
        linarith only [hsplit,hp]
      exact hb.trans hbase
    · have hzlow : -(1/2 : ℝ)≤z := le_of_lt (lt_of_not_ge hfar)
      have hg0 : 0≤(1-z)*(z+1/2) :=
        mul_nonneg (by linarith only [hz1]) (by linarith only [hzlow])
      have hp := sqrt_product_lower (quadGram x y z) (quadGram u v z)
        ((1-z)*(z+1/2)) hg0 hG hH
      have hdiv := div_le_div_of_nonneg_right hp (sq_nonneg w)
      have he : ((1-z)*(z+1/2))/w^2=(z+1/2)/(1+z) := by
        field_simp [hwne,ne_of_gt hzpos]
        rw [hw2]
        ring
      rw [he,← hSTeq] at hdiv
      have hbase : 2/(9*(1+z))+(z+1/2)/(1+z)≤k := by
        rw [← hcombine]
        linarith only [hsplit,hdiv]
      have he2 : 2/(9*(1+z))+(z+1/2)/(1+z)=(z+13/18)/(1+z) := by
        field_simp [ne_of_gt hzpos]
        ring
      have hb : (4/9 : ℝ)≤(z+13/18)/(1+z) := by
        apply (le_div_iff₀ hzpos).2
        nlinarith only [hzlow]
      rw [he2] at hbase
      exact hb.trans hbase
  · have hzge : 0≤z := le_of_lt (lt_of_not_ge hneg)
    have hg0 : (1/2 : ℝ)≤(1-z)*(z+1/2) := by
      have hh := mul_nonneg hzge (show 0≤(1/2 : ℝ)-z by linarith only [hz1])
      nlinarith only [hh]
    have hp := sqrt_product_lower (quadGram x y z) (quadGram u v z) (1/2)
      (by norm_num) (hg0.trans hG) (hg0.trans hH)
    have hdiv := div_le_div_of_nonneg_right hp (sq_nonneg w)
    have hh : (1/2 : ℝ)≤(1/2)/w^2 := by
      apply (le_div_iff₀ (sq_pos_of_pos hw)).2
      nlinarith only [hw2,sq_nonneg z]
    rw [← hSTeq] at hdiv
    have hST : (1/2 : ℝ)≤S*T := hh.trans hdiv
    rw [hk]
    have hCD := mul_nonneg hC hD
    linarith only [hxu,hCD,hST]

theorem canonical_negative_sign_inner_eq (x y u v z : ℝ) :
    ⟪quadTip x y (-1) z,quadTip u v (-1) z⟫=
      ⟪quadTip x y 1 z,quadTip u v 1 z⟫ := by
  unfold quadTip
  rw [quadCoord_inner,quadCoord_inner]
  ring

#print axioms canonical_same_sign_inner_ge

end Erdos1084.PaperBCompletion
