import PaperBCompletion.TriangleArea

/-! Dot bounds for two rays separated by three short triangular corners
on one side of a degree-four pivot. Their complementary bearing is at
most pi, which permits a cosine comparison without using a small-angle
approximation. -/
namespace Erdos1084.PaperBUniform

open Set PaperBCompletion

noncomputable section

private theorem dot_of_complementary_bearing {p x y S U c : ℝ}
    (hx : x ∈ Icc (1/3:ℝ) (1/2)) (hy : y ∈ Icc (1/3:ℝ) (1/2))
    (h₁ : Real.pi ≤ S) (h₂ : S ≤ U) (h₃ : U ≤ 2*Real.pi)
    (hBearing : triangleAngleCos p x y = Real.cos S)
    (hm : Real.cos U ≤ c) (hc : c ≤ 0) :
    p ≤ 1/4+(3/4)*c := by
  have hD := triangle_angle_den_pos x y hx.1 hx.2 hy.1 hy.2
  have ht (t : ℝ) : Real.cos (2*Real.pi-t) = Real.cos t := by
    rw [Real.cos_sub,Real.cos_two_pi,Real.sin_two_pi,one_mul,zero_mul,add_zero]
  have hcos := Real.cos_le_cos_of_nonneg_of_le_pi (sub_nonneg.mpr h₃)
    (by linarith only [h₁] : 2*Real.pi-S ≤ Real.pi)
    (sub_le_sub_left h₂ (2*Real.pi))
  rw [ht S,ht U] at hcos
  have hxq : (3/4:ℝ) ≤ 1-x^2 := by
    nlinarith only [pow_le_pow_left₀ (show 0 ≤ x by linarith only [hx.1]) hx.2 2]
  have hyq : (3/4:ℝ) ≤ 1-y^2 := by
    nlinarith only [pow_le_pow_left₀ (show 0 ≤ y by linarith only [hy.1]) hy.2 2]
  have hDen : (3/4:ℝ) ≤ triangleAngleDen x y := by
    unfold triangleAngleDen
    rw [←Real.sqrt_mul ((by norm_num : (0:ℝ) ≤ 3/4).trans hxq)]
    apply Real.le_sqrt_of_sq_le
    exact (by norm_num : (3/4:ℝ)^2 ≤ (3/4)*(3/4)).trans
      (mul_le_mul hxq hyq (by norm_num) ((by norm_num : (0:ℝ) ≤ 3/4).trans hxq))
  have hxy : x*y ≤ (1/4:ℝ) := by
    have A := mul_le_mul hx.2 hy.2 (show 0 ≤ y by linarith only [hy.1])
      (by norm_num : (0:ℝ) ≤ 1/2)
    linarith only [A]
  unfold triangleAngleCos at hBearing
  have hp := (div_eq_iff hD.ne').mp hBearing
  have H := mul_le_mul_of_nonneg_right (hcos.trans hm) hD.le
  have H' := mul_le_mul_of_nonpos_left hDen hc
  linarith only [hp,H,H',hxy]

/-- The number 1/243 bounds any skip dot certified by three legal
short triangular sectors at a degree-four pivot. -/
theorem hexagon_skip_dot_le {p x y a b c : ℝ}
    (hx : x ∈ Icc (1/3:ℝ) (1/2)) (hy : y ∈ Icc (1/3:ℝ) (1/2))
    (ha : a ∈ Icc (Real.pi/3) (Real.arccos (1/9:ℝ)))
    (hb : b ∈ Icc (Real.pi/3) (Real.arccos (1/9:ℝ)))
    (hc : c ∈ Icc (Real.pi/3) (Real.arccos (1/9:ℝ)))
    (hBearing : triangleAngleCos p x y = Real.cos (a+b+c)) :
    p ≤ (1/243:ℝ) := by
  let H := Real.arccos (1/9:ℝ)
  have hHalf : H ≤ Real.pi/2 := by
    rw [←Real.arccos_zero]
    exact Real.arccos_le_arccos (by norm_num)
  have hcos : Real.cos (3*H) ≤ -(239/729:ℝ) := by
    rw [Real.cos_three_mul]
    unfold H
    rw [Real.cos_arccos (by norm_num) (by norm_num)]
    norm_num
  have h := dot_of_complementary_bearing hx hy
    (show Real.pi ≤ a+b+c by linarith only [ha.1,hb.1,hc.1])
    (show a+b+c ≤ 3*H by linarith only [ha.2,hb.2,hc.2])
    (show 3*H ≤ 2*Real.pi by linarith only [hHalf,Real.pi_pos])
    hBearing hcos (by norm_num)
  norm_num at h
  exact h

/-- If one of the three sectors has all contact edges, its angle is the
equilateral bearing. The other two may still be distorted. -/
theorem hexagon_skip_dot_one_exact_corner_le {p x y a b : ℝ}
    (hx : x ∈ Icc (1/3:ℝ) (1/2)) (hy : y ∈ Icc (1/3:ℝ) (1/2))
    (ha : a ∈ Icc (Real.pi/3) (Real.arccos (1/9:ℝ)))
    (hb : b ∈ Icc (Real.pi/3) (Real.arccos (1/9:ℝ)))
    (hBearing : triangleAngleCos p x y = Real.cos (a+b+Real.arccos (1/3:ℝ))) :
    p ≤ -(0.149:ℝ) := by
  let H := Real.arccos (1/9:ℝ)
  let t := Real.arccos (1/3:ℝ)
  have hHalf : H ≤ Real.pi/2 := by
    rw [←Real.arccos_zero]
    exact Real.arccos_le_arccos (by norm_num)
  have htH : t ≤ H := Real.arccos_le_arccos (by norm_num)
  have htPi : Real.pi/3 ≤ t := by
    calc
      Real.pi/3 = Real.arccos (Real.cos (Real.pi/3)) :=
        (Real.arccos_cos (by positivity) (by linarith only [Real.pi_pos])).symm
      _ = Real.arccos (1/2:ℝ) := by rw [Real.cos_pi_div_three]
      _ ≤ t := Real.arccos_le_arccos (by norm_num)
  have hSinH : (993/1000:ℝ) ≤ Real.sin H := by
    unfold H
    rw [Real.sin_arccos]
    exact Real.le_sqrt_of_sq_le (by norm_num)
  have hSint : (942/1000:ℝ) ≤ Real.sin t := by
    unfold t
    rw [Real.sin_arccos]
    exact Real.le_sqrt_of_sq_le (by norm_num)
  have hProd := mul_le_mul hSinH hSint (by norm_num : (0:ℝ) ≤ 942/1000)
    ((by norm_num : (0:ℝ) ≤ 993/1000).trans hSinH)
  have hCosH : Real.cos H = (1/9:ℝ) := Real.cos_arccos (by norm_num) (by norm_num)
  have hCost : Real.cos t = (1/3:ℝ) := Real.cos_arccos (by norm_num) (by norm_num)
  have hCos : Real.cos (2*H+t) ≤ -(133/250:ℝ) := by
    rw [Real.cos_add,Real.cos_two_mul,Real.sin_two_mul,hCosH,hCost]
    nlinarith only [hProd]
  have h := dot_of_complementary_bearing hx hy
    (show Real.pi ≤ a+b+t by linarith only [ha.1,hb.1,htPi])
    (show a+b+t ≤ 2*H+t by linarith only [ha.2,hb.2])
    (show 2*H+t ≤ 2*Real.pi by linarith only [hHalf,htH,Real.pi_pos])
    hBearing hCos (by norm_num)
  norm_num at h ⊢
  linarith only [h]

#print axioms hexagon_skip_dot_le
#print axioms hexagon_skip_dot_one_exact_corner_le

end
end Erdos1084.PaperBUniform
