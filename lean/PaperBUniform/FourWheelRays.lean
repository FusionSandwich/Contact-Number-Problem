import PaperBUniform.FourWheelTurns
import PaperBCompletion.ActualShortValence
import PaperBCompletion.ActualFaceEnvelopeCosine
import Mathlib.Analysis.Real.Pi.Bounds

/-! Exclude the four-wheel directly from its actual projected bearings.
The lower-dot version uses one exact rim contact. -/
namespace Erdos1084.PaperBUniform
open Classical BigOperators Chain3D Chain3D.PaperB PaperBCompletion
open scoped RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 1000000

private theorem intermediate_bearing_den_bounds (x y : ℝ)
    (hx : (0.21:ℝ) ≤ x ∧ x ≤ 1/2) (hy : (0.21:ℝ) ≤ y ∧ y ≤ 1/2) :
    (3/4:ℝ) ≤ triangleAngleDen x y ∧ triangleAngleDen x y ≤ 1 := by
  have hx0 : (0:ℝ) ≤ x := by linarith only [hx.1]
  have hy0 : (0:ℝ) ≤ y := by linarith only [hy.1]
  have hrx : (3/4:ℝ) ≤ 1-x^2 := by nlinarith only [pow_le_pow_left₀ hx0 hx.2 2]
  have hry : (3/4:ℝ) ≤ 1-y^2 := by nlinarith only [pow_le_pow_left₀ hy0 hy.2 2]
  have hlow := mul_le_mul (Real.sqrt_le_sqrt hrx) (Real.sqrt_le_sqrt hry)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hhigh := mul_le_mul (Real.sqrt_le_sqrt (show 1-x^2 ≤ 1 by nlinarith only [sq_nonneg x]))
    (Real.sqrt_le_sqrt (show 1-y^2 ≤ 1 by nlinarith only [sq_nonneg y]))
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  rw [←pow_two,Real.sq_sqrt (by norm_num : (0:ℝ)≤3/4)] at hlow
  simpa [triangleAngleDen] using And.intro hlow hhigh

private theorem intermediate_bearing_cos_lt_half (x y p : ℝ)
    (hx : (0.21:ℝ) ≤ x ∧ x ≤ 1/2) (hy : (0.21:ℝ) ≤ y ∧ y ≤ 1/2) (hp : p ≤ 1/2) :
    triangleAngleCos p x y < 1/2 := by
  let D := triangleAngleDen x y
  have hD := intermediate_bearing_den_bounds x y hx hy
  have hx0 : 0 ≤ x := by linarith only [hx.1]
  have hy0 : 0 ≤ y := by linarith only [hy.1]
  have hxy : x*y ≤ 1/4 := by nlinarith only [mul_le_mul hx.2 hy.2 hy0 (by norm_num)]
  have hxy0 : 0 < x*y := mul_pos (by linarith only [hx.1]) (by linarith only [hy.1])
  have hdelta : (x-y)^2 ≤ (9/10:ℝ)*x*y := by
    rcases le_or_gt x y with h|h
    · have H := mul_le_mul (show y-x ≤ (3/2)*x by linarith only [hy.2,hx.1])
        (show y-x ≤ (3/5)*y by linarith only [hy.2,hx.1]) (sub_nonneg.mpr h) (by positivity)
      nlinarith only [H]
    · have H := mul_le_mul (show x-y ≤ (3/2)*y by linarith only [hx.2,hy.1])
        (show x-y ≤ (3/5)*x by linarith only [hx.2,hy.1]) (sub_nonneg.mpr h.le) (by positivity)
      nlinarith only [H]
  have hxy2 := mul_le_mul_of_nonneg_right hxy hxy0.le
  have hD2 : D^2=(1-x^2)*(1-y^2) := by
    have hx' : 0 ≤ 1-x^2 := by nlinarith only [pow_le_pow_left₀ hx0 hx.2 2]
    have hy' : 0 ≤ 1-y^2 := by nlinarith only [pow_le_pow_left₀ hy0 hy.2 2]
    unfold D triangleAngleDen
    rw [mul_pow,Real.sq_sqrt hx',Real.sq_sqrt hy']
  have hsep : 1/2-x*y < (1/2:ℝ)*D := by
    by_contra H
    have hp2 := pow_le_pow_left₀ (show 0 ≤ (1/2:ℝ)*D by linarith only [hD.1]) (le_of_not_gt H) 2
    nlinarith only [hdelta,hD2,hxy2,hp2,hxy0]
  unfold triangleAngleCos
  exact (div_lt_iff₀ (by linarith only [hD.1] : 0<D)).mpr
    ((sub_le_sub_right hp (x*y)).trans_lt hsep)

private theorem tangent_bearing_data (u : Pt) (v : Fin 4 → Pt)
    (hu : ‖u‖=1) (hv : ∀ i, ‖v i‖=1)
    (hs : ∀ i, (0.21:ℝ) ≤ ⟪u,v i⟫ ∧ ⟪u,v i⟫ ≤ 1/2) :
    ∃ a : Fin 4 → ℝ, (∀ i, -Real.pi ≤ a i ∧ a i ≤ Real.pi) ∧
      ∀ i j, Real.cos (a j-a i) = triangleAngleCos ⟪v i,v j⟫ ⟪u,v i⟫ ⟪u,v j⟫ := by
  let t (i : Fin 4) := rayPoint (shortTangent u (v i))
  let z (i : Fin 4) := orientedTangentComplex u (t i)
  let a (i : Fin 4) := Complex.arg (z i)
  have habs (i : Fin 4) : norm (z i)=1 := by
    have hx0 : 0 ≤ ⟪u,v i⟫ := by linarith only [(hs i).1]
    have hx2 := pow_le_pow_left₀ hx0 (hs i).2 2
    have hnorm : 0 < ‖shortTangent u (v i)‖ := by
      rw [shortTangent_norm_root u (v i) hu (hv i)]
      exact Real.sqrt_pos.mpr (by nlinarith only [hx2])
    exact orientedTangentComplex_abs_one _ _ hu (shortTangent_ray_orthogonal u (v i) hu)
      (rayPoint_norm_one _ hnorm)
  have hn (i : Fin 4) : z i ≠ 0 := by intro H; simpa [H] using habs i
  refine ⟨a,fun i => ⟨(Complex.neg_pi_lt_arg _).le,Complex.arg_le_pi _⟩,?_⟩
  intro i j
  change Real.cos (Complex.arg (z j)-Complex.arg (z i))=_
  rw [Real.cos_sub,Complex.cos_arg (hn j),Complex.cos_arg (hn i),Complex.sin_arg,Complex.sin_arg,habs,habs]
  simp only [div_one]
  rw [mul_comm (z j).re, mul_comm (z j).im]
  exact (orientedTangentComplex_inner u (t i) (t j) hu
    (shortTangent_ray_orthogonal u (v i) hu) (shortTangent_ray_orthogonal u (v j) hu)).trans
      (normalized_shortTangent_inner _ _ _ hu (hv i) (hv j))

theorem impossible_four_wheel_quarter (u : Pt) (v : Fin 4 → Pt)
    (hu : ‖u‖=1) (hv : ∀ i, ‖v i‖=1)
    (hs : ∀ i, (1/4:ℝ) < ⟪u,v i⟫ ∧ ⟪u,v i⟫ ≤ 1/2)
    (hsep : ∀ i j, i≠j → ⟪v i,v j⟫ ≤ 1/2)
    (hrim : ∀ i, (1/4:ℝ) < ⟪v i,v (i+1)⟫) : False := by
  have hs' (i : Fin 4) : (0.21:ℝ) ≤ ⟪u,v i⟫ ∧ ⟪u,v i⟫ ≤ 1/2 :=
    ⟨(by norm_num : (0.21:ℝ) ≤ 1/4).trans (hs i).1.le,(hs i).2⟩
  obtain ⟨a,ha,hcos⟩ := tangent_bearing_data u v hu hv hs'
  apply four_short_turns_impossible a (fun _ => Real.pi/2) ha
  · intro i j hij
    rw [hcos]
    exact intermediate_bearing_cos_lt_half _ _ _ (hs' i) (hs' j) (hsep i j hij)
  · exact fun _ => ⟨by positivity,by linarith [Real.pi_pos]⟩
  · intro i
    rw [hcos,Real.cos_pi_div_two,triangleAngleCos]
    have hD := (intermediate_bearing_den_bounds _ _ (hs' i) (hs' (i+1))).1
    apply div_pos _ (by linarith only [hD])
    have hprod := mul_le_mul (hs i).2 (hs (i+1)).2
      (show 0≤⟪u,v (i+1)⟫ by linarith only [(hs (i+1)).1]) (by norm_num)
    linarith only [hprod,hrim i]
  · simp [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    ring_nf
    exact le_rfl

theorem impossible_four_wheel_with_contact (u : Pt) (v : Fin 4 → Pt)
    (hu : ‖u‖=1) (hv : ∀ i, ‖v i‖=1)
    (hs : ∀ i, (0.21:ℝ) ≤ ⟪u,v i⟫ ∧ ⟪u,v i⟫ ≤ 1/2)
    (hsep : ∀ i j, i≠j → ⟪v i,v j⟫ ≤ 1/2)
    (hrim : ∀ i, (0.21:ℝ) < ⟪v i,v (i+1)⟫)
    (j : Fin 4) (hj : ⟪v j,v (j+1)⟫ = 1/2) : False := by
  obtain ⟨a,ha,hcos⟩ := tangent_bearing_data u v hu hv hs
  let B (i : Fin 4) : ℝ := if i=j then 1.32 else 1.625
  apply four_short_turns_impossible a B ha
  · intro i k hik
    rw [hcos]
    exact intermediate_bearing_cos_lt_half _ _ _ (hs i) (hs k) (hsep i k hik)
  · intro i
    unfold B
    split_ifs <;> constructor <;> first | norm_num; done | linarith only [Real.pi_gt_three]
  · intro i
    rw [hcos,triangleAngleCos]
    have hd := intermediate_bearing_den_bounds _ _ (hs i) (hs (i+1))
    have hD : 0 < triangleAngleDen ⟪u,v i⟫ ⟪u,v (i+1)⟫ := by linarith only [hd.1]
    have hprod := mul_le_mul (hs i).2 (hs (i+1)).2
      (show 0≤⟪u,v (i+1)⟫ by linarith only [(hs (i+1)).1]) (by norm_num)
    have hT : Real.cos (1.625:ℝ) < -(4/75:ℝ) := by
      exact (faceEnvelope_cos_upper_sixteen _ (by norm_num)).trans_lt (by norm_num)
    have hS : Real.cos (1.32:ℝ) < (1/4:ℝ) := by
      exact (faceEnvelope_cos_upper_sixteen _ (by norm_num)).trans_lt (by norm_num)
    have hhi : (-(4/75:ℝ)) <
        (⟪v i,v (i+1)⟫-⟪u,v i⟫*⟪u,v (i+1)⟫)/triangleAngleDen ⟪u,v i⟫ ⟪u,v (i+1)⟫ := by
      apply (lt_div_iff₀ hD).mpr
      linarith only [hrim i,hprod,hd.1]
    unfold B
    split_ifs with h
    · subst i
      rw [hj]
      refine hS.trans_le ((le_div_iff₀ hD).mpr ?_)
      linarith only [hd.2,hprod]
    · exact hT.trans hhi
  · have H : (∑ i : Fin 4,B i) = 6.195 := by
      rw [Fin.sum_univ_four]
      fin_cases j <;> simp only [B] <;> norm_num [Fin.ext_iff]
    rw [H]
    linarith only [Real.pi_gt_d20]

#print axioms impossible_four_wheel_quarter
#print axioms impossible_four_wheel_with_contact
end
end Erdos1084.PaperBUniform

