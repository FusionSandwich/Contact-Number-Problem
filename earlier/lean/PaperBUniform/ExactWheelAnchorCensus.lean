import PaperBUniform.TwoAnchorReflection

/-! A five-ray rim with four consecutive exact gaps has a rational Gram
matrix. For each of the ten possible anchor pairs, the reflected candidate
either violates separation or all four extra intermediate lenses vanish. -/
namespace Erdos1084.PaperBUniform

open Chain3D Chain3D.PaperB PaperBCompletion
open scoped RealInnerProductSpace
set_option maxHeartbeats 2500000

private def fourExactGapGramAt (n : ℕ) : ℚ :=
  match n with
  | 0 => 1
  | 1 => 1/2
  | 2 => -1/3
  | 3 => -7/18
  | _ => 11/27

def fourExactGapGram (i j : Fin 5) : ℚ :=
  fourExactGapGramAt ((i.val - j.val) + (j.val - i.val))

theorem four_exact_gap_gram_from_bearings (v : Fin 5 → Pt) (t : ℝ)
    (ht : Real.cos t = 1/3)
    (hb : ∀ i j : Fin 5, ⟪v i,v j⟫ = 1/4 + (3/4)*Real.cos (((i.val : ℝ)-j.val)*t)) :
    ∀ i j : Fin 5, ⟪v i,v j⟫ = (fourExactGapGram i j : ℝ) := by
  have h2 : Real.cos (2*t) = (-7/9 : ℝ) := by rw [Real.cos_two_mul, ht]; norm_num
  have h3 : Real.cos (3*t) = (-23/27 : ℝ) := by rw [Real.cos_three_mul, ht]; norm_num
  have h4 : Real.cos (4*t) = (17/81 : ℝ) := by
    rw [show 4*t = 2*(2*t) by ring, Real.cos_two_mul, h2]
    norm_num
  intro i j
  rw [hb]
  let n := (i.val - j.val) + (j.val - i.val)
  have hn : n ≤ 4 := by
    have hi := i.isLt
    have hj := j.isLt
    dsimp [n]
    omega
  have he : Real.cos (((i.val : ℝ)-j.val)*t) = Real.cos ((n : ℝ)*t) := by
    by_cases hij : j.val ≤ i.val
    · simp only [n, Nat.sub_eq_zero_of_le hij, Nat.add_zero, Nat.cast_sub hij]
    · have hji : i.val ≤ j.val := by omega
      simp only [n, Nat.sub_eq_zero_of_le hji, Nat.zero_add, Nat.cast_sub hji]
      rw [show ((i.val : ℝ)-j.val)*t = -(((j.val : ℝ)-i.val)*t) by ring, Real.cos_neg]
  rw [he]
  change (1/4 : ℝ) + (3/4 : ℝ)*Real.cos ((n : ℝ)*t) = (fourExactGapGramAt n : ℝ)
  interval_cases n <;> norm_num [fourExactGapGramAt,ht,h2,h3,h4]

private def reflectedRimDot (i j k : Fin 5) : ℚ :=
  (fourExactGapGram i k + fourExactGapGram j k) / (1+fourExactGapGram i j) - 1/2

private def reflectedHubDot (i j : Fin 5) : ℚ := 1 / (1+fourExactGapGram i j)-1

private theorem exact_anchor_table :
    ∀ i j : Fin 5, i < j → (-1 : ℚ) < fourExactGapGram i j ∧ fourExactGapGram i j < 1 ∧
      (reflectedHubDot i j ≤ 1/2 → (∀ k, reflectedRimDot i j k ≤ 1/2) →
        reflectedHubDot i j ≤ 0 ∧ ∀ k, k ≠ i → k ≠ j → reflectedRimDot i j k ≤ 0) := by
  decide +kernel

theorem exact_wheel_reflected_extra_dots (v : Fin 5 → Pt) (h z : Pt)
    (hv : ∀ k, ‖v k‖ = 1) (hh : ‖h‖ = 1) (hz : ‖z‖ = 1) (hne : z ≠ h)
    (hGram : ∀ i j, ⟪v i,v j⟫ = (fourExactGapGram i j : ℝ))
    (hHub : ∀ k, ⟪h,v k⟫ = 1/2) (hsepHub : ⟪z,h⟫ ≤ 1/2)
    (hsepRim : ∀ k, ⟪z,v k⟫ ≤ 1/2)
    (i j : Fin 5) (hij : i < j) (hi : ⟪z,v i⟫ = 1/2) (hj : ⟪z,v j⟫ = 1/2) :
    ⟪z,h⟫ ≤ 0 ∧ ∀ k, k ≠ i → k ≠ j → ⟪z,v k⟫ ≤ 0 := by
  have ht := exact_anchor_table i j hij
  have hp0 : -1 < ⟪v i,v j⟫ := by rw [hGram]; exact_mod_cast ht.1
  have hp1 : ⟪v i,v j⟫ < 1 := by rw [hGram]; exact_mod_cast ht.2.1
  have hr := (exact_two_anchor_reflection (v i) (v j) h z (hv i) (hv j) hh hz
    hp0 hp1 (hHub i) (hHub j) hi hj).resolve_left hne
  have hzHub : ⟪z,h⟫ = (reflectedHubDot i j : ℝ) := by
    have H (k : Fin 5) : ⟪v k,h⟫ = 1/2 := (real_inner_comm _ _).trans (hHub k)
    rw [hr, inner_sub_left, real_inner_smul_left, inner_add_left, real_inner_self_eq_norm_sq, hh,
      H i, H j, hGram]
    push_cast [reflectedHubDot]
    ring
  have hzRim k : ⟪z,v k⟫ = (reflectedRimDot i j k : ℝ) := by
    rw [hr, inner_sub_left, real_inner_smul_left, inner_add_left, hHub, hGram, hGram, hGram]
    push_cast [reflectedRimDot]
    ring
  have hqHub : reflectedHubDot i j ≤ 1/2 := by
    rw [hzHub] at hsepHub
    have H : (reflectedHubDot i j : ℝ) ≤ ((1/2 : ℚ) : ℝ) := by simpa using hsepHub
    exact_mod_cast H
  have hqRim (k : Fin 5) : reflectedRimDot i j k ≤ 1/2 := by
    have hk := hsepRim k
    rw [hzRim] at hk
    have H : (reflectedRimDot i j k : ℝ) ≤ ((1/2 : ℚ) : ℝ) := by simpa using hk
    exact_mod_cast H
  have H := ht.2.2 hqHub hqRim
  refine ⟨?_,fun k hki hkj => ?_⟩
  · rw [hzHub]
    exact_mod_cast H.1
  · rw [hzRim]
    exact_mod_cast H.2 k hki hkj

#print axioms four_exact_gap_gram_from_bearings
#print axioms exact_wheel_reflected_extra_dots
end Erdos1084.PaperBUniform
