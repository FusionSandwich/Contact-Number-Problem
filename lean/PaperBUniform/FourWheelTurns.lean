import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! A four-cycle of minor turns cannot close when every pair of bearings
is separated by more than pi/3 and the four turn bounds sum to at most
2*pi. This argument uses signed turns and does not require a face
embedding of the graph. -/
namespace Erdos1084.PaperBUniform
open BigOperators

noncomputable section

private def bearingWrap (d : ℝ) : ℤ :=
  if Real.pi < d then 1 else if d < -Real.pi then -1 else 0

def minorBearingTurn (d : ℝ) : ℝ := d - (bearingWrap d:ℝ)*(2*Real.pi)

theorem minorBearingTurn_bounds (d : ℝ) (h₀ : -2*Real.pi ≤ d) (h₁ : d ≤ 2*Real.pi) :
    -Real.pi ≤ minorBearingTurn d ∧ minorBearingTurn d ≤ Real.pi := by
  unfold minorBearingTurn bearingWrap
  split_ifs <;> norm_num <;> constructor <;> linarith

theorem minorBearingTurn_cos_sub (d s : ℝ) :
    Real.cos (minorBearingTurn d-s) = Real.cos (d-s) := by
  unfold minorBearingTurn
  rw [show d-(bearingWrap d:ℝ)*(2*Real.pi)-s =
    (d-s)+((-(bearingWrap d):ℤ):ℝ)*(2*Real.pi) by push_cast; ring,
    Real.cos_add_int_mul_two_pi]

private theorem minorBearingTurn_cos (d : ℝ) : Real.cos (minorBearingTurn d) = Real.cos d := by
  simpa only [sub_zero] using minorBearingTurn_cos_sub d 0

theorem four_short_turns_impossible (a B : Fin 4 → ℝ)
    (ha : ∀ i, -Real.pi ≤ a i ∧ a i ≤ Real.pi)
    (hsep : ∀ i j, i≠j → Real.cos (a j-a i) < 1/2)
    (hB : ∀ i, 0 ≤ B i ∧ B i ≤ 2*Real.pi/3)
    (ht : ∀ i, Real.cos (B i) < Real.cos (a (i+1)-a i))
    (hbudget : (∑ i, B i) ≤ 2*Real.pi) : False := by
  let d (i : Fin 4) := a (i+1)-a i
  let t (i : Fin 4) := minorBearingTurn (d i)
  let n (i : Fin 4) := bearingWrap (d i)
  have hp := Real.pi_pos
  have hd (i : Fin 4) : -2*Real.pi ≤ d i ∧ d i ≤ 2*Real.pi := by
    unfold d
    constructor <;> linarith only [(ha i).1,(ha i).2,(ha (i+1)).1,(ha (i+1)).2]
  have htabs (i : Fin 4) : Real.pi/3 < |t i| ∧ |t i| < B i := by
    have hb := minorBearingTurn_bounds (d i) (hd i).1 (hd i).2
    change -Real.pi ≤ t i ∧ t i ≤ Real.pi at hb
    have hpabs : |t i|≤Real.pi := abs_le.mpr hb
    have he : Real.cos |t i|=Real.cos (d i) := (Real.cos_abs (t i)).trans (minorBearingTurn_cos (d i))
    constructor
    · by_contra H
      have Hc := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg (t i))
        (show Real.pi/3≤Real.pi by linarith only [hp]) (le_of_not_gt H)
      rw [Real.cos_pi_div_three,he] at Hc
      have hne : i≠i+1 := by fin_cases i <;> decide
      exact (not_le_of_gt (hsep i (i+1) hne)) Hc
    · by_contra H
      have Hc := Real.cos_le_cos_of_nonneg_of_le_pi (hB i).1 hpabs (le_of_not_gt H)
      rw [he] at Hc
      exact (not_le_of_gt (ht i)) Hc
  have ht_cos_pair (i : Fin 4) :
      Real.cos (t i + t (i+1)) = Real.cos (a ((i+1)+1)-a i) := by
    change Real.cos (d i - (n i:ℝ)*(2*Real.pi) +
      (d (i+1) - (n (i+1):ℝ)*(2*Real.pi))) = _
    rw [show d i - (n i:ℝ)*(2*Real.pi)+(d (i+1)-(n (i+1):ℝ)*(2*Real.pi)) =
      (a ((i+1)+1)-a i) + ((-(n i+n (i+1)):ℤ):ℝ)*(2*Real.pi) by
        push_cast
        unfold d
        ring,Real.cos_add_int_mul_two_pi]
  have hno (i : Fin 4) : ¬ (0≤t i ∧ t (i+1)≤0) ∧ ¬ (t i≤0 ∧ 0≤t (i+1)) := by
    have H (habs : |t i + t (i+1)| ≤ Real.pi/3) : False := by
      have Hc := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg (t i+t (i+1)))
        (show Real.pi/3≤Real.pi by linarith only [hp]) habs
      rw [Real.cos_pi_div_three,Real.cos_abs,ht_cos_pair i] at Hc
      have hne : i≠(i+1)+1 := by fin_cases i <;> decide
      exact (not_le_of_gt (hsep i ((i+1)+1) hne)) Hc
    have u := htabs i
    have v := htabs (i+1)
    constructor
    · rintro ⟨hi,hj⟩
      rw [abs_of_nonneg hi] at u
      rw [abs_of_nonpos hj] at v
      apply H
      apply abs_le.mpr
      constructor <;> linarith only [u.1,u.2,v.1,v.2,(hB i).2,(hB (i+1)).2]
    · rintro ⟨hi,hj⟩
      rw [abs_of_nonpos hi] at u
      rw [abs_of_nonneg hj] at v
      apply H
      apply abs_le.mpr
      constructor <;> linarith only [u.1,u.2,v.1,v.2,(hB i).2,(hB (i+1)).2]
  have hsign : (∀ i, 0<t i) ∨ (∀ i, t i<0) := by
    rcases le_or_gt (t 0) 0 with h|h
    · have h1 : t 1<0 := lt_of_not_ge (fun h1 => (hno 0).2 ⟨h,h1⟩)
      have h2 : t 2<0 := lt_of_not_ge (fun h2 => (hno 1).2 ⟨h1.le,h2⟩)
      have h3 : t 3<0 := lt_of_not_ge (fun h3 => (hno 2).2 ⟨h2.le,h3⟩)
      have h0 : t 0<0 := lt_of_not_ge (fun h0 => (hno 3).2 ⟨h3.le,h0⟩)
      exact Or.inr (by intro i; fin_cases i <;> first | exact h0 | exact h1 | exact h2 | exact h3)
    · have h1 : 0<t 1 := lt_of_not_ge (fun h1 => (hno 0).1 ⟨h.le,h1⟩)
      have h2 : 0<t 2 := lt_of_not_ge (fun h2 => (hno 1).1 ⟨h1.le,h2⟩)
      have h3 : 0<t 3 := lt_of_not_ge (fun h3 => (hno 2).1 ⟨h2.le,h3⟩)
      exact Or.inl (by intro i; fin_cases i <;> first | exact h | exact h1 | exact h2 | exact h3)
  have hs : (∑ i, |t i|)<2*Real.pi := by
    apply lt_of_lt_of_le _ hbudget
    exact Finset.sum_lt_sum (fun i _ => (htabs i).2.le) ⟨0,Finset.mem_univ _,(htabs 0).2⟩
  have ht0 : (∑ i : Fin 4, d i) = 0 := by
    simp only [d,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change (a 1-a 0)+((a 2-a 1)+((a 3-a 2)+(a 0-a 3)))=0
    ring
  let k := ∑ i : Fin 4, n i
  have hclosure : (∑ i : Fin 4,t i)=-(k:ℝ)*(2*Real.pi) := by
    change (∑ i : Fin 4, (d i-(n i:ℝ)*(2*Real.pi)))=_
    rw [Finset.sum_sub_distrib,←Finset.sum_mul,ht0,zero_sub,←Int.cast_sum,neg_mul]
  have hsum_bounds : (-(2*Real.pi) < ∑ i : Fin 4,t i) ∧ (∑ i : Fin 4,t i) < 2*Real.pi := by
    have hi := Finset.abs_sum_le_sum_abs t Finset.univ
    exact abs_lt.mp (hi.trans_lt hs)
  have hk : k=0 := by
    by_contra hn
    have hc : k ≤ -1 ∨ 1 ≤ k := by omega
    rcases hc with h|h
    · have hr : (k:ℝ)≤ -1 := by exact_mod_cast h
      have hm := mul_le_mul_of_nonneg_right hr (show 0≤2*Real.pi by positivity)
      linarith only [hclosure,hsum_bounds.2,hm]
    · have hr : (1:ℝ)≤k := by exact_mod_cast h
      have hm := mul_le_mul_of_nonneg_right hr (show 0≤2*Real.pi by positivity)
      linarith only [hclosure,hsum_bounds.1,hm]
  rw [hk,Int.cast_zero,neg_zero,zero_mul] at hclosure
  rcases hsign with h|h
  · have H : 0<(∑ i : Fin 4,t i) := Finset.sum_pos (fun i _ => h i) Finset.univ_nonempty
    linarith only [H,hclosure]
  · have H : (∑ i : Fin 4,t i)<0 := Finset.sum_neg (fun i _ => h i) Finset.univ_nonempty
    linarith only [H,hclosure]

#print axioms four_short_turns_impossible
end
end Erdos1084.PaperBUniform

