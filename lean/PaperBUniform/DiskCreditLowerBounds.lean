import Chain3D.PaperBCircleCertificate
import PaperBUniform.LocalPriceCases

/-!
The disk present at a longer eligible noncontact has smaller area. Keep
all selected ordered endpoints distinct when adding their credits.
-/

namespace Erdos1084.PaperBUniform

open Classical BigOperators Finset Chain3D Chain3D.PaperB
open scoped RealInnerProductSpace

noncomputable section

private theorem disk_root_lower (s : ℝ) (hs : 0 ≤ s) (hu : s ≤ 7 / 6) :
    s * ((158731 / 100000 : ℝ)^2 - 1) ≤
      Real.sqrt ((4 - s ^ 2) * ((158731 / 100000 : ℝ)^2 - 1)) := by
  let r : ℝ := 158731 / 100000
  have hr : 0 ≤ r ^ 2 - 1 := by norm_num [r]
  apply Real.le_sqrt_of_sq_le
  change (s * (r ^ 2 - 1)) ^ 2 ≤ (4 - s ^ 2) * (r ^ 2 - 1)
  have hrad : (s * r) ^ 2 ≤ 4 := by
    calc
      _ ≤ (7 / 6 * r) ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg hs (by norm_num [r]))
          (mul_le_mul_of_nonneg_right hu (by norm_num [r])) 2
      _ ≤ _ := by norm_num [r]
  have other := mul_nonneg hr (sub_nonneg.mpr hrad)
  nlinarith only [other]

theorem disk_cos_mono_on_eligible (a b : ℝ) (ha : 1 ≤ a)
    (hab : a ≤ b) (hb : b ≤ 7 / 6) :
    physicalDiskCos a ≤ physicalDiskCos b := by
  let r : ℝ := 158731 / 100000
  let A := Real.sqrt ((4 - a ^ 2) * (r ^ 2 - 1))
  let B := Real.sqrt ((4 - b ^ 2) * (r ^ 2 - 1))
  have hA : a * (r ^ 2 - 1) ≤ A := disk_root_lower a (by linarith) (hab.trans hb)
  have hB : b * (r ^ 2 - 1) ≤ B := disk_root_lower b (by linarith) hb
  have hs : 0 < A + B := by
    have hp : 0 < a * (r ^ 2 - 1) := mul_pos (by linarith) (by norm_num [r])
    have hq : 0 ≤ b * (r ^ 2 - 1) := mul_nonneg (by linarith) (by norm_num [r])
    linarith
  have hsq (s : ℝ) (hl : 1 ≤ s) (hu : s ≤ 7 / 6) :
      (Real.sqrt ((4 - s ^ 2) * (r ^ 2 - 1))) ^ 2 = (4 - s ^ 2) * (r ^ 2 - 1) := by
    apply Real.sq_sqrt
    refine mul_nonneg ?_ (by norm_num [r])
    have hp := pow_le_pow_left₀ (show 0 ≤ s by linarith) hu 2
    nlinarith
  have hfac : (a + b) * (r ^ 2 - 1) ≤ A + B := by linarith
  have hmul := mul_le_mul_of_nonneg_left hfac (sub_nonneg.mpr hab)
  have hident : (A - B) * (A + B) = (b - a) * ((a + b) * (r ^ 2 - 1)) := by
    have hAA : A ^ 2 = _ := hsq a ha (hab.trans hb)
    have hBB : B ^ 2 = _ := hsq b (ha.trans hab) hb
    nlinarith only [hAA, hBB]
  rw [← hident] at hmul
  have hslope := (mul_le_mul_iff_of_pos_right hs).mp hmul
  change (a + A) / (2 * r) ≤ (b + B) / (2 * r)
  exact div_le_div_of_nonneg_right (by linarith) (by norm_num [r])

/-- A pair of contact directions in the eligible nonshort interval is
paid with the strong four-recipient allocation. -/
theorem eligible_nonshort_pair_credit (Y : Finset Pt) (hY : UnitSeparated Y)
    (o x z : Pt) (ho : o ∈ Y) (hz : z ∈ Y)
    (hx1 : dist x o = 1) (hz1 : dist z o = 1)
    (hlo : (23 / 72 : ℝ) ≤ ⟪x - o, z - o⟫)
    (hhi : ⟪x - o, z - o⟫ ≤ (1 / 3 : ℝ)) :
    z ∈ nearNoncontacts Y x ∧
      ((158731 / 100000 : ℝ)^2 * (2 * Real.pi * (1 - physicalDiskCos (7 / 6)))) / 4 ≤
        commonContactCredit Y o x z := by
  have hw := norm_sub_sq_real (x - o) (z - o)
  rw [← dist_eq_norm x o, ← dist_eq_norm z o, hx1, hz1] at hw
  have he : x - o - (z - o) = x - z := by abel
  rw [he, norm_sub_rev] at hw
  have hn : (16 / 15 : ℝ) ≤ ‖z - x‖ := by
    by_contra hn
    have hh := pow_le_pow_left₀ (norm_nonneg (z - x)) (le_of_lt (lt_of_not_ge hn)) 2
    nlinarith
  have hb : ‖z - x‖ ≤ (7 / 6 : ℝ) := by
    apply le_of_pow_le_pow_left₀ two_ne_zero (by norm_num)
    linarith
  have hm : z ∈ nearNoncontacts Y x :=
    Finset.mem_filter.mpr ⟨hz, by linarith, hb⟩
  have hcommon : o ∈ pairCommonHubs Y x z := by
    simp [pairCommonHubs, contactNeighbors, ho, dist_comm o x, dist_comm o z, hx1, hz1]
  refine ⟨hm, ?_⟩
  have hdebit := actual_commonContactCredit_lower_four Y hY o x z hm hn hcommon
  have hmono := disk_cos_mono_on_eligible ‖z - x‖ (7 / 6) (by linarith) hb le_rfl
  have harea := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (sub_le_sub_left hmono 1) (by positivity : 0 ≤ 2 * Real.pi))
    (sq_nonneg (158731 / 100000 : ℝ))
  exact (div_le_div_of_nonneg_right harea (by norm_num)).trans hdebit

def eligibleEndpointPairs (Y : Finset Pt) : Finset (Pt × Pt) :=
  (Y ×ˢ Y).filter (fun p => p.2 ∈ nearNoncontacts Y p.1)

theorem commonContactIncome_eq_pair_sum (Y : Finset Pt) (o : Pt) :
    commonContactIncome Y o =
      ∑ p ∈ eligibleEndpointPairs Y, commonContactCredit Y o p.1 p.2 := by
  unfold commonContactIncome eligibleEndpointPairs
  rw [Finset.sum_filter, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro x _
  rw [← Finset.sum_filter]
  have he : Y.filter (fun z => z ∈ nearNoncontacts Y x) = nearNoncontacts Y x := by
    ext z
    simp only [Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨(Finset.mem_filter.mp h).1, h⟩⟩
  rw [he]

/-- A lower estimate can use any set of distinct eligible oriented pairs.
This lets a site use several distortion credits without repeating a disk. -/
theorem selected_pairs_income_lower (Y : Finset Pt) (o : Pt)
    (P : Finset (Pt × Pt)) (hP : P ⊆ eligibleEndpointPairs Y)
    (c : Pt × Pt → ℝ) (hc : ∀ p ∈ P, c p ≤ commonContactCredit Y o p.1 p.2) :
    ∑ p ∈ P, c p ≤ commonContactIncome Y o := by
  rw [commonContactIncome_eq_pair_sum]
  exact (Finset.sum_le_sum hc).trans (Finset.sum_le_sum_of_subset_of_nonneg hP
    (fun pair hp _ => commonContactCredit_nonneg Y o pair.1 pair.2 (Finset.mem_filter.mp hp).2))

#print axioms disk_cos_mono_on_eligible
#print axioms eligible_nonshort_pair_credit
#print axioms selected_pairs_income_lower

end
end Erdos1084.PaperBUniform
