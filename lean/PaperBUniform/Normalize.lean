import Mathlib.Algebra.BigOperators.Field
import PaperBUniform.Packing

/-! The passage from the exposed-area and volume estimates to the two
normalized inequalities of Paper B. The input records the geometric
estimates in physical units, before assuming a deficit shortfall. -/

namespace Erdos1084.PaperBUniform

open BigOperators Chain3D PaperBSplitWheel
noncomputable section

def missing (i : DegreeIndex) : ℝ := 6 - i.val

def cellCountBound (counts : DegreeIndex → ℝ) : ℝ :=
  (∑ i, ((i.val : ℝ) + 8) * counts i) / 2

/-- The degree counts, physical exposed area and enlarged-union volume
with the estimates proved in the analytical manuscript. -/
structure CoreEstimates (size d : ℝ) where
  counts : DegreeIndex → ℝ
  counts_nonneg : ∀ i, 0 ≤ counts i
  count_deficit : ∑ i, missing i * counts i = 2 * d
  area : ℝ
  volume : ℝ
  area_nonneg : 0 ≤ area
  area_bound : area ≤ ∑ i, (missing i * counts i) * price i
  isoperimetric : (36 * Real.pi) * volume ^ 2 ≤ area ^ 3
  universal_volume : dodecVol * size ≤ volume - sector * area
  retained_volume : cellVol * size - (cellVol - dodecVol) * cellCountBound counts
    ≤ volume - sector * area

private theorem sector_positive : 0 < sector := by norm_num [sector]

private theorem cell_positive : 0 < cellVol := by unfold cellVol; positivity

private theorem dodec_lower : (5.55 : ℝ) ≤ dodecVol := by
  have hs : Real.sqrt 5 ≤ (2.2360679775 : ℝ) := by
    apply Real.sqrt_le_iff.mpr
    norm_num
  unfold dodecVol
  apply Real.le_sqrt_of_sq_le
  nlinarith only [hs]

private theorem dodec_positive : 0 < dodecVol := lt_of_lt_of_le (by norm_num) dodec_lower

private theorem dodec_le_cell : dodecVol ≤ cellVol := by
  have hs : (2.236 : ℝ) ≤ Real.sqrt 5 := Real.le_sqrt_of_sq_le (by norm_num)
  have hc : (1.4 : ℝ) ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
  have hd : dodecVol < (5.6 : ℝ) := by
    unfold dodecVol
    apply (Real.sqrt_lt' (by norm_num)).mpr
    linarith
  unfold cellVol
  linarith

private theorem missing_positive (i : DegreeIndex) : 0 < missing i := by
  unfold missing
  exact sub_pos.mpr (by exact_mod_cast i.isLt)

private theorem price_nonneg' (i : DegreeIndex) : 0 ≤ price i := by
  fin_cases i <;> norm_num [price]

private theorem price_le_budget (i : DegreeIndex) : price i ≤ splitBudget := by
  fin_cases i <;> norm_num [price, splitBudget]

private theorem area_le_uniform {size d : ℝ} (h : CoreEstimates size d) :
    h.area ≤ (2 * d) * splitBudget := by
  calc
    h.area ≤ ∑ i, (missing i * h.counts i) * price i := h.area_bound
    _ ≤ ∑ i, (missing i * h.counts i) * splitBudget := by
      exact Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (price_le_budget i)
          (mul_nonneg (missing_positive i).le (h.counts_nonneg i))
    _ = _ := by rw [← Finset.sum_mul, h.count_deficit]

private theorem cell_square : cellVol ^ 2 = 32 := by
  unfold cellVol
  rw [mul_pow, Real.sq_sqrt (by norm_num)]
  norm_num

private theorem area_endpoint_identity (b n : ℝ) (hb : 0 ≤ b) (hn : 0 ≤ n) :
    (2 * b * splitCoefficient * n^2) *
        Real.sqrt ((2 * b * splitCoefficient * n^2) / (36 * Real.pi)) =
      cellVol * n^3 * theta b := by
  let U : ℝ := 2 * b * splitCoefficient * n^2
  have hK : 0 < 36 * Real.pi := by positivity
  have ha0 := split_coefficient_pos
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have htheta : 0 ≤ theta b :=
    Real.rpow_nonneg (div_nonneg hb split_budget_pos.le) _
  have ha : splitCoefficient^3 = 144 * Real.pi / splitBudget^3 :=
    (eq_div_iff (pow_ne_zero _ (ne_of_gt split_budget_pos))).2
      split_coefficient_cube_mul_budget
  have hsq : (U * Real.sqrt (U / (36 * Real.pi)))^2 = (cellVol * n^3 * theta b)^2 := by
    calc
      (U * Real.sqrt (U / (36 * Real.pi)))^2 = U^3 / (36 * Real.pi) := by
        rw [mul_pow, Real.sq_sqrt (div_nonneg hU hK.le)]
        ring
      _ = 32 * (n^3)^2 * (b / splitBudget)^3 := by
        dsimp [U]
        rw [mul_pow, mul_pow, mul_pow, ha]
        field_simp [ne_of_gt Real.pi_pos, ne_of_gt split_budget_pos]
        ring
      _ = (cellVol * n^3 * theta b)^2 := by
        rw [mul_pow, mul_pow, cell_square, theta_square hb]
  have hleft : 0 ≤ U * Real.sqrt (U / (36 * Real.pi)) := by positivity
  have hright : 0 ≤ cellVol * n^3 * theta b :=
    mul_nonneg (mul_nonneg cell_positive.le (pow_nonneg hn _)) htheta
  exact (pow_left_inj₀ hleft hright (by decide : (2 : ℕ) ≠ 0)).mp hsq

/-- If the positive volume floor is met at an area below the prescribed
endpoint, then both volume floors fit below the value at that endpoint. -/
private theorem volume_at_area_endpoint (A V U F : ℝ)
    (hA : 0 ≤ A) (hU : A ≤ U) (hF : 0 < F)
    (hfloor : F ≤ V - sector * A) (hiso : (36 * Real.pi) * V^2 ≤ A^3) :
    V - sector * A ≤ U * Real.sqrt (U / (36 * Real.pi)) - sector * U := by
  have hK : 0 < 36 * Real.pi := by positivity
  have hU0 := hA.trans hU
  let s := Real.sqrt (U / (36 * Real.pi))
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hV : 0 < V := by
    linarith [mul_nonneg sector_positive.le hA]
  have hvsq : V^2 ≤ (A * s)^2 := by
    have h := mul_le_mul_of_nonneg_left hU (sq_nonneg A)
    rw [mul_pow, Real.sq_sqrt (div_nonneg hU0 hK.le)]
    calc
      V^2 ≤ (A^2 * U) / (36 * Real.pi) := by
        apply (le_div_iff₀ hK).mpr
        nlinarith only [h, hiso]
      _ = A^2 * (U / (36 * Real.pi)) := by ring
  have hv := (pow_le_pow_iff_left₀ hV.le (mul_nonneg hA hs) (by decide : (2 : ℕ) ≠ 0)).mp hvsq
  have hlinear : V - sector * A ≤ (s - sector) * A := by nlinarith only [hv]
  have hsl : 0 ≤ s - sector := by
    by_contra! h
    have := mul_nonpos_of_nonpos_of_nonneg h.le hA
    linarith
  calc
    V - sector * A ≤ (s - sector) * A := hlinear
    _ ≤ (s - sector) * U := mul_le_mul_of_nonneg_left hU hsl
    _ = U * Real.sqrt (U / (36 * Real.pi)) - sector * U := by dsimp [s]; ring

theorem normalize_core_estimates {size d n : ℝ} (h : CoreEstimates size d)
    (hn : 0 < n) (hsize : n^3 = size) (hd : d ≤ splitCoefficient * n^2) :
    ∃ w : DegreeIndex → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧
        zeta ≤ theta (averagePrice w) - splitCoefficient * mu (averagePrice w) / n ∧
        1 ≤ theta (averagePrice w) +
          splitCoefficient * (averageLambda w - mu (averagePrice w)) / n := by
  have hsize0 : 0 < size := hsize ▸ pow_pos hn _
  have hvol : 0 < h.volume := by
    linarith [h.universal_volume, mul_pos dodec_positive hsize0,
      mul_nonneg sector_positive.le h.area_nonneg]
  have harea : 0 < h.area := by
    by_contra! he
    have hz := le_antisymm he h.area_nonneg
    have hi := h.isoperimetric
    rw [hz] at hi
    have hp : 0 < (36 * Real.pi) * h.volume^2 := by positivity
    norm_num at hi
    linarith
  have hbnd := area_le_uniform h
  have hd0 : 0 < d := by
    by_contra! he
    have hz := mul_nonpos_of_nonpos_of_nonneg he split_budget_pos.le
    nlinarith only [hz, hbnd, harea]
  let w : DegreeIndex → ℝ := fun i => missing i * h.counts i / (2 * d)
  have hw (i : DegreeIndex) : 0 ≤ w i :=
    div_nonneg (mul_nonneg (missing_positive i).le (h.counts_nonneg i)) (by positivity)
  have hwSum : ∑ i, w i = 1 := by
    dsimp [w]
    rw [← Finset.sum_div, h.count_deficit, div_self (by positivity)]
  let b := averagePrice w
  have hb : 0 ≤ b := Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (price_nonneg' i)
  have hweighted (f : DegreeIndex → ℝ) :
      ∑ i, (missing i * h.counts i) * f i = (2 * d) * ∑ i, w i * f i := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    dsimp [w]
    field_simp [ne_of_gt hd0]
  have hareaU : h.area ≤ 2 * b * splitCoefficient * n^2 := by
    calc
      h.area ≤ ∑ i, (missing i * h.counts i) * price i := h.area_bound
      _ = (2 * d) * b := hweighted price
      _ = (2 * b) * d := by ring
      _ ≤ (2 * b) * (splitCoefficient * n^2) :=
        mul_le_mul_of_nonneg_left hd (by positivity)
      _ = _ := by ring
  have hzeta : 0 ≤ 1 - zeta := by
    unfold zeta
    rw [sub_nonneg, div_le_one cell_positive]
    exact dodec_le_cell
  have hAvg : 0 ≤ averageLambda w := by
    apply Finset.sum_nonneg
    intro i _
    exact mul_nonneg (hw i)
      (mul_nonneg hzeta (div_nonneg (by positivity) (missing_positive i).le))
  have hcountScale : (cellVol - dodecVol) * cellCountBound h.counts =
      cellVol * (d * averageLambda w) := by
    unfold cellCountBound averageLambda
    rw [Finset.sum_div, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    dsimp [w, lambda, zeta, missing]
    have hi : (6 : ℝ) - i.val ≠ 0 := ne_of_gt (missing_positive i)
    field_simp [hi, ne_of_gt cell_positive, ne_of_gt hd0]
  have hcountUpper : (cellVol - dodecVol) * cellCountBound h.counts ≤
      (cellVol * size) * (splitCoefficient * averageLambda w / n) := by
    rw [hcountScale]
    calc
      cellVol * (d * averageLambda w) ≤ cellVol * ((splitCoefficient * n^2) * averageLambda w) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hd hAvg) cell_positive.le
      _ = _ := by
        rw [← hsize]
        field_simp [hn.ne']
  have hv :=
    volume_at_area_endpoint h.area h.volume _ _ h.area_nonneg hareaU
      (mul_pos dodec_positive hsize0) h.universal_volume h.isoperimetric
  rw [area_endpoint_identity b n hb hn.le, hsize] at hv
  have hsec : sector * (2 * b * splitCoefficient * n^2) =
      (cellVol * size) * (splitCoefficient * mu b / n) := by
    rw [← hsize]
    unfold mu
    field_simp [hn.ne', ne_of_gt cell_positive]
  rw [hsec, ← mul_sub] at hv
  have hscaled : 0 < cellVol * size := mul_pos cell_positive hsize0
  have hzetaScale : (cellVol * size) * zeta = dodecVol * size := by
    unfold zeta
    field_simp [ne_of_gt cell_positive]
  refine ⟨w, hw, hwSum, ?_, ?_⟩
  · apply (mul_le_mul_iff_of_pos_left hscaled).mp
    rw [hzetaScale]
    exact h.universal_volume.trans hv
  · apply (mul_le_mul_iff_of_pos_left hscaled).mp
    have hret := h.retained_volume.trans hv
    have hnorm : theta b + splitCoefficient * (averageLambda w - mu b) / n =
        (theta b - splitCoefficient * mu b / n) + splitCoefficient * averageLambda w / n := by
      ring
    change (cellVol * size) * 1 ≤
      (cellVol * size) * (theta b + splitCoefficient * (averageLambda w - mu b) / n)
    rw [hnorm, mul_add, mul_one]
    linarith only [hret, hcountUpper]

open Classical in
/-- The number of sites of degree \(6+i\) in the remaining packing. -/
def degreeCounts (X : Finset Pt) (i : DegreeIndex) : ℝ :=
  ((X.filter (fun x => contactDegree X x = 6 + i.val)).card : ℝ)

/-- The manuscript's estimates on an actual nonempty six-core.
The deficit identity uses the kissing bound: degrees range from six through
twelve, and degree twelve contributes zero to the handshake sum. -/
def PhysicalCoreGeometry : Prop :=
  ∀ X : Finset Pt, UnitSeparated X → X.Nonempty → SixCore X →
    ∃ data : CoreEstimates X.card (deficit X), data.counts = degreeCounts X

theorem normalized_of_physical (h : PhysicalCoreGeometry) : NormalizedCoreGeometry := by
  intro X hX hne h6 hsmall
  let n := (X.card : ℝ) ^ (1 / 3 : ℝ)
  have hcard : 0 < (X.card : ℝ) := by exact_mod_cast hne.card_pos
  have hn : 0 < n := Real.rpow_pos_of_pos hcard _
  have hcube : n^3 = (X.card : ℝ) := by
    dsimp [n]
    rw [← Real.rpow_mul_natCast hcard.le]
    norm_num
  have hsquare : n^2 = sizePower X.card := by
    dsimp [n, sizePower]
    rw [← Real.rpow_mul_natCast hcard.le]
    congr 1
    norm_num
  obtain ⟨data, _⟩ := h X hX hne h6
  exact normalize_core_estimates data hn hcube (hsquare.symm ▸ hsmall)

/-- The two physical bounds already exclude a deficit of at most \(M+10\)
on cores of size seven through twelve. -/
theorem small_core_of_estimates {size d : ℝ} (h : CoreEstimates size d)
    (h7 : 7 ≤ size) (h12 : size ≤ 12) : size + 10 < d := by
  by_contra! he
  let U := 2 * (size + 10) * splitBudget
  have hsize : 0 < size := by linarith
  have hA : h.area ≤ U :=
    (area_le_uniform h).trans
      (mul_le_mul_of_nonneg_right (by linarith) split_budget_pos.le)
  have hU84 : U ≤ 84 := by
    dsimp [U, splitBudget]
    linarith only [h12]
  have hscale : U ≤ 9.25 * size := by
    dsimp [U, splitBudget]
    linarith only [h7]
  have hK : 0 < 36 * Real.pi := by positivity
  have hs : Real.sqrt (U / (36 * Real.pi)) ≤ 0.863 := by
    apply Real.sqrt_le_iff.mpr
    constructor
    · norm_num
    · apply (div_le_iff₀ hK).mpr
      have hpi := Real.pi_gt_d20
      linarith only [hU84, hpi]
  have hk : (0.264 : ℝ) ≤ sector := by norm_num [sector]
  have hu := volume_at_area_endpoint h.area h.volume U _ h.area_nonneg hA
    (mul_pos dodec_positive hsize) h.universal_volume h.isoperimetric
  have hlin :
      U * Real.sqrt (U / (36 * Real.pi)) - sector * U ≤ (0.599 : ℝ) * U := by
    have hcoeff : Real.sqrt (U / (36 * Real.pi)) - sector ≤ 0.599 := by linarith
    have hh := mul_le_mul_of_nonneg_right hcoeff (h.area_nonneg.trans hA)
    nlinarith only [hh]
  have hstrict : (0.599 : ℝ) * (9.25 * size) < 5.55 * size := by
    nlinarith only [hsize]
  have hlower := mul_le_mul_of_nonneg_right dodec_lower hsize.le
  have hupper := mul_le_mul_of_nonneg_left hscale (by norm_num : (0 : ℝ) ≤ 0.599)
  exact (not_lt_of_ge (hlower.trans (h.universal_volume.trans (hu.trans (hlin.trans hupper)))))
    hstrict

theorem small_core_of_physical (h : PhysicalCoreGeometry) : SmallCoreGeometry := by
  intro X hX h6 h7 h12
  have hne : X.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨data, _⟩ := h X hX hne h6
  exact (small_core_of_estimates data (by exact_mod_cast h7) (by exact_mod_cast h12)).le

theorem all_cardinality_of_physical (h : PhysicalCoreGeometry)
    (X : Finset Pt) (hX : UnitSeparated X) (hne : X.Nonempty) :
    splitCoefficient * sizePower X.card < deficit X :=
  all_cardinality_of_geometry (normalized_of_physical h) (small_core_of_physical h) X hX hne

theorem all_cardinality_weak_of_physical (h : PhysicalCoreGeometry)
    (X : Finset Pt) (hX : UnitSeparated X) :
    splitCoefficient * sizePower X.card ≤ deficit X := by
  rcases X.eq_empty_or_nonempty with h0 | hne
  · subst X
    simp [sizePower, deficit, orderedContacts,
      Real.zero_rpow (show (2 / 3 : ℝ) ≠ 0 by norm_num)]
  · exact (all_cardinality_of_physical h X hX hne).le

/-- The all-cardinality estimate also gives the asymptotic lower bound. -/
theorem coefficient_lower_bound_of_physical (h : PhysicalCoreGeometry) :
    DeficitLowerBound splitCoefficient :=
  coefficient_lower_bound_of_geometry (normalized_of_physical h) (small_core_of_physical h)

#print axioms coefficient_lower_bound_of_physical
#print axioms normalize_core_estimates
#print axioms small_core_of_estimates
#print axioms all_cardinality_of_physical
#print axioms all_cardinality_weak_of_physical

end
end Erdos1084.PaperBUniform
