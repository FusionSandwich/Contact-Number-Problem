import Mathlib.Algebra.BigOperators.Field
import PaperBSplitWheel.Coefficient
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Tactic.FinCases

/-! Exact degree prices and the finite endpoint transfer in Paper B. -/

namespace Erdos1084.PaperBUniform

open BigOperators PaperBSplitWheel
noncomputable section

abbrev DegreeIndex := Fin 6

def price (i : DegreeIndex) : ℝ :=
  ![1.89035, 1.89, 1.873010, 1.832564, 1.832552, 1.8824] i

def thetaBound (i : DegreeIndex) : ℝ :=
  ![1, 0.999722287, 0.986272245, 0.954498816, 0.954489440, 0.993698282] i

def theta (b : ℝ) : ℝ := (b / splitBudget) ^ (3 / 2 : ℝ)

def cellVol : ℝ := 4 * Real.sqrt 2
def dodecVol : ℝ := Real.sqrt (13000 - 5800 * Real.sqrt 5)
def zeta : ℝ := dodecVol / cellVol
def sector : ℝ := (1.58731^3 - 1.259^3) / (3 * 1.58731^2)
def mu (b : ℝ) : ℝ := (2 * sector / cellVol) * b
def lambda (i : DegreeIndex) : ℝ := (1 - zeta) * (((i.val : ℝ) + 8) / (6 - i.val))

def cutoff : ℝ := 38
def highCutoff : ℝ := 46

private def zetaLower : ℝ := 0.9811621059
private def muLower (i : DegreeIndex) : ℝ := (2 * sector / 5.6568542495) * price i
private def lambdaUpper (i : DegreeIndex) : ℝ :=
  (1 - zetaLower) * (((i.val : ℝ) + 8) / (6 - i.val))
private def coeffLower : ℝ := 4.06095864295503585391
private def coeffUpper : ℝ := 4.06095864295503585398

private theorem price_pos (i : DegreeIndex) : 0 < price i := by
  fin_cases i <;> norm_num [price]

private theorem sector_pos : 0 < sector := by norm_num [sector]

private theorem cellVol_pos : 0 < cellVol := by unfold cellVol; positivity

private theorem cellVol_le : cellVol ≤ 5.6568542495 := by
  have h : Real.sqrt 2 ≤ (1.414213562375 : ℝ) := by
    apply Real.sqrt_le_iff.mpr
    norm_num
  unfold cellVol
  linarith

private theorem dodecVol_ge : (5.55029102850 : ℝ) ≤ dodecVol := by
  have h : Real.sqrt 5 ≤ (2.2360679774997897 : ℝ) := by
    apply Real.sqrt_le_iff.mpr
    norm_num
  unfold dodecVol
  apply Real.le_sqrt_of_sq_le
  nlinarith only [h]

private theorem zeta_ge : zetaLower ≤ zeta := by
  unfold zeta
  apply (le_div_iff₀ cellVol_pos).mpr
  calc
    zetaLower * cellVol ≤ zetaLower * 5.6568542495 :=
      mul_le_mul_of_nonneg_left cellVol_le (by norm_num [zetaLower])
    _ ≤ 5.55029102850 := by norm_num [zetaLower]
    _ ≤ dodecVol := dodecVol_ge

private theorem mu_ge (i : DegreeIndex) : muLower i ≤ mu (price i) := by
  unfold muLower mu
  apply mul_le_mul_of_nonneg_right _ (price_pos i).le
  exact div_le_div_of_nonneg_left (mul_nonneg (by norm_num) sector_pos.le)
    cellVol_pos cellVol_le

private theorem lambda_le (i : DegreeIndex) : lambda i ≤ lambdaUpper i := by
  have hi : (i.val : ℝ) < 6 := by exact_mod_cast i.isLt
  unfold lambda lambdaUpper
  apply mul_le_mul_of_nonneg_right (by linarith [zeta_ge])
  exact div_nonneg (by positivity) (by linarith)

theorem theta_square {b : ℝ} (hb : 0 ≤ b) :
    theta b ^ (2 : ℕ) = (b / splitBudget) ^ (3 : ℕ) := by
  unfold theta
  rw [← Real.rpow_mul_natCast (div_nonneg hb split_budget_pos.le)]
  have he : (3 / 2 : ℝ) * (↑(2 : ℕ) : ℝ) = (↑(3 : ℕ) : ℝ) := by norm_num
  rw [he, Real.rpow_natCast]

private theorem theta_le (i : DegreeIndex) : theta (price i) ≤ thetaBound i := by
  have hge : 0 ≤ theta (price i) := by
    unfold theta
    exact Real.rpow_nonneg (div_nonneg (price_pos i).le split_budget_pos.le) _
  have hnum : 0 ≤ thetaBound i ∧ (price i / splitBudget)^3 ≤ (thetaBound i)^2 := by
    fin_cases i <;> norm_num [price, thetaBound, splitBudget]
  have hs := theta_square (price_pos i).le
  by_contra! h
  have hh : 0 < (theta (price i) - thetaBound i) * (theta (price i) + thetaBound i) :=
    mul_pos (sub_pos.mpr h) (by linarith [hnum.1])
  nlinarith only [hh, hs, hnum.2]

private theorem endpoint_numbers (i : DegreeIndex) :
    thetaBound i ≤ 1 ∧
    0 < muLower i ∧
    cutoff * (thetaBound i - zetaLower) < coeffLower * muLower i ∧
    coeffLower * (lambdaUpper i - muLower i) < highCutoff * (1 - thetaBound i) ∧
    coeffUpper * (lambdaUpper i - muLower i) < highCutoff * (1 - thetaBound i) := by
  fin_cases i <;>
    norm_num [thetaBound, price, cutoff, highCutoff, coeffLower, coeffUpper, muLower,
      lambdaUpper, zetaLower, sector]

theorem low_degree_endpoint (i : DegreeIndex) (n : ℝ) (hn : 0 < n) (hc : n ≤ cutoff) :
    n * (theta (price i) - zeta) < splitCoefficient * mu (price i) := by
  obtain ⟨_, hmu, hlow, _, _⟩ := endpoint_numbers i
  have hmul : coeffLower * muLower i ≤ splitCoefficient * mu (price i) :=
    mul_le_mul (le_of_lt split_coefficient_lower) (mu_ge i) hmu.le split_coefficient_pos.le
  by_cases hsign : 0 ≤ thetaBound i - zetaLower
  · exact calc
      n * (theta (price i) - zeta) ≤ n * (thetaBound i - zetaLower) :=
        mul_le_mul_of_nonneg_left (by linarith [theta_le i, zeta_ge]) hn.le
      _ ≤ cutoff * (thetaBound i - zetaLower) := mul_le_mul_of_nonneg_right hc hsign
      _ < coeffLower * muLower i := hlow
      _ ≤ splitCoefficient * mu (price i) := hmul
  · have hnegative : theta (price i) - zeta ≤ 0 := by
      linarith [theta_le i, zeta_ge]
    have hmu' : 0 < mu (price i) := lt_of_lt_of_le hmu (mu_ge i)
    exact lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos hn.le hnegative)
      (mul_pos split_coefficient_pos hmu')

theorem high_degree_endpoint (i : DegreeIndex) (n : ℝ) (hn : highCutoff ≤ n) :
    splitCoefficient * (lambda i - mu (price i)) < n * (1 - theta (price i)) := by
  obtain ⟨hbound, _, _, hlo, hhi⟩ := endpoint_numbers i
  have hsl : splitCoefficient * (lambda i - mu (price i)) ≤
      splitCoefficient * (lambdaUpper i - muLower i) :=
    mul_le_mul_of_nonneg_left (by linarith [lambda_le i, mu_ge i]) split_coefficient_pos.le
  have hendpoint : splitCoefficient * (lambdaUpper i - muLower i) <
      highCutoff * (1 - thetaBound i) := by
    by_cases hsign : 0 ≤ lambdaUpper i - muLower i
    · exact lt_of_le_of_lt
        (mul_le_mul_of_nonneg_right (le_of_lt split_coefficient_upper) hsign) hhi
    · exact lt_of_le_of_lt
        (mul_le_mul_of_nonpos_right (le_of_lt split_coefficient_lower) (by linarith)) hlo
  have hn' : 0 ≤ n := le_trans (by norm_num [highCutoff]) hn
  exact calc
    splitCoefficient * (lambda i - mu (price i))
        ≤ splitCoefficient * (lambdaUpper i - muLower i) := hsl
    _ < highCutoff * (1 - thetaBound i) := hendpoint
    _ ≤ n * (1 - thetaBound i) := mul_le_mul_of_nonneg_right hn (sub_nonneg.mpr hbound)
    _ ≤ n * (1 - theta (price i)) :=
      mul_le_mul_of_nonneg_left (by linarith [theta_le i]) hn'

def averagePrice (w : DegreeIndex → ℝ) : ℝ := ∑ i, w i * price i
def averageLambda (w : DegreeIndex → ℝ) : ℝ := ∑ i, w i * lambda i

private theorem middle_numbers (i : DegreeIndex) :
    let a := 9 * lambdaUpper i - 20 * muLower i
    let b := 11 * zetaLower + 9 - 20 * thetaBound i
    coeffLower * a < cutoff * b ∧ coeffUpper * a < cutoff * b ∧
      coeffLower * a < highCutoff * b ∧ coeffUpper * a < highCutoff * b := by
  fin_cases i <;>
    norm_num [thetaBound, price, cutoff, highCutoff, coeffLower, coeffUpper, muLower,
      lambdaUpper, zetaLower, sector]

private theorem middle_degree_endpoint (i : DegreeIndex) (n : ℝ) (hn : 0 < n)
    (hlo : cutoff ≤ n) (hhi : n ≤ highCutoff) :
    splitCoefficient * (9 * lambda i - 20 * mu (price i)) <
      n * (11 * zeta + 9 - 20 * theta (price i)) := by
  let a := 9 * lambdaUpper i - 20 * muLower i
  let b := 11 * zetaLower + 9 - 20 * thetaBound i
  obtain ⟨hl₁, hl₂, hh₁, hh₂⟩ := middle_numbers i
  have endpoint (s : ℝ) (h₁ : coeffLower * a < s * b)
      (h₂ : coeffUpper * a < s * b) : splitCoefficient * a < s * b := by
    by_cases ha : 0 ≤ a
    · exact lt_of_le_of_lt
        (mul_le_mul_of_nonneg_right (le_of_lt split_coefficient_upper) ha) h₂
    · exact lt_of_le_of_lt
        (mul_le_mul_of_nonpos_right (le_of_lt split_coefficient_lower)
          (le_of_not_ge ha)) h₁
  have hlinear : splitCoefficient * a < n * b := by
    by_cases hb : 0 ≤ b
    · exact lt_of_lt_of_le (endpoint cutoff hl₁ hl₂)
        (mul_le_mul_of_nonneg_right hlo hb)
    · exact lt_of_lt_of_le (endpoint highCutoff hh₁ hh₂)
        (mul_le_mul_of_nonpos_right hhi (le_of_not_ge hb))
  have ha : 9 * lambda i - 20 * mu (price i) ≤ a := by
    dsimp [a]
    linarith only [lambda_le i, mu_ge i]
  have hb : b ≤ 11 * zeta + 9 - 20 * theta (price i) := by
    dsimp [b]
    linarith only [zeta_ge, theta_le i]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left ha split_coefficient_pos.le)
    (lt_of_lt_of_le hlinear (mul_le_mul_of_nonneg_left hb hn.le))

private theorem theta_average_le (w : DegreeIndex → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1) :
    theta (averagePrice w) ≤ ∑ i, w i * theta (price i) := by
  have hj := (convexOn_rpow (p := (3/2 : ℝ)) (by norm_num)).map_sum_le
    (t := Finset.univ) (w := w) (p := fun i => price i / splitBudget)
    (fun i _ => hw i) hsum (fun i _ => div_nonneg (price_pos i).le split_budget_pos.le)
  unfold theta averagePrice
  rw [Finset.sum_div]
  simp only [smul_eq_mul] at hj
  simpa only [mul_div_assoc] using hj

private theorem strict_average (w f : DegreeIndex → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hsum : ∑ i, w i = 1) {bound : ℝ} (h : ∀ i, f i < bound) :
    ∑ i, w i * f i < bound := by
  obtain ⟨i, hi⟩ : ∃ i, 0 < w i := by
    by_contra! hnone
    have hel : ∀ i, w i = 0 := fun i => le_antisymm (hnone i) (hw i)
    simp [hel] at hsum
  calc
    ∑ i, w i * f i < ∑ i, w i * bound :=
      Finset.sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_left (h j).le (hw j))
        ⟨i, Finset.mem_univ i, mul_lt_mul_of_pos_left (h i) hi⟩
    _ = bound := by rw [← Finset.sum_mul, hsum, one_mul]

/-- The two dimensionless inequalities derived by the manuscript's area and
volume argument are incompatible for every positive finite cube-root size. -/
theorem normalized_core_contradiction (n : ℝ) (hn : 0 < n) (w : DegreeIndex → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1)
    (hfloor : zeta ≤ theta (averagePrice w) - splitCoefficient * mu (averagePrice w) / n)
    (hretained : 1 ≤ theta (averagePrice w) +
      splitCoefficient * (averageLambda w - mu (averagePrice w)) / n) : False := by
  have hj := theta_average_le w hw hsum
  have hmu : ∑ i, w i * mu (price i) = mu (averagePrice w) := by
    unfold mu averagePrice
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  by_cases hc : n ≤ cutoff
  · have ha := strict_average w (fun i => n * (theta (price i) - zeta) -
      splitCoefficient * mu (price i)) hw hsum (bound := 0)
      (fun i => sub_neg.mpr (low_degree_endpoint i n hn hc))
    have hline : (∑ i, w i * (n * (theta (price i) - zeta) -
        splitCoefficient * mu (price i))) =
        n * ((∑ i, w i * theta (price i)) - zeta) - splitCoefficient * mu (averagePrice w) := by
      rw [← hmu]
      simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
      rw [← Finset.sum_mul, hsum, one_mul]
      simp only [mul_left_comm (w _)]
    rw [hline] at ha
    have hscaled := (div_le_iff₀ hn).mp (show
      splitCoefficient * mu (averagePrice w) / n ≤ theta (averagePrice w) - zeta by linarith)
    nlinarith only [ha, hscaled, mul_le_mul_of_nonneg_left hj hn.le]
  · have hret := (le_div_iff₀ hn).mp (show
      1 - theta (averagePrice w) ≤ splitCoefficient * (averageLambda w -
        mu (averagePrice w)) / n by linarith)
    by_cases hhi : highCutoff ≤ n
    · have ha := strict_average w (fun i => splitCoefficient * (lambda i - mu (price i)) -
        n * (1 - theta (price i))) hw hsum (bound := 0)
        (fun i => sub_neg.mpr (high_degree_endpoint i n hhi))
      have hline : (∑ i, w i * (splitCoefficient * (lambda i - mu (price i)) -
          n * (1 - theta (price i)))) =
          splitCoefficient * (averageLambda w - mu (averagePrice w)) -
            n * (1 - ∑ i, w i * theta (price i)) := by
        rw [← hmu]
        unfold averageLambda
        simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, mul_one]
        rw [← Finset.sum_mul, hsum, one_mul]
        simp only [mul_left_comm (w _)]
      rw [hline] at ha
      nlinarith only [ha, hret, mul_le_mul_of_nonneg_left hj hn.le]
    · have ha := strict_average w (fun i =>
        splitCoefficient * (9 * lambda i - 20 * mu (price i)) -
          n * (11 * zeta + 9 - 20 * theta (price i))) hw hsum (bound := 0)
        (fun i => sub_neg.mpr (middle_degree_endpoint i n hn (le_of_not_ge hc)
          (le_of_not_ge hhi)))
      have hline :
          (∑ i, w i * (splitCoefficient * (9 * lambda i - 20 * mu (price i)) -
            n * (11 * zeta + 9 - 20 * theta (price i)))) =
          splitCoefficient * (9 * averageLambda w - 20 * mu (averagePrice w)) -
            n * (11 * zeta + 9 - 20 * ∑ i, w i * theta (price i)) := by
        calc
          _ = ∑ i, (splitCoefficient * (9 * (w i * lambda i) - 20 * (w i * mu (price i))) -
                n * ((11 * zeta + 9) * w i - 20 * (w i * theta (price i)))) :=
            Finset.sum_congr rfl (fun i _ => by ring)
          _ = _ := by
            simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, averageLambda, hmu, hsum, mul_one]
      rw [hline] at ha
      have hfirst := (div_le_iff₀ hn).mp (show
        splitCoefficient * mu (averagePrice w) / n ≤ theta (averagePrice w) - zeta by linarith)
      nlinarith only [ha, hret, hfirst, mul_le_mul_of_nonneg_left hj hn.le]

#print axioms theta_square
#print axioms normalized_core_contradiction

end
end Erdos1084.PaperBUniform
