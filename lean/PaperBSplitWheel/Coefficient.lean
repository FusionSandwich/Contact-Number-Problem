import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Exact arithmetic for the coefficient used by the split-wheel proof. -/
namespace Erdos1084.PaperBSplitWheel
noncomputable section

def splitBudget : ℝ := 37807/20000
def splitCoefficient : ℝ := (1152*Real.pi)^((1:ℝ)/3)/(2*splitBudget)

theorem split_budget_pos : 0 < splitBudget := by
  norm_num [splitBudget]

theorem split_coefficient_pos : 0 < splitCoefficient := by
  unfold splitCoefficient
  have H := split_budget_pos
  positivity

theorem split_coefficient_cube_mul_budget :
    splitCoefficient^3*splitBudget^3 = 144*Real.pi := by
  have HB : splitBudget ≠ 0 := ne_of_gt split_budget_pos
  have Hroot : ((1152*Real.pi)^((1:ℝ)/3))^3=1152*Real.pi := by
    rw [←Real.rpow_mul_natCast (show 0≤1152*Real.pi by positivity)]
    norm_num
  unfold splitCoefficient
  rw [div_pow,Hroot]
  field_simp [HB]
  ring

private theorem cube_mono_nonnegative (a b : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a ≤ b) : a^3 ≤ b^3 := by
  have HP : 0 ≤ b^2+a*b+a^2 :=
    add_nonneg (add_nonneg (sq_nonneg b) (mul_nonneg ha hb)) (sq_nonneg a)
  have H := mul_nonneg (sub_nonneg.mpr hab) HP
  nlinarith only [H]

theorem split_coefficient_lower :
    (4.06095864295503585391 : ℝ) < splitCoefficient := by
  have Hnum : (4.06095864295503585391 : ℝ)^3*splitBudget^3 <
      144*(3.14159265358979323846 : ℝ) := by norm_num [splitBudget]
  by_contra Hbad
  have Hle : splitCoefficient ≤ (4.06095864295503585391 : ℝ) := le_of_not_gt Hbad
  have Hcube := cube_mono_nonnegative splitCoefficient (4.06095864295503585391 : ℝ)
    split_coefficient_pos.le (by norm_num) Hle
  have H := mul_le_mul_of_nonneg_right Hcube (pow_nonneg split_budget_pos.le 3)
  rw [split_coefficient_cube_mul_budget] at H
  have Hpi := Real.pi_gt_d20
  nlinarith only [Hnum,H,Hpi]

theorem split_coefficient_upper :
    splitCoefficient < (4.06095864295503585398 : ℝ) := by
  have Hnum : 144*(3.14159265358979323847 : ℝ) <
      (4.06095864295503585398 : ℝ)^3*splitBudget^3 := by norm_num [splitBudget]
  by_contra Hbad
  have Hle : (4.06095864295503585398 : ℝ) ≤ splitCoefficient := le_of_not_gt Hbad
  have Hcube := cube_mono_nonnegative (4.06095864295503585398 : ℝ) splitCoefficient
    (by norm_num) split_coefficient_pos.le Hle
  have H := mul_le_mul_of_nonneg_right Hcube (pow_nonneg split_budget_pos.le 3)
  rw [split_coefficient_cube_mul_budget] at H
  have Hpi := Real.pi_lt_d20
  nlinarith only [Hnum,H,Hpi]

#print axioms split_coefficient_cube_mul_budget
#print axioms split_coefficient_lower
#print axioms split_coefficient_upper
end
end Erdos1084.PaperBSplitWheel
