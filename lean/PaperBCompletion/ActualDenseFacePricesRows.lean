import PaperBCompletion.ActualDenseBudgetNumerics
import PaperBCompletion.ActualFaceAreaFloorNumerics
import Chain3D.PaperBFaceRows
import Mathlib.Tactic.FinCases

/-! OFFLINE UNQUALIFIED. Exact consumers of the SAME35 public recovered
face-row theorems. Fin indices preserve distinct original labels even when
several lengths are equal. No geometric area, price or certificate is admitted. -/
namespace Erdos1084.PaperBCompletion
open Erdos1084.Chain3D.PaperB Classical
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 600000

/-- The marked seven-vertex hexagon retains its existing COARSE price.
The other34 targets use the candidate B and REAL subtraction. -/
def actualDenseFacePricesTarget (row : ℕ×List ℕ) : ℝ :=
  if row=(7,[6]) then 384917/40000 else (9515939/5000000)*(12-(row.1:ℝ))

theorem actualDenseFacePrices_row_lengths (row : ℕ×List ℕ)
    (hrow : row∈actualDenseNumericRows) :
    ∀i : Fin row.2.length,4≤row.2.get i ∧ row.2.get i≤7 := by
  simp only [actualDenseNumericRows,List.mem_cons,List.mem_nil_iff,or_false] at hrow
  rcases hrow with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals
    intro i
    fin_cases i <;> norm_num

/-- Generic scalar consumer; ALL actual premises are constructed in Data/Main.
The physical factor is the ONE factor already present in each public PR row. -/
theorem actualDenseFacePrices_apply_row (row : ℕ×List ℕ)
    (hrow : row∈actualDenseNumericRows) (A Z : Fin row.2.length→ℝ)
    (hbudget : (∑i,A i)≤actualDenseRationalBudget row)
    (hfloor : ∀i,actualFaceAreaFloor (row.2.get i)≤A i)
    (hz : ∀i,0≤Z i)
    (henv : ∀i,Z i≤min
      (rationalFaceEnvelope (12757759077/15625000000)
        (actualFaceAffineIntercept (row.2.get i)) 0 (A i))
      (rationalFaceEnvelope (12757759077/15625000000)
        (actualFaceCurvedIntercept (row.2.get i))
        (229228166653/1000000000000) (A i))) :
    (158731/100000:ℝ)^2*(∑i,holePhi paperBFaceEpsilon (Z i))≤
      actualDenseFacePricesTarget row := by
  simp only [actualDenseNumericRows,List.mem_cons,List.mem_nil_iff,or_false] at hrow
  rcases hrow with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals dsimp only [Prod.snd, List.length_cons, List.length_nil] at A Z hbudget hfloor hz henv ⊢
  · -- Original row 7 / [4]; distinct Fin labels retained.
    have H := face_row_7_4 (A 0) (Z 0)
      (by simpa [actualDenseRationalBudget,Fin.sum_univ_succ,add_assoc] using hbudget)
      (by simpa [actualFaceAreaFloor] using hfloor 0) (hz 0)
      (by simpa [actualFaceAffineIntercept,actualFaceCurvedIntercept] using henv 0)
    convert H using 1 <;> norm_num [Fin.sum_univ_succ,actualDenseFacePricesTarget,add_assoc]
  · -- Original row 7 / [4, 4]; distinct Fin labels retained.
    have H := face_row_7_4_4 (A 0) (A 1) (Z 0) (Z 1)
      (by simpa [actualDenseRationalBudget,Fin.sum_univ_succ,add_assoc] using hbudget)
      (by simpa [actualFaceAreaFloor] using hfloor 0) (hz 0)
      (by simpa [actualFaceAffineIntercept,actualFaceCurvedIntercept] using henv 0)
      (by simpa [actualFaceAreaFloor] using hfloor 1) (hz 1)
      (by simpa [actualFaceAffineIntercept,actualFaceCurvedIntercept] using henv 1)
    convert H using 1 <;> norm_num [Fin.sum_univ_succ,actualDenseFacePricesTarget,add_assoc]
  · -- Original row 7 / [5]; distinct Fin labels retained.
    have H := face_row_7_5 (A 0) (Z 0)
      (by simpa [actualDenseRationalBudget,Fin.sum_univ_succ,add_assoc] using hbudget)
      (by simpa [actualFaceAreaFloor] using hfloor 0) (hz 0)
      (by simpa [actualFaceAffineIntercept,actualFaceCurvedIntercept] using henv 0)
    convert H using 1 <;> norm_num [Fin.sum_univ_succ,actualDenseFacePricesTarget,add_assoc]
  · -- Original row 7 / [4, 4, 4]; distinct Fin labels retained.
    have H := face_row_7_4_4_4 (A 0) (A 1) (A 2) (Z 0) (Z 1) (Z 2)
      (by simpa [actualDenseRationalBudget,Fin.sum_univ_succ,add_assoc] using hbudget)
      (by simpa [actualFaceAreaFloor] using hfloor 0) (hz 0)
      (by simpa [actualFaceAffineIntercept,actualFaceCurvedIntercept] using henv 0)
      (by simpa [actualFaceAreaFloor] using hfloor 1) (hz 1)
      (by simpa [actualFaceAffineIntercept,actualFaceCurvedIntercept] using henv 1)
      (by simpa [actualFaceAreaFloor] using hfloor 2) (hz 2)
      (by simpa [actualFaceAffineIntercept,actualFaceCurvedIntercept] using henv 2)
    convert H using 1 <;> norm_num [Fin.sum_univ_succ,actualDenseFacePricesTarget,add_assoc]
  · -- Original row 7 / [4, 5]; distinct Fin labels retained.
    have H := face_row_7_4_5 (A 0) (A 1) (Z 0) (Z 1)
      (by simpa [actualDenseRationalBudget,Fin.sum_univ_succ,add_assoc] using hbudget)
      (by simpa [actualFaceAreaFloor] using hfloor 0) (hz 0)
      (by simpa [actualFaceAffineIntercept,actualFaceCurvedIntercept] using henv 0)
      (by simpa [actualFaceAreaFloor] using hfloor 1) (hz 1)
      (by simpa [actualFaceAffineIntercept,actualFaceCurvedIntercept] using henv 1)
    convert H using 1 <;> norm_num [Fin.sum_univ_succ,actualDenseFacePricesTarget,add_assoc]
  · -- Original row 7 / [6]; distinct Fin labels retained.
    have H := face_row_7_6 (A 0) (Z 0)
      (by simpa [actualDenseRationalBudget,Fin.sum_univ_succ,add_assoc] using hbudget)
      (by simpa [actualFaceAreaFloor] using hfloor 0) (hz 0)
      (by
        have HE := (henv 0).trans (min_le_left _ _)
        simpa [actualFaceAffineIntercept] using HE)
    convert H using 1 <;> norm_num [Fin.sum_univ_succ,actualDenseFacePricesTarget,add_assoc]
  · -- Original row 8 / [4]; distinct Fin labels retained.
    have H := face_row_8_4 (A 0) (Z 0)
      (by simpa [actualDenseRationalBudget,Fin.sum_univ_succ,add_assoc] using hbudget)
      (by simpa [actualFaceAreaFloor] using hfloor 0) (hz 0)
      (by simpa [actualFaceAffineIntercept,actualFaceCurvedIntercept] using henv 0)
    convert H using 1 <;> norm_num [Fin.sum_univ_succ,actualDenseFacePricesTarget,add_assoc]
  · -- Original row 8 / [4, 4]; distinct Fin labels retained.
    have H := face_row_8_4_4 (A 0) (A 1) (Z 0) (Z 1)
      (by simpa [actualDenseRationalBudget,Fin.sum_univ_succ,add_assoc] using hbudget)
      (by simpa [actualFaceAreaFloor] using hfloor 0) (hz 0)
      (by simpa [actualFaceAffineIntercept,actualFaceCurvedIntercept] using henv 0)
      (by simpa [actualFaceAreaFloor] using hfloor 1) (hz 1)
      (by simpa [actualFaceAffineIntercept,actualFaceCurvedIntercept] using henv 1)
    convert H using 1 <;> norm_num [Fin.sum_univ_succ,actualDenseFacePricesTarget,add_assoc]
  · -- Original row 8 / [5]; distinct Fin labels retained.
    have H := face_row_8_5 (A 0) (Z 0)
      (by simpa [actualDenseRationalBudget,Fin.sum_univ_succ,add_assoc] using hbudget)
      (by simpa [actualFaceAreaFloor] using hfloor 0) (hz 0)
      (by simpa [actualFaceAffineIntercept,actualFaceCurvedIntercept] using henv 0)
    convert H using 1 <;> norm_num [Fin.sum_univ_succ,actualDenseFacePricesTarget,add_assoc]
  · -- Original row 8 / [4, 4, 4]; distinct Fin labels retained.
    have H := face_row_8_4_4_4 (A 0) (A 1) (A 2) (Z 0) (Z 1) (Z 2)
      (by simpa [actualDenseRationalBudget,Fin.sum_univ_succ,add_assoc] using hbudget)
      (by simpa [actualFaceAreaFloor] using hfloor 0) (hz 0)
      (by simpa [actualFaceAffineIntercept,actualFaceCurvedIntercept] using henv 0)
      (by simpa [actualFaceAreaFloor] using hfloor 1) (hz 1)
      (by simpa [actualFaceAffineIntercept,actualFaceCurvedIntercept] using henv 1)
      (by simpa [actualFaceAreaFloor] using hfloor 2) (hz 2)
      (by simpa [actualFaceAffineIntercept,actualFaceCurvedIntercept] using henv 2)
    convert H using 1 <;> norm_num [Fin.sum_univ_succ,actualDenseFacePricesTarget,add_assoc]
  · -- Original row 8 / [4, 5]; distinct Fin labels retained.
    have H := face_row_8_4_5 (A 0) (A 1) (Z 0) (Z 1)
      (by simpa [actualDenseRationalBudget,Fin.sum_univ_succ,add_assoc] using hbudget)
      (by simpa [actualFaceAreaFloor] using hfloor 0) (hz 0)
      (by simpa [actualFaceAffineIntercept,actualFaceCurvedIntercept] using henv 0)
      (by simpa [actualFaceAreaFloor] using hfloor 1) (hz 1)
      (by simpa [actualFaceAffineIntercept,actualFaceCurvedIntercept] using henv 1)
    convert H using 1 <;> norm_num [Fin.sum_univ_succ,actualDenseFacePricesTarget,add_assoc]
  · -- Original row 8 / [6]; distinct Fin labels retained.
    have H := face_row_8_6 (A 0) (Z 0)
      (by simpa [actualDenseRationalBudget,Fin.sum_univ_succ,add_assoc] using hbudget)
      (by simpa [actualFaceAreaFloor] using hfloor 0) (hz 0)
      (by
        have HE := (henv 0).trans (min_le_left _ _)
        simpa [actualFaceAffineIntercept] using HE)
    convert H using 1 <;> norm_num [Fin.sum_univ_succ,actualDenseFacePricesTarget,add_assoc]
  · -- Original row 9 / [4]; distinct Fin labels retained.
    have H := face_row_9_4 (A 0) (Z 0)
      (by simpa [actualDenseRationalBudget,Fin.sum_univ_succ,add_assoc] using hbudget)
      (by simpa [actualFaceAreaFloor] using hfloor 0) (hz 0)
      (by simpa [actualFaceAffineIntercept,actualFaceCurvedIntercept] using henv 0)
    convert H using 1 <;> norm_num [Fin.sum_univ_succ,actualDenseFacePricesTarget,add_assoc]
  · -- Original row 9 / [4, 4]; distinct Fin labels retained.
    have H := face_row_9_4_4 (A 0) (A 1) (Z 0) (Z 1)
      (by simpa [actualDenseRationalBudget,Fin.sum_univ_succ,add_assoc] using hbudget)
      (by simpa [actualFaceAreaFloor] using hfloor 0) (hz 0)
      (by simpa [actualFaceAffineIntercept,actualFaceCurvedIntercept] using henv 0)
      (by simpa [actualFaceAreaFloor] using hfloor 1) (hz 1)
      (by simpa [actualFaceAffineIntercept,actualFaceCurvedIntercept] using henv 1)
    convert H using 1 <;> norm_num [Fin.sum_univ_succ,actualDenseFacePricesTarget,add_assoc]
  · -- Original row 9 / [5]; distinct Fin labels retained.
    have H := face_row_9_5 (A 0) (Z 0)
      (by simpa [actualDenseRationalBudget,Fin.sum_univ_succ,add_assoc] using hbudget)
      (by simpa [actualFaceAreaFloor] using hfloor 0) (hz 0)
      (by simpa [actualFaceAffineIntercept,actualFaceCurvedIntercept] using henv 0)
    convert H using 1 <;> norm_num [Fin.sum_univ_succ,actualDenseFacePricesTarget,add_assoc]
  · -- Original row 9 / [4, 4, 4]; distinct Fin labels retained.
    have H := face_row_9_4_4_4 (A 0) (A 1) (A 2) (Z 0) (Z 1) (Z 2)
      (by simpa [actualDenseRationalBudget,Fin.sum_univ_succ,add_assoc] using hbudget)
      (by simpa [actualFaceAreaFloor] using hfloor 0) (hz 0)
      (by simpa [actualFaceAffineIntercept,actualFaceCurvedIntercept] using henv 0)
      (by simpa [actualFaceAreaFloor] using hfloor 1) (hz 1)
      (by simpa [actualFaceAffineIntercept,actualFaceCurvedIntercept] using henv 1)
      (by simpa [actualFaceAreaFloor] using hfloor 2) (hz 2)
      (by simpa [actualFaceAffineIntercept,actualFaceCurvedIntercept] using henv 2)
    convert H using 1 <;> norm_num [Fin.sum_univ_succ,actualDenseFacePricesTarget,add_assoc]
  · -- Original row 9 / [4, 5]; distinct Fin labels retained.
    have H := face_row_9_4_5 (A 0) (A 1) (Z 0) (Z 1)
      (by simpa [actualDenseRationalBudget,Fin.sum_univ_succ,add_assoc] using hbudget)
      (by simpa [actualFaceAreaFloor] using hfloor 0) (hz 0)
      (by simpa [actualFaceAffineIntercept,actualFaceCurvedIntercept] using henv 0)
      (by simpa [actualFaceAreaFloor] using hfloor 1) (hz 1)
      (by simpa [actualFaceAffineIntercept,actualFaceCurvedIntercept] using henv 1)
    convert H using 1 <;> norm_num [Fin.sum_univ_succ,actualDenseFacePricesTarget,add_assoc]
  · -- Original row 9 / [6]; distinct Fin labels retained.
    have H := face_row_9_6 (A 0) (Z 0)
      (by simpa [actualDenseRationalBudget,Fin.sum_univ_succ,add_assoc] using hbudget)
      (by simpa [actualFaceAreaFloor] using hfloor 0) (hz 0)
      (by
        have HE := (henv 0).trans (min_le_left _ _)
        simpa [actualFaceAffineIntercept] using HE)
    convert H using 1 <;> norm_num [Fin.sum_univ_succ,actualDenseFacePricesTarget,add_assoc]
  · -- Original row 10 / [4]; distinct Fin labels retained.
    have H := face_row_10_4 (A 0) (Z 0)
      (by simpa [actualDenseRationalBudget,Fin.sum_univ_succ,add_assoc] using hbudget)
      (by simpa [actualFaceAreaFloor] using hfloor 0) (hz 0)
      (by simpa [actualFaceAffineIntercept,actualFaceCurvedIntercept] using henv 0)
    convert H using 1 <;> norm_num [Fin.sum_univ_succ,actualDenseFacePricesTarget,add_assoc]
  · -- Original row 10 / [4, 4]; distinct Fin labels retained.
    have H := face_row_10_4_4 (A 0) (A 1) (Z 0) (Z 1)
      (by simpa [actualDenseRationalBudget,Fin.sum_univ_succ,add_assoc] using hbudget)
      (by simpa [actualFaceAreaFloor] using hfloor 0) (hz 0)
      (by simpa [actualFaceAffineIntercept,actualFaceCurvedIntercept] using henv 0)
      (by simpa [actualFaceAreaFloor] using hfloor 1) (hz 1)
      (by simpa [actualFaceAffineIntercept,actualFaceCurvedIntercept] using henv 1)
    convert H using 1 <;> norm_num [Fin.sum_univ_succ,actualDenseFacePricesTarget,add_assoc]
  · -- Original row 10 / [5]; distinct Fin labels retained.
    have H := face_row_10_5 (A 0) (Z 0)
      (by simpa [actualDenseRationalBudget,Fin.sum_univ_succ,add_assoc] using hbudget)
      (by simpa [actualFaceAreaFloor] using hfloor 0) (hz 0)
      (by simpa [actualFaceAffineIntercept,actualFaceCurvedIntercept] using henv 0)
    convert H using 1 <;> norm_num [Fin.sum_univ_succ,actualDenseFacePricesTarget,add_assoc]
  · -- Original row 10 / [4, 4, 4]; distinct Fin labels retained.
    have H := face_row_10_4_4_4 (A 0) (A 1) (A 2) (Z 0) (Z 1) (Z 2)
      (by simpa [actualDenseRationalBudget,Fin.sum_univ_succ,add_assoc] using hbudget)
      (by simpa [actualFaceAreaFloor] using hfloor 0) (hz 0)
      (by simpa [actualFaceAffineIntercept,actualFaceCurvedIntercept] using henv 0)
      (by simpa [actualFaceAreaFloor] using hfloor 1) (hz 1)
      (by simpa [actualFaceAffineIntercept,actualFaceCurvedIntercept] using henv 1)
      (by simpa [actualFaceAreaFloor] using hfloor 2) (hz 2)
      (by simpa [actualFaceAffineIntercept,actualFaceCurvedIntercept] using henv 2)
    convert H using 1 <;> norm_num [Fin.sum_univ_succ,actualDenseFacePricesTarget,add_assoc]
  · -- Original row 10 / [4, 5]; distinct Fin labels retained.
    have H := face_row_10_4_5 (A 0) (A 1) (Z 0) (Z 1)
      (by simpa [actualDenseRationalBudget,Fin.sum_univ_succ,add_assoc] using hbudget)
      (by simpa [actualFaceAreaFloor] using hfloor 0) (hz 0)
      (by simpa [actualFaceAffineIntercept,actualFaceCurvedIntercept] using henv 0)
      (by simpa [actualFaceAreaFloor] using hfloor 1) (hz 1)
      (by simpa [actualFaceAffineIntercept,actualFaceCurvedIntercept] using henv 1)
    convert H using 1 <;> norm_num [Fin.sum_univ_succ,actualDenseFacePricesTarget,add_assoc]
  · -- Original row 10 / [6]; distinct Fin labels retained.
    have H := face_row_10_6 (A 0) (Z 0)
      (by simpa [actualDenseRationalBudget,Fin.sum_univ_succ,add_assoc] using hbudget)
      (by simpa [actualFaceAreaFloor] using hfloor 0) (hz 0)
      (by
        have HE := (henv 0).trans (min_le_left _ _)
        simpa [actualFaceAffineIntercept] using HE)
    convert H using 1 <;> norm_num [Fin.sum_univ_succ,actualDenseFacePricesTarget,add_assoc]
  · -- Original row 11 / [4]; distinct Fin labels retained.
    have H := face_row_11_4 (A 0) (Z 0)
      (by simpa [actualDenseRationalBudget,Fin.sum_univ_succ,add_assoc] using hbudget)
      (by simpa [actualFaceAreaFloor] using hfloor 0) (hz 0)
      (by simpa [actualFaceAffineIntercept,actualFaceCurvedIntercept] using henv 0)
    convert H using 1 <;> norm_num [Fin.sum_univ_succ,actualDenseFacePricesTarget,add_assoc]
  · -- Original row 11 / [4, 4]; distinct Fin labels retained.
    have H := face_row_11_4_4 (A 0) (A 1) (Z 0) (Z 1)
      (by simpa [actualDenseRationalBudget,Fin.sum_univ_succ,add_assoc] using hbudget)
      (by simpa [actualFaceAreaFloor] using hfloor 0) (hz 0)
      (by simpa [actualFaceAffineIntercept,actualFaceCurvedIntercept] using henv 0)
      (by simpa [actualFaceAreaFloor] using hfloor 1) (hz 1)
      (by simpa [actualFaceAffineIntercept,actualFaceCurvedIntercept] using henv 1)
    convert H using 1 <;> norm_num [Fin.sum_univ_succ,actualDenseFacePricesTarget,add_assoc]
  · -- Original row 11 / [5]; distinct Fin labels retained.
    have H := face_row_11_5 (A 0) (Z 0)
      (by simpa [actualDenseRationalBudget,Fin.sum_univ_succ,add_assoc] using hbudget)
      (by simpa [actualFaceAreaFloor] using hfloor 0) (hz 0)
      (by simpa [actualFaceAffineIntercept,actualFaceCurvedIntercept] using henv 0)
    convert H using 1 <;> norm_num [Fin.sum_univ_succ,actualDenseFacePricesTarget,add_assoc]
  · -- Original row 11 / [4, 4, 4]; distinct Fin labels retained.
    have H := face_row_11_4_4_4 (A 0) (A 1) (A 2) (Z 0) (Z 1) (Z 2)
      (by simpa [actualDenseRationalBudget,Fin.sum_univ_succ,add_assoc] using hbudget)
      (by simpa [actualFaceAreaFloor] using hfloor 0) (hz 0)
      (by simpa [actualFaceAffineIntercept,actualFaceCurvedIntercept] using henv 0)
      (by simpa [actualFaceAreaFloor] using hfloor 1) (hz 1)
      (by simpa [actualFaceAffineIntercept,actualFaceCurvedIntercept] using henv 1)
      (by simpa [actualFaceAreaFloor] using hfloor 2) (hz 2)
      (by simpa [actualFaceAffineIntercept,actualFaceCurvedIntercept] using henv 2)
    convert H using 1 <;> norm_num [Fin.sum_univ_succ,actualDenseFacePricesTarget,add_assoc]
  · -- Original row 11 / [4, 5]; distinct Fin labels retained.
    have H := face_row_11_4_5 (A 0) (A 1) (Z 0) (Z 1)
      (by simpa [actualDenseRationalBudget,Fin.sum_univ_succ,add_assoc] using hbudget)
      (by simpa [actualFaceAreaFloor] using hfloor 0) (hz 0)
      (by simpa [actualFaceAffineIntercept,actualFaceCurvedIntercept] using henv 0)
      (by simpa [actualFaceAreaFloor] using hfloor 1) (hz 1)
      (by simpa [actualFaceAffineIntercept,actualFaceCurvedIntercept] using henv 1)
    convert H using 1 <;> norm_num [Fin.sum_univ_succ,actualDenseFacePricesTarget,add_assoc]
  · -- Original row 11 / [6]; distinct Fin labels retained.
    have H := face_row_11_6 (A 0) (Z 0)
      (by simpa [actualDenseRationalBudget,Fin.sum_univ_succ,add_assoc] using hbudget)
      (by simpa [actualFaceAreaFloor] using hfloor 0) (hz 0)
      (by
        have HE := (henv 0).trans (min_le_left _ _)
        simpa [actualFaceAffineIntercept] using HE)
    convert H using 1 <;> norm_num [Fin.sum_univ_succ,actualDenseFacePricesTarget,add_assoc]
  · -- Original row 11 / [4, 4, 4, 4]; distinct Fin labels retained.
    have H := face_row_11_4_4_4_4 (A 0) (A 1) (A 2) (A 3) (Z 0) (Z 1) (Z 2) (Z 3)
      (by simpa [actualDenseRationalBudget,Fin.sum_univ_succ,add_assoc] using hbudget)
      (by simpa [actualFaceAreaFloor] using hfloor 0) (hz 0)
      (by simpa [actualFaceAffineIntercept,actualFaceCurvedIntercept] using henv 0)
      (by simpa [actualFaceAreaFloor] using hfloor 1) (hz 1)
      (by simpa [actualFaceAffineIntercept,actualFaceCurvedIntercept] using henv 1)
      (by simpa [actualFaceAreaFloor] using hfloor 2) (hz 2)
      (by simpa [actualFaceAffineIntercept,actualFaceCurvedIntercept] using henv 2)
      (by simpa [actualFaceAreaFloor] using hfloor 3) (hz 3)
      (by simpa [actualFaceAffineIntercept,actualFaceCurvedIntercept] using henv 3)
    convert H using 1 <;> norm_num [Fin.sum_univ_succ,actualDenseFacePricesTarget,add_assoc] <;> rfl
  · -- Original row 11 / [4, 4, 5]; distinct Fin labels retained.
    have H := face_row_11_4_4_5 (A 0) (A 1) (A 2) (Z 0) (Z 1) (Z 2)
      (by simpa [actualDenseRationalBudget,Fin.sum_univ_succ,add_assoc] using hbudget)
      (by simpa [actualFaceAreaFloor] using hfloor 0) (hz 0)
      (by simpa [actualFaceAffineIntercept,actualFaceCurvedIntercept] using henv 0)
      (by simpa [actualFaceAreaFloor] using hfloor 1) (hz 1)
      (by simpa [actualFaceAffineIntercept,actualFaceCurvedIntercept] using henv 1)
      (by simpa [actualFaceAreaFloor] using hfloor 2) (hz 2)
      (by simpa [actualFaceAffineIntercept,actualFaceCurvedIntercept] using henv 2)
    convert H using 1 <;> norm_num [Fin.sum_univ_succ,actualDenseFacePricesTarget,add_assoc]
  · -- Original row 11 / [4, 6]; distinct Fin labels retained.
    have H := face_row_11_4_6 (A 0) (A 1) (Z 0) (Z 1)
      (by simpa [actualDenseRationalBudget,Fin.sum_univ_succ,add_assoc] using hbudget)
      (by simpa [actualFaceAreaFloor] using hfloor 0) (hz 0)
      (by simpa [actualFaceAffineIntercept,actualFaceCurvedIntercept] using henv 0)
      (by simpa [actualFaceAreaFloor] using hfloor 1) (hz 1)
      (by
        have HE := (henv 1).trans (min_le_left _ _)
        simpa [actualFaceAffineIntercept] using HE)
    convert H using 1 <;> norm_num [Fin.sum_univ_succ,actualDenseFacePricesTarget,add_assoc]
  · -- Original row 11 / [5, 5]; distinct Fin labels retained.
    have H := face_row_11_5_5 (A 0) (A 1) (Z 0) (Z 1)
      (by simpa [actualDenseRationalBudget,Fin.sum_univ_succ,add_assoc] using hbudget)
      (by simpa [actualFaceAreaFloor] using hfloor 0) (hz 0)
      (by simpa [actualFaceAffineIntercept,actualFaceCurvedIntercept] using henv 0)
      (by simpa [actualFaceAreaFloor] using hfloor 1) (hz 1)
      (by simpa [actualFaceAffineIntercept,actualFaceCurvedIntercept] using henv 1)
    convert H using 1 <;> norm_num [Fin.sum_univ_succ,actualDenseFacePricesTarget,add_assoc]
  · -- Original row 11 / [7]; distinct Fin labels retained.
    have H := face_row_11_7 (A 0) (Z 0)
      (by simpa [actualDenseRationalBudget,Fin.sum_univ_succ,add_assoc] using hbudget)
      (by simpa [actualFaceAreaFloor] using hfloor 0) (hz 0)
      (by
        have HE := (henv 0).trans (min_le_left _ _)
        simpa [actualFaceAffineIntercept] using HE)
    convert H using 1 <;> norm_num [Fin.sum_univ_succ,actualDenseFacePricesTarget,add_assoc]

#print axioms actualDenseFacePrices_row_lengths
#print axioms actualDenseFacePrices_apply_row
end
end Erdos1084.PaperBCompletion
