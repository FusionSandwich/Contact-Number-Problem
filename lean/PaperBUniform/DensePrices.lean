import PaperBCompletion.ActualDenseFacePricesData
import PaperBCompletion.ActualNontriangularHoleBank
import PaperBCompletion.ActualDisconnectedShortGraphBounds
import PaperBUniform.DenseScalarPrices
import PaperBUniform.SparsePrices

/-! Bind the final scalar prices to the older actual face bounds on real
contact stars. Two dense rows require the separate refinements in the
manuscript and are excluded explicitly. -/

namespace Erdos1084.PaperBUniform

open Set MeasureTheory Chain3D Chain3D.PaperB PaperBCompletion Classical
open scoped BigOperators

noncomputable section
set_option maxHeartbeats 600000

def uniformDenseTarget : ℕ → ℝ
  | 7 => 189 / 20
  | 8 => 187301 / 25000
  | 9 => 1374423 / 250000
  | 10 => 229069 / 62500
  | 11 => 2353 / 1250
  | _ => 0

theorem uniform_dense_apply_row (row : ℕ×List ℕ)
    (hrow : row∈actualDenseNumericRows)
    (hhex : row ≠ (7, [6])) (hrim : row ≠ (11, [4, 6])) (A Z : Fin row.2.length→ℝ)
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
      uniformDenseTarget row.1 := by
  simp only [actualDenseNumericRows,List.mem_cons,List.mem_nil_iff,or_false] at hrow
  rcases hrow with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals dsimp only [Prod.snd, List.length_cons, List.length_nil] at A Z hbudget hfloor hz henv ⊢
  · -- Original row 7 / [4]; distinct Fin labels retained.
    have H := uniform_face_row_7_4 (A 0) (Z 0)
      (by simpa [actualDenseRationalBudget,Fin.sum_univ_succ,add_assoc] using hbudget)
      (by simpa [actualFaceAreaFloor] using hfloor 0) (hz 0)
      (by simpa [actualFaceAffineIntercept,actualFaceCurvedIntercept] using henv 0)
    convert H using 1 <;> norm_num [Fin.sum_univ_succ,uniformDenseTarget,add_assoc]
  · -- Original row 7 / [4, 4]; distinct Fin labels retained.
    have H := uniform_face_row_7_4_4 (A 0) (A 1) (Z 0) (Z 1)
      (by simpa [actualDenseRationalBudget,Fin.sum_univ_succ,add_assoc] using hbudget)
      (by simpa [actualFaceAreaFloor] using hfloor 0) (hz 0)
      (by simpa [actualFaceAffineIntercept,actualFaceCurvedIntercept] using henv 0)
      (by simpa [actualFaceAreaFloor] using hfloor 1) (hz 1)
      (by simpa [actualFaceAffineIntercept,actualFaceCurvedIntercept] using henv 1)
    convert H using 1 <;> norm_num [Fin.sum_univ_succ,uniformDenseTarget,add_assoc]
  · -- Original row 7 / [5]; distinct Fin labels retained.
    have H := uniform_face_row_7_5 (A 0) (Z 0)
      (by simpa [actualDenseRationalBudget,Fin.sum_univ_succ,add_assoc] using hbudget)
      (by simpa [actualFaceAreaFloor] using hfloor 0) (hz 0)
      (by simpa [actualFaceAffineIntercept,actualFaceCurvedIntercept] using henv 0)
    convert H using 1 <;> norm_num [Fin.sum_univ_succ,uniformDenseTarget,add_assoc]
  · -- Original row 7 / [4, 4, 4]; distinct Fin labels retained.
    have H := uniform_face_row_7_4_4_4 (A 0) (A 1) (A 2) (Z 0) (Z 1) (Z 2)
      (by simpa [actualDenseRationalBudget,Fin.sum_univ_succ,add_assoc] using hbudget)
      (by simpa [actualFaceAreaFloor] using hfloor 0) (hz 0)
      (by simpa [actualFaceAffineIntercept,actualFaceCurvedIntercept] using henv 0)
      (by simpa [actualFaceAreaFloor] using hfloor 1) (hz 1)
      (by simpa [actualFaceAffineIntercept,actualFaceCurvedIntercept] using henv 1)
      (by simpa [actualFaceAreaFloor] using hfloor 2) (hz 2)
      (by simpa [actualFaceAffineIntercept,actualFaceCurvedIntercept] using henv 2)
    convert H using 1 <;> norm_num [Fin.sum_univ_succ,uniformDenseTarget,add_assoc]
  · -- Original row 7 / [4, 5]; distinct Fin labels retained.
    have H := uniform_face_row_7_4_5 (A 0) (A 1) (Z 0) (Z 1)
      (by simpa [actualDenseRationalBudget,Fin.sum_univ_succ,add_assoc] using hbudget)
      (by simpa [actualFaceAreaFloor] using hfloor 0) (hz 0)
      (by simpa [actualFaceAffineIntercept,actualFaceCurvedIntercept] using henv 0)
      (by simpa [actualFaceAreaFloor] using hfloor 1) (hz 1)
      (by simpa [actualFaceAffineIntercept,actualFaceCurvedIntercept] using henv 1)
    convert H using 1 <;> norm_num [Fin.sum_univ_succ,uniformDenseTarget,add_assoc]
  · exact (hhex rfl).elim
  · -- Original row 8 / [4]; distinct Fin labels retained.
    have H := uniform_face_row_8_4 (A 0) (Z 0)
      (by simpa [actualDenseRationalBudget,Fin.sum_univ_succ,add_assoc] using hbudget)
      (by simpa [actualFaceAreaFloor] using hfloor 0) (hz 0)
      (by simpa [actualFaceAffineIntercept,actualFaceCurvedIntercept] using henv 0)
    convert H using 1 <;> norm_num [Fin.sum_univ_succ,uniformDenseTarget,add_assoc]
  · -- Original row 8 / [4, 4]; distinct Fin labels retained.
    have H := uniform_face_row_8_4_4 (A 0) (A 1) (Z 0) (Z 1)
      (by simpa [actualDenseRationalBudget,Fin.sum_univ_succ,add_assoc] using hbudget)
      (by simpa [actualFaceAreaFloor] using hfloor 0) (hz 0)
      (by simpa [actualFaceAffineIntercept,actualFaceCurvedIntercept] using henv 0)
      (by simpa [actualFaceAreaFloor] using hfloor 1) (hz 1)
      (by simpa [actualFaceAffineIntercept,actualFaceCurvedIntercept] using henv 1)
    convert H using 1 <;> norm_num [Fin.sum_univ_succ,uniformDenseTarget,add_assoc]
  · -- Original row 8 / [5]; distinct Fin labels retained.
    have H := uniform_face_row_8_5 (A 0) (Z 0)
      (by simpa [actualDenseRationalBudget,Fin.sum_univ_succ,add_assoc] using hbudget)
      (by simpa [actualFaceAreaFloor] using hfloor 0) (hz 0)
      (by simpa [actualFaceAffineIntercept,actualFaceCurvedIntercept] using henv 0)
    convert H using 1 <;> norm_num [Fin.sum_univ_succ,uniformDenseTarget,add_assoc]
  · -- Original row 8 / [4, 4, 4]; distinct Fin labels retained.
    have H := uniform_face_row_8_4_4_4 (A 0) (A 1) (A 2) (Z 0) (Z 1) (Z 2)
      (by simpa [actualDenseRationalBudget,Fin.sum_univ_succ,add_assoc] using hbudget)
      (by simpa [actualFaceAreaFloor] using hfloor 0) (hz 0)
      (by simpa [actualFaceAffineIntercept,actualFaceCurvedIntercept] using henv 0)
      (by simpa [actualFaceAreaFloor] using hfloor 1) (hz 1)
      (by simpa [actualFaceAffineIntercept,actualFaceCurvedIntercept] using henv 1)
      (by simpa [actualFaceAreaFloor] using hfloor 2) (hz 2)
      (by simpa [actualFaceAffineIntercept,actualFaceCurvedIntercept] using henv 2)
    convert H using 1 <;> norm_num [Fin.sum_univ_succ,uniformDenseTarget,add_assoc]
  · -- Original row 8 / [4, 5]; distinct Fin labels retained.
    have H := uniform_face_row_8_4_5 (A 0) (A 1) (Z 0) (Z 1)
      (by simpa [actualDenseRationalBudget,Fin.sum_univ_succ,add_assoc] using hbudget)
      (by simpa [actualFaceAreaFloor] using hfloor 0) (hz 0)
      (by simpa [actualFaceAffineIntercept,actualFaceCurvedIntercept] using henv 0)
      (by simpa [actualFaceAreaFloor] using hfloor 1) (hz 1)
      (by simpa [actualFaceAffineIntercept,actualFaceCurvedIntercept] using henv 1)
    convert H using 1 <;> norm_num [Fin.sum_univ_succ,uniformDenseTarget,add_assoc]
  · -- Original row 8 / [6]; distinct Fin labels retained.
    have H := uniform_face_row_8_6 (A 0) (Z 0)
      (by simpa [actualDenseRationalBudget,Fin.sum_univ_succ,add_assoc] using hbudget)
      (by simpa [actualFaceAreaFloor] using hfloor 0) (hz 0)
      (by
        have HE := (henv 0).trans (min_le_left _ _)
        simpa [actualFaceAffineIntercept] using HE)
    convert H using 1 <;> norm_num [Fin.sum_univ_succ,uniformDenseTarget,add_assoc]
  · -- Original row 9 / [4]; distinct Fin labels retained.
    have H := uniform_face_row_9_4 (A 0) (Z 0)
      (by simpa [actualDenseRationalBudget,Fin.sum_univ_succ,add_assoc] using hbudget)
      (by simpa [actualFaceAreaFloor] using hfloor 0) (hz 0)
      (by simpa [actualFaceAffineIntercept,actualFaceCurvedIntercept] using henv 0)
    convert H using 1 <;> norm_num [Fin.sum_univ_succ,uniformDenseTarget,add_assoc]
  · -- Original row 9 / [4, 4]; distinct Fin labels retained.
    have H := uniform_face_row_9_4_4 (A 0) (A 1) (Z 0) (Z 1)
      (by simpa [actualDenseRationalBudget,Fin.sum_univ_succ,add_assoc] using hbudget)
      (by simpa [actualFaceAreaFloor] using hfloor 0) (hz 0)
      (by simpa [actualFaceAffineIntercept,actualFaceCurvedIntercept] using henv 0)
      (by simpa [actualFaceAreaFloor] using hfloor 1) (hz 1)
      (by simpa [actualFaceAffineIntercept,actualFaceCurvedIntercept] using henv 1)
    convert H using 1 <;> norm_num [Fin.sum_univ_succ,uniformDenseTarget,add_assoc]
  · -- Original row 9 / [5]; distinct Fin labels retained.
    have H := uniform_face_row_9_5 (A 0) (Z 0)
      (by simpa [actualDenseRationalBudget,Fin.sum_univ_succ,add_assoc] using hbudget)
      (by simpa [actualFaceAreaFloor] using hfloor 0) (hz 0)
      (by simpa [actualFaceAffineIntercept,actualFaceCurvedIntercept] using henv 0)
    convert H using 1 <;> norm_num [Fin.sum_univ_succ,uniformDenseTarget,add_assoc]
  · -- Original row 9 / [4, 4, 4]; distinct Fin labels retained.
    have H := uniform_face_row_9_4_4_4 (A 0) (A 1) (A 2) (Z 0) (Z 1) (Z 2)
      (by simpa [actualDenseRationalBudget,Fin.sum_univ_succ,add_assoc] using hbudget)
      (by simpa [actualFaceAreaFloor] using hfloor 0) (hz 0)
      (by simpa [actualFaceAffineIntercept,actualFaceCurvedIntercept] using henv 0)
      (by simpa [actualFaceAreaFloor] using hfloor 1) (hz 1)
      (by simpa [actualFaceAffineIntercept,actualFaceCurvedIntercept] using henv 1)
      (by simpa [actualFaceAreaFloor] using hfloor 2) (hz 2)
      (by simpa [actualFaceAffineIntercept,actualFaceCurvedIntercept] using henv 2)
    convert H using 1 <;> norm_num [Fin.sum_univ_succ,uniformDenseTarget,add_assoc]
  · -- Original row 9 / [4, 5]; distinct Fin labels retained.
    have H := uniform_face_row_9_4_5 (A 0) (A 1) (Z 0) (Z 1)
      (by simpa [actualDenseRationalBudget,Fin.sum_univ_succ,add_assoc] using hbudget)
      (by simpa [actualFaceAreaFloor] using hfloor 0) (hz 0)
      (by simpa [actualFaceAffineIntercept,actualFaceCurvedIntercept] using henv 0)
      (by simpa [actualFaceAreaFloor] using hfloor 1) (hz 1)
      (by simpa [actualFaceAffineIntercept,actualFaceCurvedIntercept] using henv 1)
    convert H using 1 <;> norm_num [Fin.sum_univ_succ,uniformDenseTarget,add_assoc]
  · -- Original row 9 / [6]; distinct Fin labels retained.
    have H := uniform_face_row_9_6 (A 0) (Z 0)
      (by simpa [actualDenseRationalBudget,Fin.sum_univ_succ,add_assoc] using hbudget)
      (by simpa [actualFaceAreaFloor] using hfloor 0) (hz 0)
      (by
        have HE := (henv 0).trans (min_le_left _ _)
        simpa [actualFaceAffineIntercept] using HE)
    convert H using 1 <;> norm_num [Fin.sum_univ_succ,uniformDenseTarget,add_assoc]
  · -- Original row 10 / [4]; distinct Fin labels retained.
    have H := uniform_face_row_10_4 (A 0) (Z 0)
      (by simpa [actualDenseRationalBudget,Fin.sum_univ_succ,add_assoc] using hbudget)
      (by simpa [actualFaceAreaFloor] using hfloor 0) (hz 0)
      (by simpa [actualFaceAffineIntercept,actualFaceCurvedIntercept] using henv 0)
    convert H using 1 <;> norm_num [Fin.sum_univ_succ,uniformDenseTarget,add_assoc]
  · -- Original row 10 / [4, 4]; distinct Fin labels retained.
    have H := uniform_face_row_10_4_4 (A 0) (A 1) (Z 0) (Z 1)
      (by simpa [actualDenseRationalBudget,Fin.sum_univ_succ,add_assoc] using hbudget)
      (by simpa [actualFaceAreaFloor] using hfloor 0) (hz 0)
      (by simpa [actualFaceAffineIntercept,actualFaceCurvedIntercept] using henv 0)
      (by simpa [actualFaceAreaFloor] using hfloor 1) (hz 1)
      (by simpa [actualFaceAffineIntercept,actualFaceCurvedIntercept] using henv 1)
    convert H using 1 <;> norm_num [Fin.sum_univ_succ,uniformDenseTarget,add_assoc]
  · -- Original row 10 / [5]; distinct Fin labels retained.
    have H := uniform_face_row_10_5 (A 0) (Z 0)
      (by simpa [actualDenseRationalBudget,Fin.sum_univ_succ,add_assoc] using hbudget)
      (by simpa [actualFaceAreaFloor] using hfloor 0) (hz 0)
      (by simpa [actualFaceAffineIntercept,actualFaceCurvedIntercept] using henv 0)
    convert H using 1 <;> norm_num [Fin.sum_univ_succ,uniformDenseTarget,add_assoc]
  · -- Original row 10 / [4, 4, 4]; distinct Fin labels retained.
    have H := uniform_face_row_10_4_4_4 (A 0) (A 1) (A 2) (Z 0) (Z 1) (Z 2)
      (by simpa [actualDenseRationalBudget,Fin.sum_univ_succ,add_assoc] using hbudget)
      (by simpa [actualFaceAreaFloor] using hfloor 0) (hz 0)
      (by simpa [actualFaceAffineIntercept,actualFaceCurvedIntercept] using henv 0)
      (by simpa [actualFaceAreaFloor] using hfloor 1) (hz 1)
      (by simpa [actualFaceAffineIntercept,actualFaceCurvedIntercept] using henv 1)
      (by simpa [actualFaceAreaFloor] using hfloor 2) (hz 2)
      (by simpa [actualFaceAffineIntercept,actualFaceCurvedIntercept] using henv 2)
    convert H using 1 <;> norm_num [Fin.sum_univ_succ,uniformDenseTarget,add_assoc]
  · -- Original row 10 / [4, 5]; distinct Fin labels retained.
    have H := uniform_face_row_10_4_5 (A 0) (A 1) (Z 0) (Z 1)
      (by simpa [actualDenseRationalBudget,Fin.sum_univ_succ,add_assoc] using hbudget)
      (by simpa [actualFaceAreaFloor] using hfloor 0) (hz 0)
      (by simpa [actualFaceAffineIntercept,actualFaceCurvedIntercept] using henv 0)
      (by simpa [actualFaceAreaFloor] using hfloor 1) (hz 1)
      (by simpa [actualFaceAffineIntercept,actualFaceCurvedIntercept] using henv 1)
    convert H using 1 <;> norm_num [Fin.sum_univ_succ,uniformDenseTarget,add_assoc]
  · -- Original row 10 / [6]; distinct Fin labels retained.
    have H := uniform_face_row_10_6 (A 0) (Z 0)
      (by simpa [actualDenseRationalBudget,Fin.sum_univ_succ,add_assoc] using hbudget)
      (by simpa [actualFaceAreaFloor] using hfloor 0) (hz 0)
      (by
        have HE := (henv 0).trans (min_le_left _ _)
        simpa [actualFaceAffineIntercept] using HE)
    convert H using 1 <;> norm_num [Fin.sum_univ_succ,uniformDenseTarget,add_assoc]
  · -- Original row 11 / [4]; distinct Fin labels retained.
    have H := uniform_face_row_11_4 (A 0) (Z 0)
      (by simpa [actualDenseRationalBudget,Fin.sum_univ_succ,add_assoc] using hbudget)
      (by simpa [actualFaceAreaFloor] using hfloor 0) (hz 0)
      (by simpa [actualFaceAffineIntercept,actualFaceCurvedIntercept] using henv 0)
    convert H using 1 <;> norm_num [Fin.sum_univ_succ,uniformDenseTarget,add_assoc]
  · -- Original row 11 / [4, 4]; distinct Fin labels retained.
    have H := uniform_face_row_11_4_4 (A 0) (A 1) (Z 0) (Z 1)
      (by simpa [actualDenseRationalBudget,Fin.sum_univ_succ,add_assoc] using hbudget)
      (by simpa [actualFaceAreaFloor] using hfloor 0) (hz 0)
      (by simpa [actualFaceAffineIntercept,actualFaceCurvedIntercept] using henv 0)
      (by simpa [actualFaceAreaFloor] using hfloor 1) (hz 1)
      (by simpa [actualFaceAffineIntercept,actualFaceCurvedIntercept] using henv 1)
    convert H using 1 <;> norm_num [Fin.sum_univ_succ,uniformDenseTarget,add_assoc]
  · -- Original row 11 / [5]; distinct Fin labels retained.
    have H := uniform_face_row_11_5 (A 0) (Z 0)
      (by simpa [actualDenseRationalBudget,Fin.sum_univ_succ,add_assoc] using hbudget)
      (by simpa [actualFaceAreaFloor] using hfloor 0) (hz 0)
      (by simpa [actualFaceAffineIntercept,actualFaceCurvedIntercept] using henv 0)
    convert H using 1 <;> norm_num [Fin.sum_univ_succ,uniformDenseTarget,add_assoc]
  · -- Original row 11 / [4, 4, 4]; distinct Fin labels retained.
    have H := uniform_face_row_11_4_4_4 (A 0) (A 1) (A 2) (Z 0) (Z 1) (Z 2)
      (by simpa [actualDenseRationalBudget,Fin.sum_univ_succ,add_assoc] using hbudget)
      (by simpa [actualFaceAreaFloor] using hfloor 0) (hz 0)
      (by simpa [actualFaceAffineIntercept,actualFaceCurvedIntercept] using henv 0)
      (by simpa [actualFaceAreaFloor] using hfloor 1) (hz 1)
      (by simpa [actualFaceAffineIntercept,actualFaceCurvedIntercept] using henv 1)
      (by simpa [actualFaceAreaFloor] using hfloor 2) (hz 2)
      (by simpa [actualFaceAffineIntercept,actualFaceCurvedIntercept] using henv 2)
    convert H using 1 <;> norm_num [Fin.sum_univ_succ,uniformDenseTarget,add_assoc]
  · -- Original row 11 / [4, 5]; distinct Fin labels retained.
    have H := uniform_face_row_11_4_5 (A 0) (A 1) (Z 0) (Z 1)
      (by simpa [actualDenseRationalBudget,Fin.sum_univ_succ,add_assoc] using hbudget)
      (by simpa [actualFaceAreaFloor] using hfloor 0) (hz 0)
      (by simpa [actualFaceAffineIntercept,actualFaceCurvedIntercept] using henv 0)
      (by simpa [actualFaceAreaFloor] using hfloor 1) (hz 1)
      (by simpa [actualFaceAffineIntercept,actualFaceCurvedIntercept] using henv 1)
    convert H using 1 <;> norm_num [Fin.sum_univ_succ,uniformDenseTarget,add_assoc]
  · -- Original row 11 / [6]; distinct Fin labels retained.
    have H := uniform_face_row_11_6 (A 0) (Z 0)
      (by simpa [actualDenseRationalBudget,Fin.sum_univ_succ,add_assoc] using hbudget)
      (by simpa [actualFaceAreaFloor] using hfloor 0) (hz 0)
      (by
        have HE := (henv 0).trans (min_le_left _ _)
        simpa [actualFaceAffineIntercept] using HE)
    convert H using 1 <;> norm_num [Fin.sum_univ_succ,uniformDenseTarget,add_assoc]
  · -- Original row 11 / [4, 4, 4, 4]; distinct Fin labels retained.
    have H := uniform_face_row_11_4_4_4_4 (A 0) (A 1) (A 2) (A 3) (Z 0) (Z 1) (Z 2) (Z 3)
      (by simpa [actualDenseRationalBudget,Fin.sum_univ_succ,add_assoc] using hbudget)
      (by simpa [actualFaceAreaFloor] using hfloor 0) (hz 0)
      (by simpa [actualFaceAffineIntercept,actualFaceCurvedIntercept] using henv 0)
      (by simpa [actualFaceAreaFloor] using hfloor 1) (hz 1)
      (by simpa [actualFaceAffineIntercept,actualFaceCurvedIntercept] using henv 1)
      (by simpa [actualFaceAreaFloor] using hfloor 2) (hz 2)
      (by simpa [actualFaceAffineIntercept,actualFaceCurvedIntercept] using henv 2)
      (by simpa [actualFaceAreaFloor] using hfloor 3) (hz 3)
      (by simpa [actualFaceAffineIntercept,actualFaceCurvedIntercept] using henv 3)
    convert H using 1 <;> norm_num [Fin.sum_univ_succ,uniformDenseTarget,add_assoc] <;> rfl
  · -- Original row 11 / [4, 4, 5]; distinct Fin labels retained.
    have H := uniform_face_row_11_4_4_5 (A 0) (A 1) (A 2) (Z 0) (Z 1) (Z 2)
      (by simpa [actualDenseRationalBudget,Fin.sum_univ_succ,add_assoc] using hbudget)
      (by simpa [actualFaceAreaFloor] using hfloor 0) (hz 0)
      (by simpa [actualFaceAffineIntercept,actualFaceCurvedIntercept] using henv 0)
      (by simpa [actualFaceAreaFloor] using hfloor 1) (hz 1)
      (by simpa [actualFaceAffineIntercept,actualFaceCurvedIntercept] using henv 1)
      (by simpa [actualFaceAreaFloor] using hfloor 2) (hz 2)
      (by simpa [actualFaceAffineIntercept,actualFaceCurvedIntercept] using henv 2)
    convert H using 1 <;> norm_num [Fin.sum_univ_succ,uniformDenseTarget,add_assoc]
  · exact (hrim rfl).elim
  · -- Original row 11 / [5, 5]; distinct Fin labels retained.
    have H := uniform_face_row_11_5_5 (A 0) (A 1) (Z 0) (Z 1)
      (by simpa [actualDenseRationalBudget,Fin.sum_univ_succ,add_assoc] using hbudget)
      (by simpa [actualFaceAreaFloor] using hfloor 0) (hz 0)
      (by simpa [actualFaceAffineIntercept,actualFaceCurvedIntercept] using henv 0)
      (by simpa [actualFaceAreaFloor] using hfloor 1) (hz 1)
      (by simpa [actualFaceAffineIntercept,actualFaceCurvedIntercept] using henv 1)
    convert H using 1 <;> norm_num [Fin.sum_univ_succ,uniformDenseTarget,add_assoc]
  · -- Original row 11 / [7]; distinct Fin labels retained.
    have H := uniform_face_row_11_7 (A 0) (Z 0)
      (by simpa [actualDenseRationalBudget,Fin.sum_univ_succ,add_assoc] using hbudget)
      (by simpa [actualFaceAreaFloor] using hfloor 0) (hz 0)
      (by
        have HE := (henv 0).trans (min_le_left _ _)
        simpa [actualFaceAffineIntercept] using HE)
    convert H using 1 <;> norm_num [Fin.sum_univ_succ,uniformDenseTarget,add_assoc]

section
variable {X : Finset Pt} {o : Pt}

theorem uniform_dense_face_price
    (hInner : GeneralSphericalInnerIsoperimetry) (hOuter : GeneralSphericalOuterIsoperimetry)
    (hX : UnitSeparated X) (hconn : (contactShortGraph X o).Connected)
    (hN7 : 7≤Fintype.card (ContactStarVertex X o))
    (hN11 : Fintype.card (ContactStarVertex X o)≤11)
    (hdense : 3*Fintype.card (ContactStarVertex X o)≤(contactShortGraph X o).edgeFinset.card+
      (if Fintype.card (ContactStarVertex X o)=11 then 10 else 9))
    (hhex : actualDenseFacePricesRow (o:=o) hX ≠ (7, [6]))
    (hrim : actualDenseFacePricesRow (o:=o) hX ≠ (11, [4, 6])) :
    actualContactArea X o≤uniformDenseTarget (Fintype.card (ContactStarVertex X o)) := by
  have HR := actual_dense_graph_row_admission hX hconn hN7 hN11 hdense
  obtain ⟨HB,HA,HZ,HE⟩ := actualDenseFacePrices_actual_bounds (o:=o) hOuter hX hconn hN7 hN11 hdense
  have HP := uniform_dense_apply_row (actualDenseFacePricesRow (o:=o) hX) HR hhex hrim
    (actualDenseFacePricesA (o:=o) hX) (actualDenseFacePricesZ (o:=o) hX) HB HA HZ HE
  have HS := actualDenseFacePrices_sum (o:=o) hX
    (fun F=>holePhi paperBFaceEpsilon (solidAngle.real (F.val∩actualRFree X o)))
  change (∑i,holePhi paperBFaceEpsilon (actualDenseFacePricesZ (o:=o) hX i))=_ at HS
  have Hbank := actual_contact_area_le_nontriangular_hole_bank hInner hX hconn (by omega)
  rw [←HS] at Hbank
  exact Hbank.trans HP

end

theorem uniform_bin_8 (hInner : GeneralSphericalInnerIsoperimetry)
    (hOuter : GeneralSphericalOuterIsoperimetry) : UniformBinPrice (2 : DegreeIndex) := by
  intro Y hY _ y _ hd
  rw [← degreePriceBill_at_degree Y y (2 : DegreeIndex) hd]
  by_cases hs : (contactShortGraph Y y).edgeFinset.card ≤ 14
  · exact uniform_paid_sparse_8 hInner Y hY y hd hs
  have hd' : contactDeg Y y = 8 := hd
  have hc : Fintype.card (ContactStarVertex Y y) = 8 :=
    (contactStarVertex_card Y y).trans hd'
  have hconn := actual_dense_short_graph_connected hY (o:=y) (by omega) (by omega) (by omega)
  have hhex : actualDenseFacePricesRow (o:=y) hY ≠ (7, [6]) := by
    intro he
    have := congrArg Prod.fst he
    simp [actualDenseFacePricesRow, hc] at this
  have hrim : actualDenseFacePricesRow (o:=y) hY ≠ (11, [4, 6]) := by
    intro he
    have := congrArg Prod.fst he
    simp [actualDenseFacePricesRow, hc] at this
  have hfull := uniform_dense_face_price (o:=y) hInner hOuter hY hconn
    (by omega) (by omega) (by rw [hc, if_neg (by decide : (8 : ℕ) ≠ 11)]; omega) hhex hrim
  rw [hc] at hfull
  rw [degreePriceBill_at_degree Y y (2 : DegreeIndex) hd]
  have hbill : uniformDenseTarget 8 = missing (2 : DegreeIndex) * price (2 : DegreeIndex) := by
    change uniformDenseTarget 8 = (6 - (2 : ℝ)) * 1.873010
    norm_num [uniformDenseTarget]
  rw [← hbill]
  exact hfull.trans (le_add_of_nonneg_right (uniform_commonContactIncome_nonneg Y y))

theorem uniform_bin_9 (hInner : GeneralSphericalInnerIsoperimetry)
    (hOuter : GeneralSphericalOuterIsoperimetry) : UniformBinPrice (3 : DegreeIndex) := by
  intro Y hY _ y _ hd
  rw [← degreePriceBill_at_degree Y y (3 : DegreeIndex) hd]
  by_cases hs : (contactShortGraph Y y).edgeFinset.card ≤ 17
  · exact uniform_paid_sparse_9 hInner Y hY y hd hs
  have hd' : contactDeg Y y = 9 := hd
  have hc : Fintype.card (ContactStarVertex Y y) = 9 :=
    (contactStarVertex_card Y y).trans hd'
  have hconn := actual_dense_short_graph_connected hY (o:=y) (by omega) (by omega) (by omega)
  have hhex : actualDenseFacePricesRow (o:=y) hY ≠ (7, [6]) := by
    intro he
    have := congrArg Prod.fst he
    simp [actualDenseFacePricesRow, hc] at this
  have hrim : actualDenseFacePricesRow (o:=y) hY ≠ (11, [4, 6]) := by
    intro he
    have := congrArg Prod.fst he
    simp [actualDenseFacePricesRow, hc] at this
  have hfull := uniform_dense_face_price (o:=y) hInner hOuter hY hconn
    (by omega) (by omega) (by rw [hc, if_neg (by decide : (9 : ℕ) ≠ 11)]; omega) hhex hrim
  rw [hc] at hfull
  rw [degreePriceBill_at_degree Y y (3 : DegreeIndex) hd]
  have hbill : uniformDenseTarget 9 = missing (3 : DegreeIndex) * price (3 : DegreeIndex) := by
    change uniformDenseTarget 9 = (6 - (3 : ℝ)) * 1.832564
    norm_num [uniformDenseTarget]
  rw [← hbill]
  exact hfull.trans (le_add_of_nonneg_right (uniform_commonContactIncome_nonneg Y y))

theorem uniform_bin_10 (hInner : GeneralSphericalInnerIsoperimetry)
    (hOuter : GeneralSphericalOuterIsoperimetry) : UniformBinPrice (4 : DegreeIndex) := by
  intro Y hY _ y _ hd
  rw [← degreePriceBill_at_degree Y y (4 : DegreeIndex) hd]
  by_cases hs : (contactShortGraph Y y).edgeFinset.card ≤ 20
  · exact uniform_paid_sparse_10 hInner Y hY y hd hs
  have hd' : contactDeg Y y = 10 := hd
  have hc : Fintype.card (ContactStarVertex Y y) = 10 :=
    (contactStarVertex_card Y y).trans hd'
  have hconn := actual_dense_short_graph_connected hY (o:=y) (by omega) (by omega) (by omega)
  have hhex : actualDenseFacePricesRow (o:=y) hY ≠ (7, [6]) := by
    intro he
    have := congrArg Prod.fst he
    simp [actualDenseFacePricesRow, hc] at this
  have hrim : actualDenseFacePricesRow (o:=y) hY ≠ (11, [4, 6]) := by
    intro he
    have := congrArg Prod.fst he
    simp [actualDenseFacePricesRow, hc] at this
  have hfull := uniform_dense_face_price (o:=y) hInner hOuter hY hconn
    (by omega) (by omega) (by rw [hc, if_neg (by decide : (10 : ℕ) ≠ 11)]; omega) hhex hrim
  rw [hc] at hfull
  rw [degreePriceBill_at_degree Y y (4 : DegreeIndex) hd]
  have hbill : uniformDenseTarget 10 = missing (4 : DegreeIndex) * price (4 : DegreeIndex) := by
    change uniformDenseTarget 10 = (6 - (4 : ℝ)) * 1.832552
    norm_num [uniformDenseTarget]
  rw [← hbill]
  exact hfull.trans (le_add_of_nonneg_right (uniform_commonContactIncome_nonneg Y y))

theorem uniform_bins_from_remaining (hInner : GeneralSphericalInnerIsoperimetry)
    (hOuter : GeneralSphericalOuterIsoperimetry)
    (h6 : UniformBinPrice 0) (h7 : UniformBinPrice 1) (h11 : UniformBinPrice 5) :
    ∀ i : DegreeIndex, UniformBinPrice i := by
  intro i
  fin_cases i
  · exact h6
  · exact h7
  · exact uniform_bin_8 hInner hOuter
  · exact uniform_bin_9 hInner hOuter
  · exact uniform_bin_10 hInner hOuter
  · exact h11

theorem uniform_coefficient_from_remaining_prices (hH : PublishedHalesWeightedBound)
    (hclass : PublishedNativeShellClassification) (hBM : CompactBrunnMinkowski3)
    (hD : PublishedDodecahedralTruncation) (hInner : GeneralSphericalInnerIsoperimetry)
    (hOuter : GeneralSphericalOuterIsoperimetry)
    (h6 : UniformBinPrice 0) (h7 : UniformBinPrice 1) (h11 : UniformBinPrice 5)
    (X : Finset Pt) (hX : UnitSeparated X) (hXne : X.Nonempty) :
    PaperBSplitWheel.splitCoefficient * sizePower X.card < deficit X :=
  uniform_coefficient_from_bins hH hclass hBM hD
    (uniform_bins_from_remaining hInner hOuter h6 h7 h11) X hX hXne

theorem uniform_coefficient_weak_from_remaining_prices (hH : PublishedHalesWeightedBound)
    (hclass : PublishedNativeShellClassification) (hBM : CompactBrunnMinkowski3)
    (hD : PublishedDodecahedralTruncation) (hInner : GeneralSphericalInnerIsoperimetry)
    (hOuter : GeneralSphericalOuterIsoperimetry)
    (h6 : UniformBinPrice 0) (h7 : UniformBinPrice 1) (h11 : UniformBinPrice 5)
    (X : Finset Pt) (hX : UnitSeparated X) :
    PaperBSplitWheel.splitCoefficient * sizePower X.card ≤ deficit X :=
  uniform_coefficient_weak_from_bins hH hclass hBM hD
    (uniform_bins_from_remaining hInner hOuter h6 h7 h11) X hX


#print axioms uniform_dense_apply_row
#print axioms uniform_dense_face_price
#print axioms uniform_bin_8
#print axioms uniform_bin_9
#print axioms uniform_bin_10
#print axioms uniform_coefficient_from_remaining_prices
#print axioms uniform_coefficient_weak_from_remaining_prices

end
end Erdos1084.PaperBUniform
