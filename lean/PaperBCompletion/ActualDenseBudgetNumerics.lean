import PaperBCompletion.ActualCornerReserveNumerics

/-! Exact numeric budget comparisons for the SAME35 stored PR price rows.
Generated without optimization. Certificate SHA fbcb8410f316c286b5f03f7664e02467b87213586d7df878b68b5cab2dd2b86c.
The actual shared budget, count/list identity, shape selection and all
actual face-envelope premises are proved/consumed separately. -/
namespace Erdos1084.PaperBCompletion
open Erdos1084.Chain3D.PaperB
noncomputable section
set_option maxHeartbeats 4000000

def actualDenseNumericRows : List (ℕ×List ℕ) :=
  [(7,[4]),
   (7,[4,4]),
   (7,[5]),
   (7,[4,4,4]),
   (7,[4,5]),
   (7,[6]),
   (8,[4]),
   (8,[4,4]),
   (8,[5]),
   (8,[4,4,4]),
   (8,[4,5]),
   (8,[6]),
   (9,[4]),
   (9,[4,4]),
   (9,[5]),
   (9,[4,4,4]),
   (9,[4,5]),
   (9,[6]),
   (10,[4]),
   (10,[4,4]),
   (10,[5]),
   (10,[4,4,4]),
   (10,[4,5]),
   (10,[6]),
   (11,[4]),
   (11,[4,4]),
   (11,[5]),
   (11,[4,4,4]),
   (11,[4,5]),
   (11,[6]),
   (11,[4,4,4,4]),
   (11,[4,4,5]),
   (11,[4,6]),
   (11,[5,5]),
   (11,[7])]

def actualDenseRationalBudget : (ℕ×List ℕ)→ℝ
  | (7,[4])=>8035913777/1000000000
  | (7,[4,4])=>36166629/3906250
  | (7,[5])=>4313628363/500000000
  | (7,[4,4,4])=>10361228221/1000000000
  | (7,[4,5])=>9809942623/1000000000
  | (7,[6])=>4609299837/500000000
  | (8,[4])=>6893285231/1000000000
  | (8,[4,4])=>8156085827/1000000000
  | (8,[5])=>7484628179/1000000000
  | (8,[4,4,4])=>36166629/3906250
  | (8,[4,5])=>4353685713/500000000
  | (8,[6])=>8075971127/1000000000
  | (9,[4])=>1437664171/250000000
  | (9,[4,4])=>7013457281/1000000000
  | (9,[5])=>396374977/62500000
  | (9,[4,4,4])=>8156085827/1000000000
  | (9,[4,5])=>7604800229/1000000000
  | (9,[6])=>6933342581/1000000000
  | (10,[4])=>4608028137/1000000000
  | (10,[4,4])=>2935414367/500000000
  | (10,[5])=>1039874217/200000000
  | (10,[4,4,4])=>7053514631/1000000000
  | (10,[4,5])=>3231085841/500000000
  | (10,[6])=>2895357017/500000000
  | (11,[4])=>346539959/100000000
  | (11,[4,4])=>4728200187/1000000000
  | (11,[5])=>2028371269/500000000
  | (11,[4,4,4])=>2975471717/500000000
  | (11,[4,5])=>1063908627/200000000
  | (11,[6])=>4648085487/1000000000
  | (11,[4,4,4,4])=>7053514631/1000000000
  | (11,[4,4,5])=>812778629/125000000
  | (11,[4,6])=>1477721521/250000000
  | (11,[5,5])=>1477721521/250000000
  | (11,[7])=>1047885687/200000000
  | _=>0

theorem actualDenseRationalBudget_encloses (row : ℕ×List ℕ)
    (hrow : row∈actualDenseNumericRows) :
    4*Real.pi-((2*row.1-4-(row.2.map (fun m=>m-2)).sum:ℕ):ℝ)*triangleBaseArea-
      ((row.1-row.2.sum:ℕ):ℝ)*cornerPayment wheelLossEta≤actualDenseRationalBudget row := by
  have HB := actual_triangle_base_area_lower
  have HH := actual_good_vertex_corner_reserve_lower
  simp only [actualDenseNumericRows,List.mem_cons,List.mem_nil_iff,or_false] at hrow
  rcases hrow with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals norm_num [actualDenseRationalBudget]
  all_goals nlinarith only [HB,HH,Real.pi_lt_d20]

#print axioms actualDenseRationalBudget_encloses
end
end Erdos1084.PaperBCompletion
