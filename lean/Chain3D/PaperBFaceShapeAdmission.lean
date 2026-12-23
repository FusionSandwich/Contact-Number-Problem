import Chain3D.PaperBFaceAdmission
import Lean.Elab.Tactic.Omega

namespace Erdos1084.Chain3D.PaperB

/-- Exhaustive facial length lists for an admitted defect budget. This is a
combinatorial theorem; deriving the actual graph defect budget is separate. -/
theorem facial_lengths_admitted_3 (ms : List ℕ)
    (hs : ms.Pairwise (· ≤ ·)) (hm : ∀ m ∈ ms, 4 ≤ m)
    (hdef : (ms.map (fun m => m-3)).sum ≤ 3) :
    ms ∈ ([[],[4],[4,4],[5],[4,4,4],[4,5],[6]] : List (List ℕ)) := by
  generalize he : ms = t0 at *
  cases t0 with
  | nil =>
    simp
  | cons a0 t1 =>
    have ha0 : 4 ≤ a0 := hm a0 (by simp)
    cases t1 with
    | nil =>
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hdef
      simp [List.pairwise_cons] at hs
      have hb0 : a0 ≤ 6 := by omega
      interval_cases a0 <;> simp_all
    | cons a1 t2 =>
      have ha1 : 4 ≤ a1 := hm a1 (by simp)
      cases t2 with
      | nil =>
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hdef
        simp [List.pairwise_cons] at hs
        have hb0 : a0 ≤ 6 := by omega
        have hb1 : a1 ≤ 6 := by omega
        interval_cases a0 <;> interval_cases a1 <;> simp_all
      | cons a2 t3 =>
        have ha2 : 4 ≤ a2 := hm a2 (by simp)
        cases t3 with
        | nil =>
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hdef
          simp [List.pairwise_cons] at hs
          have hb0 : a0 ≤ 6 := by omega
          have hb1 : a1 ≤ 6 := by omega
          have hb2 : a2 ≤ 6 := by omega
          interval_cases a0 <;> interval_cases a1 <;> interval_cases a2 <;> simp_all
        | cons a3 t4 =>
          have ha3 : 4 ≤ a3 := hm a3 (by simp)
          simp only [List.map_cons, List.sum_cons] at hdef
          omega

set_option maxHeartbeats 800000 in
theorem facial_lengths_admitted_4 (ms : List ℕ)
    (hs : ms.Pairwise (· ≤ ·)) (hm : ∀ m ∈ ms, 4 ≤ m)
    (hdef : (ms.map (fun m => m-3)).sum ≤ 4) :
    ms ∈ ([[],[4],[4,4],[5],[4,4,4],[4,5],[6],[4,4,4,4],[4,4,5],[4,6],[5,5],[7]] : List (List ℕ)) := by
  generalize he : ms = t0 at *
  cases t0 with
  | nil =>
    simp
  | cons a0 t1 =>
    have ha0 : 4 ≤ a0 := hm a0 (by simp)
    cases t1 with
    | nil =>
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hdef
      simp [List.pairwise_cons] at hs
      have hb0 : a0 ≤ 7 := by omega
      interval_cases a0 <;> simp_all
    | cons a1 t2 =>
      have ha1 : 4 ≤ a1 := hm a1 (by simp)
      cases t2 with
      | nil =>
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hdef
        simp [List.pairwise_cons] at hs
        have hb0 : a0 ≤ 7 := by omega
        have hb1 : a1 ≤ 7 := by omega
        interval_cases a0 <;> interval_cases a1 <;> simp_all
      | cons a2 t3 =>
        have ha2 : 4 ≤ a2 := hm a2 (by simp)
        cases t3 with
        | nil =>
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hdef
          simp [List.pairwise_cons] at hs
          have hb0 : a0 ≤ 7 := by omega
          have hb1 : a1 ≤ 7 := by omega
          have hb2 : a2 ≤ 7 := by omega
          interval_cases a0 <;> interval_cases a1 <;> interval_cases a2 <;> simp_all
        | cons a3 t4 =>
          have ha3 : 4 ≤ a3 := hm a3 (by simp)
          cases t4 with
          | nil =>
            simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hdef
            simp [List.pairwise_cons] at hs
            have hb0 : a0 ≤ 7 := by omega
            have hb1 : a1 ≤ 7 := by omega
            have hb2 : a2 ≤ 7 := by omega
            have hb3 : a3 ≤ 7 := by omega
            interval_cases a0 <;> interval_cases a1 <;> interval_cases a2 <;> interval_cases a3 <;> simp_all
          | cons a4 t5 =>
            have ha4 : 4 ≤ a4 := hm a4 (by simp)
            simp only [List.map_cons, List.sum_cons] at hdef
            omega


#print axioms facial_lengths_admitted_3
#print axioms facial_lengths_admitted_4
end Erdos1084.Chain3D.PaperB
