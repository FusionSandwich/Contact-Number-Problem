import PaperBUniform.OpenWheelManyGeometry
import PaperBUniform.CompleteWheelPanelTransfer
import PaperBUniform.GapSimplex

/-! The cost table stores integrals at seven angles for each pair of
spoke bands. Chords of the convex one-gap cost give upper bounds at
intermediate angles, rounded outwards by integer division. -/
namespace Erdos1084.PaperBUniform.OpenWheelManyGrid

open Set
open scoped BigOperators

noncomputable section

def realCost (a b : Fin 3) (g : ℝ) : ℝ :=
  ∑ i : Fin 96, (weight i.val:ℝ)*max 0 (g-(width a i.val:ℝ)-(width b i.val:ℝ))

theorem widths_indexed :
    widths.zipIdx = List.ofFn (fun i : Fin 96 => (widths[i.val]!,i.val)) := by
  apply List.ext_getElem
  · rw [List.length_zipIdx,widths_length,List.length_ofFn]
  · intro i hi hj
    have h : i < widths.length := by simpa only [List.length_zipIdx] using hi
    simp only [List.getElem_zipIdx,List.getElem_ofFn,getElem!_pos widths i h,Nat.zero_add]

private theorem nat_sub_twice (m a b : ℕ) :
    ((m-a-b:ℕ):ℝ) = max 0 ((m:ℝ)-(a:ℝ)-(b:ℝ)) := by
  rw [show m-a-b = m-(a+b) by omega]
  by_cases h : a+b ≤ m
  · rw [Nat.cast_sub h,Nat.cast_add]
    have h' : (a:ℝ)+(b:ℝ) ≤ m := by exact_mod_cast h
    rw [max_eq_right (by linarith only [h'])]
    ring
  · have h' : m ≤ a+b := le_of_not_ge h
    have h'' : (m:ℝ) ≤ (a:ℝ)+(b:ℝ) := by exact_mod_cast h'
    rw [Nat.sub_eq_zero_of_le h',Nat.cast_zero,max_eq_left (by linarith only [h''])]

theorem real_cost_nat (a b : Fin 3) (g : ℕ) : realCost a b g = (exactCost a b g:ℝ) := by
  unfold realCost exactCost
  rw [widths_indexed,List.map_ofFn,panel_sum_ofFn_eq_finset_sum,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Function.comp_apply,width,Nat.cast_mul,nat_sub_twice]

private theorem real_cost_knot (a b : Fin 3) {k : ℕ} (hk : k < 7) :
    realCost a b (knot k) = (costAt a b k:ℝ) := by
  rw [real_cost_nat,knot_gates a b ⟨k,hk⟩]

theorem real_cost_le_upper (a b : Fin 3) (g : ℕ)
    (hLo : firstKnot ≤ g) (hHi : g ≤ knot 6) :
    realCost a b g ≤ (costUpper a b g:ℝ) := by
  let k := (g-firstKnot)/costStep
  let r := (g-firstKnot)%costStep
  have ht := Nat.div_add_mod (g-firstKnot) costStep
  have hDec : g = knot k+r := by
    dsimp only [knot,k,r,firstKnot,costStep] at ht hLo ⊢
    omega
  have hr : r < costStep := Nat.mod_lt _ (by decide)
  have hk : k ≤ 6 := by
    dsimp only [knot,firstKnot,costStep] at hDec hHi
    omega
  by_cases h₀ : r = 0
  · have hg : g = knot k := by simpa only [h₀,add_zero] using hDec
    have hC : realCost a b g = (costAt a b k:ℝ) := by
      rw [hg,real_cost_knot a b (by omega)]
    have H : costUpper a b g = costAt a b k := by
      unfold costUpper
      change (if r = 0 then _ else _) = _
      rw [if_pos h₀]
    rw [hC,H]
  have hk' : k+1 < 7 := by
    dsimp only [knot,firstKnot,costStep] at hDec hHi
    omega
  have hDen : (knot (k+1):ℝ)-(knot k:ℝ) = (costStep:ℝ) := by
    unfold knot
    push_cast
    ring
  have hGap : (g:ℝ) = (knot k:ℝ)+(r:ℝ) := by exact_mod_cast hDec
  have hRight : (knot (k+1):ℝ)-(g:ℝ) = (costStep:ℝ)-(r:ℝ) := by
    linarith only [hGap,hDen]
  have hLeft : (g:ℝ)-(knot k:ℝ) = (r:ℝ) := by linarith only [hGap]
  have hLo' : (knot k:ℝ) ≤ (g:ℝ) := by
    have h : (0:ℝ) ≤ r := by positivity
    linarith only [hLeft,h]
  have hHi' : (g:ℝ) ≤ (knot (k+1):ℝ) := by
    have h : (r:ℝ) ≤ costStep := by exact_mod_cast hr.le
    linarith only [hRight,h]
  have hChord := weighted_positive_part_chord
    (fun i : Fin 96 => (weight i.val:ℝ))
    (fun i : Fin 96 => (width a i.val:ℝ)+(width b i.val:ℝ)) (fun _ => by positivity) hLo' hHi'
  simp_rw [←sub_sub] at hChord
  change ((knot (k+1):ℝ)-(knot k:ℝ))*realCost a b g ≤
    ((knot (k+1):ℝ)-(g:ℝ))*realCost a b (knot k) +
      ((g:ℝ)-(knot k:ℝ))*realCost a b (knot (k+1)) at hChord
  rw [hDen,hRight,hLeft,real_cost_knot a b (by omega),real_cost_knot a b hk'] at hChord
  let P := costAt a b k*(costStep-r)+costAt a b (k+1)*r
  let Q := (P+costStep-1)/costStep
  have hQ : costUpper a b g = Q := by
    unfold costUpper
    change (if r = 0 then _ else _) = _
    rw [if_neg h₀]
  have hRounded : P ≤ costStep*Q := by
    have hm := Nat.mod_lt (P+costStep-1) (show 0 < costStep by decide)
    have hq := Nat.div_add_mod (P+costStep-1) costStep
    dsimp only [Q,costStep] at hm hq ⊢
    omega
  have hR : (P:ℝ) ≤ (costStep:ℝ)*(Q:ℝ) := by exact_mod_cast hRounded
  have hNum : (P:ℝ) = ((costStep:ℝ)-(r:ℝ))*(costAt a b k:ℝ)+(r:ℝ)*(costAt a b (k+1):ℝ) := by
    unfold P
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hr.le]
    ring
  have hD : 0 < (costStep:ℝ) := by norm_num [costStep]
  rw [hQ]
  apply (mul_le_mul_iff_right₀ hD).mp
  linarith only [hChord,hR,hNum]

private theorem list_max_dominates (xs : List ℕ) (init : ℕ) :
    init ≤ xs.foldl max init ∧ ∀ x ∈ xs, x ≤ xs.foldl max init := by
  induction xs generalizing init with
  | nil => simp
  | cons a tl ih =>
    change init ≤ tl.foldl max (max init a) ∧ ∀ x ∈ a::tl, x ≤ tl.foldl max (max init a)
    have H := ih (max init a)
    refine ⟨(le_max_left _ _).trans H.1,?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | ht
    · exact (le_max_right _ _).trans H.1
    · exact H.2 _ ht

theorem concentrated_cost_le_max (box : Fin 5 → Fin 3) (k : Fin 5) :
    concentratedCost box k ≤ ((List.ofFn (concentratedCost box)).foldl max 0) :=
  (list_max_dominates _ 0).2 _ (List.mem_ofFn.mpr ⟨k,rfl⟩)

private theorem list_max_dominates_real (xs : List ℝ) (init : ℝ) :
    init ≤ xs.foldl max init ∧ ∀ x ∈ xs, x ≤ xs.foldl max init := by
  induction xs generalizing init with
  | nil => simp
  | cons a tl ih =>
    change init ≤ tl.foldl max (max init a) ∧ ∀ x ∈ a::tl, x ≤ tl.foldl max (max init a)
    have H := ih (max init a)
    refine ⟨(le_max_left _ _).trans H.1,?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | ht
    · exact (le_max_right _ _).trans H.1
    · exact H.2 _ ht

private theorem mem_lift_nat (l : List ℕ) (a : ℕ) (h : a ∈ l) :
    (a:ℝ) ∈ (do let x ← l; pure (x:ℝ) : List ℝ) := by
  simp only [bind_pure_comp]
  exact List.mem_map_of_mem (f := fun x : ℕ => (x:ℝ)) h

theorem real_concentrated_cost_le (box : Fin 5 → Fin 3) (k : Fin 5)
    (hRange : ((List.ofFn fun j : Fin 5 =>
      decide (firstKnot ≤ lower box j ∧ lower box j+slack box ≤ knot 6)).all id) = true) :
    (∑ j : Fin 5, realCost (box j) (box (j+1)) (concentratedGap box k j)) ≤
      (((List.ofFn (concentratedCost box)).foldl max 0):ℝ) := by
  have H : (∑ j : Fin 5, realCost (box j) (box (j+1)) (concentratedGap box k j)) ≤
      (concentratedCost box k:ℝ) := by
    unfold concentratedCost
    rw [panel_sum_ofFn_eq_finset_sum,Nat.cast_sum]
    apply Finset.sum_le_sum
    intro j _
    have hm : decide (firstKnot ≤ lower box j ∧ lower box j+slack box ≤ knot 6) ∈
      List.ofFn (fun j : Fin 5 => decide (firstKnot ≤ lower box j ∧ lower box j+slack box ≤ knot 6)) :=
      List.mem_ofFn.mpr ⟨j,rfl⟩
    have hj := of_decide_eq_true (List.all_eq_true.mp hRange _ hm)
    apply real_cost_le_upper
    · exact hj.1.trans (Nat.le_add_right _ _)
    · unfold concentratedGap
      split_ifs <;> omega
  have hmem : (concentratedCost box k : ℝ) ∈
      (do let a ← List.ofFn (concentratedCost box); pure (a:ℝ) : List ℝ) :=
    mem_lift_nat _ _ (List.mem_ofFn.mpr ⟨k,rfl⟩)
  exact H.trans ((list_max_dominates_real _ 0).2 _ hmem)

#print axioms real_cost_le_upper
#print axioms real_concentrated_cost_le

end
end Erdos1084.PaperBUniform.OpenWheelManyGrid
