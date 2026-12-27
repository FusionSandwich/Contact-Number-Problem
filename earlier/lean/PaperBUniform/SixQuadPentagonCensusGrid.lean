import PaperBUniform.SixHexagonCensusGrid

/-! The same normalized 512 masks as for the hexagon, now with exactly
three triangles. Each admissible row either has the quadrilateral–
pentagon graph or exhibits a flip pair with a third common neighbour. -/
namespace Erdos1084.PaperBUniform.SixQuadPentagonCensusGrid

open SixHexagonCensusGrid

set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

def quadPentagonEdge (a b : Fin 6) : Bool :=
  let i := min a.val b.val
  let j := max a.val b.val
  decide ((j = i+1 ∧ j ≤ 4) ∨ (i = 0 ∧ j = 4) ∨ (j = 5 ∧ (i = 0 ∨ 2 ≤ i ∧ i ≤ 4)))

structure Witness where
  flipTriple : Bool
  labels : List (Fin 6)

def label (w : Witness) (j : Fin 6) : Fin 6 := w.labels[j.val]!

abbrev Relabels (m : Nat) (w : Witness) : Prop :=
  (∀ i j : Fin 6, label w i = label w j → i = j) ∧
    if w.flipTriple then
      edge m (label w 2) (label w 3) = true ∧
        (∀ j ∈ ([2,3,4] : List (Fin 6)),
          edge m (label w 0) (label w j) = true ∧ edge m (label w 1) (label w j) = true)
    else ∀ i j : Fin 6, edge m (label w i) (label w j) = quadPentagonEdge i j

instance (m : Nat) (w : Witness) : Decidable (Relabels m w) := by
  unfold Relabels
  split <;> infer_instance

private def rows : List (Nat × Witness) := [
  (90,⟨true,[2,3,0,1,4,5]⟩),
  (114,⟨true,[2,3,0,1,4,5]⟩),
  (120,⟨true,[2,3,0,1,4,5]⟩),
  (165,⟨true,[2,3,0,1,5,4]⟩),
  (177,⟨true,[2,3,0,1,5,4]⟩),
  (180,⟨true,[2,3,0,1,5,4]⟩),
  (210,⟨true,[2,3,0,1,4,5]⟩),
  (216,⟨true,[2,3,0,1,4,5]⟩),
  (225,⟨true,[2,3,0,1,5,4]⟩),
  (228,⟨true,[2,3,0,1,5,4]⟩),
  (278,⟨true,[0,4,1,2,5,3]⟩),
  (281,⟨true,[1,4,0,2,5,3]⟩),
  (282,⟨true,[2,5,0,1,4,3]⟩),
  (293,⟨true,[2,4,0,1,5,3]⟩),
  (294,⟨true,[1,5,0,2,4,3]⟩),
  (297,⟨true,[0,5,1,2,4,3]⟩),
  (326,⟨true,[0,4,1,3,5,2]⟩),
  (329,⟨true,[1,4,0,3,5,2]⟩),
  (330,⟨true,[3,5,0,1,4,2]⟩),
  (353,⟨false,[2,5,4,3,1,0]⟩),
  (354,⟨false,[3,4,5,2,1,0]⟩),
  (356,⟨false,[2,5,4,3,0,1]⟩),
  (360,⟨false,[3,4,5,2,0,1]⟩),
  (368,⟨true,[2,3,0,1,4,5]⟩),
  (389,⟨true,[3,4,0,1,5,2]⟩),
  (390,⟨true,[1,5,0,3,4,2]⟩),
  (393,⟨true,[0,5,1,3,4,2]⟩),
  (401,⟨false,[3,5,4,2,1,0]⟩),
  (402,⟨false,[2,4,5,3,1,0]⟩),
  (404,⟨false,[3,5,4,2,0,1]⟩),
  (408,⟨false,[2,4,5,3,0,1]⟩),
  (432,⟨true,[2,3,0,1,5,4]⟩),
  (464,⟨true,[2,3,0,1,4,5]⟩),
  (480,⟨true,[2,3,0,1,5,4]⟩)]

def witness (m : Nat) : Witness :=
  match rows.find? (fun row => row.1 == m) with
  | some row => row.2
  | none => ⟨false,[]⟩

private abbrev RowGate (m : Nat) : Prop :=
  Admissible m → triangleCount m = 3 → Relabels m (witness m)

private def checkBlock (b : Nat) : Bool :=
  (List.range 32).all (fun r => decide (RowGate (32*b+r)))

private theorem block_0 : checkBlock 0 = true := by decide
private theorem block_1 : checkBlock 1 = true := by decide
private theorem block_2 : checkBlock 2 = true := by decide
private theorem block_3 : checkBlock 3 = true := by decide
private theorem block_4 : checkBlock 4 = true := by decide
private theorem block_5 : checkBlock 5 = true := by decide
private theorem block_6 : checkBlock 6 = true := by decide
private theorem block_7 : checkBlock 7 = true := by decide
private theorem block_8 : checkBlock 8 = true := by decide
private theorem block_9 : checkBlock 9 = true := by decide
private theorem block_10 : checkBlock 10 = true := by decide
private theorem block_11 : checkBlock 11 = true := by decide
private theorem block_12 : checkBlock 12 = true := by decide
private theorem block_13 : checkBlock 13 = true := by decide
private theorem block_14 : checkBlock 14 = true := by decide
private theorem block_15 : checkBlock 15 = true := by decide

private theorem block_cases : ∀ b : Fin 16,
    b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 ∨ b = 7 ∨
    b = 8 ∨ b = 9 ∨ b = 10 ∨ b = 11 ∨ b = 12 ∨ b = 13 ∨ b = 14 ∨ b = 15 := by decide

private theorem checked_blocks (b : Fin 16) : checkBlock b.val = true := by
  rcases block_cases b with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst b
  · exact block_0
  · exact block_1
  · exact block_2
  · exact block_3
  · exact block_4
  · exact block_5
  · exact block_6
  · exact block_7
  · exact block_8
  · exact block_9
  · exact block_10
  · exact block_11
  · exact block_12
  · exact block_13
  · exact block_14
  · exact block_15

theorem census_gate (m : Fin 512) (hm : Admissible m.val) (htri : triangleCount m.val = 3) :
    Relabels m.val (witness m.val) := by
  let b : Fin 16 := ⟨m.val/32,(Nat.div_lt_iff_lt_mul (by decide : 0 < 32)).mpr m.isLt⟩
  let r := m.val%32
  have hr : r ∈ List.range 32 := List.mem_range.mpr (Nat.mod_lt _ (by decide))
  have hb := checked_blocks b
  unfold checkBlock at hb
  have H := List.all_eq_true.mp hb r hr
  have he : 32*b.val+r = m.val := Nat.div_add_mod m.val 32
  rw [he] at H
  exact of_decide_eq_true H hm htri

#print axioms census_gate

end Erdos1084.PaperBUniform.SixQuadPentagonCensusGrid
