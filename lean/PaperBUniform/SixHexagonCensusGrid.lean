import Init.Data.Nat.Bitwise
import Init.Data.List.Nat.Range

/-! Six-vertex graph census for the hexagonal face. Two triangles
sharing an edge are labelled 012 and 013. The five edges of those
triangles are fixed and 23 is absent (otherwise these vertices form a
short four-clique). The remaining nine slots are the bits of the mask. -/
namespace Erdos1084.PaperBUniform.SixHexagonCensusGrid

set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

def edge (m : Nat) (a b : Fin 6) : Bool :=
  match min a.val b.val, max a.val b.val with
  | 0,1 | 0,2 | 0,3 | 1,2 | 1,3 => true
  | 0,4 => m.testBit 0
  | 0,5 => m.testBit 1
  | 1,4 => m.testBit 2
  | 1,5 => m.testBit 3
  | 2,4 => m.testBit 4
  | 2,5 => m.testBit 5
  | 3,4 => m.testBit 6
  | 3,5 => m.testBit 7
  | 4,5 => m.testBit 8
  | _,_ => false

def vertices : List (Fin 6) := [0,1,2,3,4,5]

def triangleSlots : List (Fin 6 × Fin 6 × Fin 6) := [
  (0,1,2),(0,1,3),(0,1,4),(0,1,5),(0,2,3),(0,2,4),(0,2,5),(0,3,4),(0,3,5),(0,4,5),
  (1,2,3),(1,2,4),(1,2,5),(1,3,4),(1,3,5),(1,4,5),(2,3,4),(2,3,5),(2,4,5),(3,4,5)]

def triangleCount (m : Nat) : Nat :=
  (triangleSlots.filter fun (a,b,c) => edge m a b && edge m a c && edge m b c).length

def degreeCount (m : Nat) (a : Fin 6) : Nat := (vertices.filter (edge m a)).length

def bitCount (m : Nat) : Nat := ((List.range 9).filter m.testBit).length

abbrev Admissible (m : Nat) : Prop :=
  bitCount m = 4 ∧ ∀ a : Fin 6, degreeCount m a ≤ 4

abbrev DegreeGate (m : Nat) : Prop :=
  (vertices.map (degreeCount m)).sum = 2*(5+bitCount m)

inductive Shape where
  | clique
  | wheel
  | central
  | path
  deriving DecidableEq

structure Witness where
  shape : Shape
  labels : List (Fin 6)

def label (w : Witness) (j : Fin 6) : Fin 6 := w.labels[j.val]!

def centralEdge (a b : Fin 6) : Bool :=
  let i := min a.val b.val
  let j := max a.val b.val
  decide (j=i+1 ∨ (i=0 ∧ j=5) ∨ (i=1 ∧ (j=3 ∨ j=5)) ∨ (i=3 ∧ j=5))

def pathEdge (a b : Fin 6) : Bool :=
  let i := min a.val b.val
  let j := max a.val b.val
  decide (j=i+1 ∨ (i=0 ∧ j=5) ∨ (i=1 ∧ j=5) ∨ (i=2 ∧ (j=4 ∨ j=5)))

def firstFour (i : Fin 4) : Fin 6 := ⟨i.val, Nat.lt_trans i.isLt (by decide)⟩
def rimSlot (i : Fin 4) : Fin 6 := ⟨i.val+1, Nat.lt_trans (Nat.succ_lt_succ i.isLt) (by decide)⟩

abbrev Relabels (m : Nat) (w : Witness) : Prop :=
  (∀ i j : Fin 6, label w i = label w j → i = j) ∧
    match w.shape with
    | .clique => ∀ i j : Fin 4, i ≠ j → edge m (label w (firstFour i)) (label w (firstFour j)) = true
    | .wheel => ∀ i : Fin 4, edge m (label w 0) (label w (rimSlot i)) = true ∧
        edge m (label w (rimSlot i)) (label w (rimSlot (i+1))) = true
    | .central => ∀ i j : Fin 6, edge m (label w i) (label w j) = centralEdge i j
    | .path => ∀ i j : Fin 6, edge m (label w i) (label w j) = pathEdge i j

instance (m : Nat) (w : Witness) : Decidable (Relabels m w) := by
  unfold Relabels
  cases w.shape <;> infer_instance

def rows : List (Nat × Witness) := [
  (53,⟨.clique,[0,1,2,4,3,5]⟩),
  (54,⟨.central,[3,0,5,2,4,1]⟩),
  (57,⟨.central,[3,0,4,2,5,1]⟩),
  (58,⟨.clique,[0,1,2,5,3,4]⟩),
  (85,⟨.clique,[0,1,2,4,3,5]⟩),
  (86,⟨.wheel,[1,0,2,4,3,5]⟩),
  (89,⟨.wheel,[0,1,2,4,3,5]⟩),
  (101,⟨.clique,[0,1,3,4,2,5]⟩),
  (102,⟨.path,[4,3,0,5,2,1]⟩),
  (105,⟨.path,[4,3,1,5,2,0]⟩),
  (106,⟨.clique,[0,1,2,5,3,4]⟩),
  (113,⟨.wheel,[0,1,2,4,3,5]⟩),
  (116,⟨.wheel,[1,0,2,4,3,5]⟩),
  (149,⟨.clique,[0,1,2,4,3,5]⟩),
  (150,⟨.path,[4,2,0,5,3,1]⟩),
  (153,⟨.path,[4,2,1,5,3,0]⟩),
  (154,⟨.clique,[0,1,3,5,2,4]⟩),
  (166,⟨.wheel,[0,1,2,5,3,4]⟩),
  (169,⟨.wheel,[1,0,2,5,3,4]⟩),
  (170,⟨.clique,[0,1,2,5,3,4]⟩),
  (178,⟨.wheel,[0,1,2,5,3,4]⟩),
  (184,⟨.wheel,[1,0,2,5,3,4]⟩),
  (197,⟨.clique,[0,1,3,4,2,5]⟩),
  (198,⟨.central,[2,0,5,3,4,1]⟩),
  (201,⟨.central,[2,0,4,3,5,1]⟩),
  (202,⟨.clique,[0,1,3,5,2,4]⟩),
  (209,⟨.wheel,[0,1,2,4,3,5]⟩),
  (212,⟨.wheel,[1,0,2,4,3,5]⟩),
  (226,⟨.wheel,[0,1,2,5,3,4]⟩),
  (232,⟨.wheel,[1,0,2,5,3,4]⟩),
  (277,⟨.clique,[0,1,2,4,3,5]⟩),
  (298,⟨.clique,[0,1,2,5,3,4]⟩),
  (305,⟨.path,[3,1,2,5,4,0]⟩),
  (306,⟨.path,[3,1,2,4,5,0]⟩),
  (308,⟨.path,[3,0,2,5,4,1]⟩),
  (312,⟨.path,[3,0,2,4,5,1]⟩),
  (325,⟨.clique,[0,1,3,4,2,5]⟩),
  (337,⟨.wheel,[0,1,2,4,3,5]⟩),
  (340,⟨.wheel,[1,0,2,4,3,5]⟩),
  (394,⟨.clique,[0,1,3,5,2,4]⟩),
  (418,⟨.wheel,[0,1,2,5,3,4]⟩),
  (424,⟨.wheel,[1,0,2,5,3,4]⟩),
  (449,⟨.path,[2,1,3,5,4,0]⟩),
  (450,⟨.path,[2,1,3,4,5,0]⟩),
  (452,⟨.path,[2,0,3,5,4,1]⟩),
  (456,⟨.path,[2,0,3,4,5,1]⟩)]

def witness (m : Nat) : Witness :=
  match rows.find? (fun row => row.1 == m) with
  | some row => row.2
  | none => ⟨.central,[]⟩

abbrev RowGate (m : Nat) : Prop :=
  Admissible m → 4 ≤ triangleCount m → Relabels m (witness m)

def checkBlock (b : Nat) : Bool :=
  (List.range 32).all (fun r => decide (DegreeGate (32*b+r) ∧ RowGate (32*b+r)))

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

private theorem block_cases : ∀ b : Fin 16, b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 ∨ b = 7 ∨ b = 8 ∨ b = 9 ∨ b = 10 ∨ b = 11 ∨ b = 12 ∨ b = 13 ∨ b = 14 ∨ b = 15 := by decide

private theorem block_gates (b : Fin 16) : checkBlock b.val = true := by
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

private theorem checked_mask (m : Fin 512) : DegreeGate m.val ∧ RowGate m.val := by
  let b : Fin 16 := ⟨m.val/32,(Nat.div_lt_iff_lt_mul (by decide : 0 < 32)).mpr m.isLt⟩
  let r := m.val%32
  have hr : r ∈ List.range 32 := List.mem_range.mpr (Nat.mod_lt _ (by decide))
  have hb := block_gates b
  unfold checkBlock at hb
  have H := List.all_eq_true.mp hb r hr
  have he : 32*b.val+r = m.val := Nat.div_add_mod m.val 32
  rw [he] at H
  exact of_decide_eq_true H

theorem degree_sum_gate (m : Fin 512) : DegreeGate m.val := (checked_mask m).1

theorem census_gate (m : Fin 512) (hm : Admissible m.val) (htri : 4 ≤ triangleCount m.val) :
    Relabels m.val (witness m.val) := (checked_mask m).2 hm htri

#print axioms degree_sum_gate
#print axioms census_gate

end Erdos1084.PaperBUniform.SixHexagonCensusGrid
