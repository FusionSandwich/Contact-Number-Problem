import PaperBUniform.SixQuadPentagonCensusGrid

/-! The two boundary cycles of the surviving labelled short graph,
with a reflection that reverses the chain of triangles at vertex 5. -/
namespace Erdos1084.PaperBUniform.SixQuadPentagonWalkGrid

open SixQuadPentagonCensusGrid

def reflect (i : Fin 6) : Fin 6 :=
  match i.val with
  | 0 => 2 | 1 => 1 | 2 => 0 | 3 => 4 | 4 => 3 | _ => 5

theorem reflect_involutive : ∀ i : Fin 6, reflect (reflect i) = i := by decide

theorem reflect_preserves_edge : ∀ i j : Fin 6,
    quadPentagonEdge (reflect i) (reflect j) = quadPentagonEdge i j := by decide

def quadVertex (i : Fin 4) : Fin 6 :=
  match i.val with
  | 0 => 0 | 1 => 5 | 2 => 2 | _ => 1

def pentVertex (i : Fin 5) : Fin 6 := ⟨i.val, Nat.lt_trans i.isLt (by decide)⟩

theorem quad_vertex_injective : ∀ i j, quadVertex i = quadVertex j → i = j := by decide

theorem pent_vertex_injective : ∀ i j, pentVertex i = pentVertex j → i = j := by decide

theorem quad_walk_edge : ∀ i, quadPentagonEdge (quadVertex i) (quadVertex (i+1)) = true := by decide

theorem pent_walk_edge : ∀ i, quadPentagonEdge (pentVertex i) (pentVertex (i+1)) = true := by decide

#print axioms reflect_preserves_edge
#print axioms quad_walk_edge
#print axioms pent_walk_edge

end Erdos1084.PaperBUniform.SixQuadPentagonWalkGrid
