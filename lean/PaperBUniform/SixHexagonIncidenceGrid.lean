import PaperBUniform.SixHexagonCensusGrid
import Init.Data.List.OfFn

/-! The four triangular faces and their side occurrences for the two
labelled hexagon graphs. A diagonal has two occurrences but an edge
needs only one occurrence to fund its triangle-area loss. -/
namespace Erdos1084.PaperBUniform.SixHexagonCensusGrid

def shapeEdge (central : Bool) (a b : Fin 6) : Bool :=
  if central then centralEdge a b else pathEdge a b

def shapeTriangle (central : Bool) (k : Fin 4) : Fin 6 × Fin 6 × Fin 6 :=
  if central then
    match k.val with
    | 0 => (0,1,5) | 1 => (1,2,3) | 2 => (1,3,5) | _ => (3,4,5)
  else
    match k.val with
    | 0 => (0,1,5) | 1 => (1,2,5) | 2 => (2,3,4) | _ => (2,4,5)

def shapeTriangleTest (central : Bool) (t : Fin 6 × Fin 6 × Fin 6) : Bool :=
  shapeEdge central t.1 t.2.1 && shapeEdge central t.1 t.2.2 && shapeEdge central t.2.1 t.2.2

theorem shape_triangle_slots : ∀ central : Bool,
    triangleSlots.filter (shapeTriangleTest central) = List.ofFn (shapeTriangle central) := by decide

theorem shape_triangle_short : ∀ (central : Bool) (k : Fin 4),
    shapeTriangleTest central (shapeTriangle central k) = true := by decide

theorem shape_triangle_injective : ∀ (central : Bool) (i j : Fin 4),
    shapeTriangle central i = shapeTriangle central j → i = j := by decide

def shapeSide (central : Bool) (k : Fin 4) (j : Fin 3) : Fin 6 × Fin 6 :=
  let (a,b,c) := shapeTriangle central k
  match j.val with
  | 0 => (a,b) | 1 => (a,c) | _ => (b,c)

theorem shape_side_short : ∀ (central : Bool) (k : Fin 4) (j : Fin 3),
    shapeEdge central (shapeSide central k j).1 (shapeSide central k j).2 = true := by decide

theorem shape_short_edges_covered : ∀ (central : Bool) (i j : Fin 6),
    shapeEdge central i j = true →
      ∃ (k : Fin 4) (s : Fin 3),
        shapeSide central k s = (i,j) ∨ shapeSide central k s = (j,i) := by decide

def hexagonBoundaryPairs : List (Fin 6 × Fin 6) :=
  [(0,1),(1,2),(2,3),(3,4),(4,5),(0,5)]

def shapeExtraPairs (central : Bool) : List (Fin 6 × Fin 6) :=
  if central then [(0,2),(0,3),(0,4),(1,4),(2,4),(2,5)]
  else [(0,2),(0,3),(0,4),(1,3),(1,4),(3,5)]

private def triangleSideOccurrences (central : Bool) : List (Fin 6 × Fin 6) :=
  (List.ofFn (fun k => List.ofFn (shapeSide central k))).flatten

/-- In units of half a lens, each unordered pair starts with weight two.
Its weight is then spent on the incident triangles or retained at the
boundary or at a nonshort pair. -/
theorem shape_lens_multiplicity : ∀ (central : Bool) (i j : Fin 6),
    (if i < j then 2 else 0) =
      (triangleSideOccurrences central).count (i,j) +
      hexagonBoundaryPairs.count (i,j) + 2 * (shapeExtraPairs central).count (i,j) := by decide

#print axioms shape_triangle_slots
#print axioms shape_short_edges_covered
#print axioms shape_lens_multiplicity

end Erdos1084.PaperBUniform.SixHexagonCensusGrid
