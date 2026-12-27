import Mathlib.Algebra.BigOperators.Field
import PaperBUniform.PhysicalContactFree
import PaperBUniform.SixHexagonCapCorrection
import PaperBUniform.SixHexagonTriangleArea
import PaperBUniform.SixHexagonTriangleOverlap
import Chain3D.PaperBAssemblyLedger

/-! At the physical radius the four short triangles cancel the interior
short lenses. Only half of the six boundary lenses and the six nonshort
lenses remain in the free-area upper bound. -/
namespace Erdos1084.PaperBUniform

open Set MeasureTheory Chain3D Chain3D.PaperB PaperBCompletion SixHexagonCensusGrid
open scoped BigOperators RealInnerProductSpace

noncomputable section

/-- All six pairs absent from the short graph, in either labelling. -/
def hexagonExtraLens (central : Bool) (L : Fin 6 → Fin 6 → ℝ) : ℝ :=
  ((shapeExtraPairs central).map (fun p => L p.1 p.2)).sum

private def hexagonBoundaryLens (L : Fin 6 → Fin 6 → ℝ) : ℝ :=
  (hexagonBoundaryPairs.map (fun p => L p.1 p.2)).sum

private def triangleSideLens (central : Bool) (L : Fin 6 → Fin 6 → ℝ) (k : Fin 4) : ℝ :=
  let t := shapeTriangle central k
  L t.1 t.2.1+L t.1 t.2.2+L t.2.1 t.2.2

private theorem hexagon_lens_cancellation (central : Bool) (L : Fin 6 → Fin 6 → ℝ) :
    (∑ i : Fin 6, ∑ j : Fin 6, if i < j then L i j else 0) -
        (∑ k, triangleSideLens central L k)/2 =
      hexagonBoundaryLens L/2+hexagonExtraLens central L := by
  cases central <;>
    norm_num [Fin.sum_univ_succ,Fin.sum_univ_zero,triangleSideLens,shapeTriangle,
      hexagonBoundaryLens,hexagonExtraLens,hexagonBoundaryPairs,shapeExtraPairs] <;> ring

open Classical in
/-- Physical area upper bound for either shape. After paying the triangular
area loss, the only geometric input here is the six nonshort lens budget
and a common bound for the six boundary lenses. -/
theorem six_hexagon_exposure_of_lens_budgets {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (hd : contactDeg X o = 6)
    (he : (contactShortGraph X o).edgeFinset.card = 9)
    (hMax : ∀ u : ContactStarVertex X o, Fintype.card (ActualShortNeighbor u) ≤ 4)
    (hShape : actualNontriangularLengths (o:=o) hX = [6])
    (central : Bool) (v : Fin 6 ≃ ContactStarVertex X o)
    (hEdge : ∀ i j, shapeEdge central i j = true ↔ (contactShortGraph X o).Adj (v i) (v j))
    (short extra : ℝ)
    (hShort : ∀ i j, shapeEdge central i j = true →
      solidAngle.real (unitLens (contactStarRay (v i)) (contactStarRay (v j)) (100000/158731)) ≤ short)
    (hExtra : hexagonExtraLens central (fun i j =>
      solidAngle.real (unitLens (contactStarRay (v i)) (contactStarRay (v j)) (100000/158731))) ≤ extra) :
    let d : ℝ := 100000/158731
    actualContactArea X o ≤ (158731/100000:ℝ)^2 *
      (d*(4*Real.pi-4*triangleBaseArea-starTotalShortDistortion X o/3) -
        4*Real.pi*(1-d)+3*short+extra) := by
  classical
  dsimp only
  let d : ℝ := 100000/158731
  let C (i : Fin 6) := unitCap (contactStarRay (v i)) d
  let L (i j : Fin 6) := solidAngle.real (C i ∩ C j)
  let T := triangleOfShape central v hEdge
  let area (k : Fin 4) := solidAngle.real (actualShortTriangleFace hX (T k)).val
  let triple (k : Fin 4) := solidAngle.real (finiteCapIntersection C (hexagonTriangleVertices central k))
  have hc : Fintype.card (ContactStarVertex X o) = 6 := (contactStarVertex_card X o).trans hd
  have hconn := actual_dense_short_graph_connected hX (o:=o) (by omega) (by omega) (by omega)
  obtain ⟨e,heq⟩ := shape_triangle_orbit_numbering hX hconn hc hShape central v hEdge
  have hArea : 4*triangleBaseArea+starTotalShortDistortion X o/3 ≤ ∑ k, area k := by
    have H := six_hexagon_triangular_area_lower hX hd he hMax hShape
    have hEq (k : Fin 4) : area k = actualDenseTriangleFaceArea hX (e k).val := by
      unfold area actualDenseTriangleFaceArea T
      rw [heq k]
    simp_rw [hEq]
    rw [Equiv.sum_comp e (fun r => actualDenseTriangleFaceArea hX r.val)]
    rw [←Finset.sum_subtype (actualDenseTriangleOrbits (o:=o) hX)
      (fun _ => Iff.rfl) (actualDenseTriangleFaceArea hX)]
    exact H
  have hTriple (k : Fin 4) :
      d*area k-Real.pi*(1-d)+triangleSideLens central L k/2 ≤ triple k := by
    let p := shapeTriangle central k
    have hSet : finiteCapIntersection C (hexagonTriangleVertices central k) =
        (C p.1 ∩ C p.2.1) ∩ C p.2.2 := by
      have hV : hexagonTriangleVertices central k = {p.1,p.2.1,p.2.2} := by
        unfold hexagonTriangleVertices p
        cases shapeTriangle central k
        rfl
      rw [hV,finiteCapIntersection_triple]
      ext w
      simp only [Set.mem_inter_iff]
      tauto
    have H := short_triangle_physical_triple_overlap_lower hX (T k)
    change d*area k-Real.pi*(1-d)+(L p.1 p.2.1+L p.2.1 p.2.2+L p.2.2 p.1)/2 ≤
      solidAngle.real ((C p.1 ∩ C p.2.1) ∩ C p.2.2) at H
    rw [show L p.2.2 p.1 = L p.1 p.2.2 by
      unfold L
      rw [Set.inter_comm]] at H
    unfold triple triangleSideLens
    rw [hSet]
    linarith only [H]
  have hTS := Finset.sum_le_sum (fun k (_ : k ∈ (Finset.univ : Finset (Fin 4))) => hTriple k)
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,←Finset.sum_div] at hTS
  have hFour : (∑ _k : Fin 4,Real.pi*(1-d)) = 4*Real.pi*(1-d) := by
    norm_num [Finset.sum_const,nsmul_eq_mul] <;> ring
  rw [hFour] at hTS
  have hCap (i : Fin 6) : solidAngle.real (C i) = 2*Real.pi*(1-d) :=
    unitCap_real_area _ (contactStarRay_norm (v i)) _ (by norm_num [d]) (by norm_num [d])
  have hCS : (∑ i, solidAngle.real (C i)) = 12*Real.pi*(1-d) := by
    norm_num [hCap,Finset.sum_const,nsmul_eq_mul] <;> ring
  have hFree := finite_cap_free_hexagon_correction solidAngle C
    (fun i => (unitCap_isClosed (contactStarRay (v i)) d).measurableSet) central
  rw [solidAngle_real_univ,hCS] at hFree
  change solidAngle.real (⋃ i, C i)ᶜ ≤ 4*Real.pi-12*Real.pi*(1-d)+
    (∑ i : Fin 6, ∑ j : Fin 6, if i < j then L i j else 0)-∑ k, triple k at hFree
  have hN : hexagonExtraLens central L ≤ extra := hExtra
  have hS (i j : Fin 6) (hij : shapeEdge central i j = true) : L i j ≤ short := hShort i j hij
  have hB : hexagonBoundaryLens L ≤ 6*short := by
    simp only [hexagonBoundaryLens,hexagonBoundaryPairs,List.map_cons,List.map_nil,
      List.sum_cons,List.sum_nil,add_zero]
    linarith only [hS 0 1 (by cases central <;> decide),hS 1 2 (by cases central <;> decide),
      hS 2 3 (by cases central <;> decide),hS 3 4 (by cases central <;> decide),
      hS 4 5 (by cases central <;> decide),hS 0 5 (by cases central <;> decide)]
  have hTri := mul_le_mul_of_nonneg_left hArea (show 0 ≤ d by norm_num [d])
  have hCompare : solidAngle.real (contactFreeUnitDirections X o) ≤ solidAngle.real (⋃ i, C i)ᶜ :=
    by simpa only [Set.univ_inter] using
      actual_region_contact_free_le_closed_cap_complement v Set.univ
  have hcancel : (∑ i : Fin 6, ∑ j : Fin 6, if i < j then L i j else 0) -
        (∑ k, triangleSideLens central L k)/2 =
      hexagonBoundaryLens L/2+hexagonExtraLens central L := by
    convert hexagon_lens_cancellation central L
  have hBound : solidAngle.real (contactFreeUnitDirections X o) ≤
      d*(4*Real.pi-4*triangleBaseArea-starTotalShortDistortion X o/3) -
        4*Real.pi*(1-d)+3*short+extra := by
    clear_value d
    linarith only [hCompare,hFree,hTS,hTri,hN,hB,hcancel]
  exact mul_le_mul_of_nonneg_left hBound (sq_nonneg (158731/100000:ℝ))

#print axioms six_hexagon_exposure_of_lens_budgets

end
end Erdos1084.PaperBUniform
