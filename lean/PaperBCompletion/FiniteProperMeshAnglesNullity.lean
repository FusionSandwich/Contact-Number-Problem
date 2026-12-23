import PaperBCompletion.FiniteProperMeshAnglesSupport

/-! Distinct literal proper facets meet on an actual null great circle.
Finite angular additivity is derived from these actual null overlaps. -/
namespace Erdos1084.PaperBCompletion
open Erdos1084.Chain3D Erdos1084.Chain3D.PaperB Set MeasureTheory Classical
open scoped BigOperators RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 400000
set_option maxRecDepth 4096

theorem finiteMesh_distinct_sets_missing (a b c d e f : Pt)
    (h1 : LinearIndependent ℝ ![a,b,c]) (h2 : LinearIndependent ℝ ![d,e,f])
    (hne : ({a,b,c}:Set Pt)≠{d,e,f}) : ∃k : Fin 3,![a,b,c] k∉({d,e,f}:Set Pt) := by
  classical
  by_contra! H
  obtain ⟨hab,hac,hbc⟩ := properSplit_literal_distinct a b c h1
  obtain ⟨hde,hdf,hef⟩ := properSplit_literal_distinct d e f h2
  have hc1 : ({a,b,c}:Finset Pt).card=3 := by simp [hab,hac,hbc]
  have hc2 : ({d,e,f}:Finset Pt).card=3 := by simp [hde,hdf,hef]
  have hsub : ({a,b,c}:Finset Pt)⊆{d,e,f} := by
    intro q hq
    simp only [Finset.mem_insert,Finset.mem_singleton] at hq
    rcases hq with rfl|rfl|rfl
    · simpa using H 0
    · simpa using H 1
    · simpa using H 2
  have heq := Finset.eq_of_subset_of_card_le hsub (by rw [hc1,hc2])
  apply hne
  ext p
  have H := Finset.ext_iff.mp heq p
  simpa using H

theorem finiteMesh_distinct_triangle_inter_null (a b c d e f : Pt)
    (h1 : ActualProperConeTriangle a b c) (h2 : ActualProperConeTriangle d e f)
    (hne : ({a,b,c}:Set Pt)≠{d,e,f}) (hconf : ConeTrianglesConforming a b c d e f) :
    solidAngle (sphericalMinorTriangle a b c∩sphericalMinorTriangle d e f)=0 := by
  obtain ⟨k,hk⟩ := finiteMesh_distinct_sets_missing a b c d e f h1.independent h2.independent hne
  obtain ⟨L,hL,hzero⟩ := finiteMesh_commonFace_missing_coordinate a b c d e f h1.independent k hk
  have hn : L≠0 := by
    intro he
    rw [he,LinearMap.zero_apply] at hL
    norm_num at hL
  apply measure_mono_null (t:={p:UnitDirections | L (p:Pt)=0}) _
    (finiteMesh_linear_hyperplane_null L hn)
  intro p hp
  apply hzero (p:Pt)
  rw [←hconf]
  exact hp

/-- Generic finite actual-angular additivity with only derived null overlap. -/
theorem finiteMesh_real_area_iUnion {ι : Type*} [Fintype ι] (F : ι → Set UnitDirections)
    (hm : ∀i,MeasurableSet (F i)) (hd : ∀i j,i≠j → solidAngle (F i∩F j)=0) :
    solidAngle.real (⋃i,F i)=∑i,solidAngle.real (F i) := by
  have ha : Pairwise (Function.onFun (AEDisjoint solidAngle) F) := fun i j hij=>hd i j hij
  have H := measure_iUnion₀ ha (fun i=>(hm i).nullMeasurableSet)
  change (solidAngle (⋃i,F i)).toReal=∑i,(solidAngle (F i)).toReal
  rw [H,tsum_fintype,ENNReal.toReal_sum (fun i _=>measure_ne_top solidAngle (F i))]

#print axioms finiteMesh_distinct_sets_missing
#print axioms finiteMesh_distinct_triangle_inter_null
#print axioms finiteMesh_real_area_iUnion
end
end Erdos1084.PaperBCompletion
