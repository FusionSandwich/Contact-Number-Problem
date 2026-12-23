import PaperBCompletion.ActualRegionalCounts
import PaperBCompletion.ActualRegionalMeshRank
import PaperBCompletion.ActualDartRegionInjectiveAssembly
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Regional Euler equality is DERIVED by finite global count and nonnegative
deficits. Connectedness and nontriviality of the ORIGINAL graph are retained:
two isolated original trace points would give regional chi zero, not one.
No disk/Jordan, regional Euler, or area premise is supplied. -/
namespace Erdos1084.PaperBCompletion
open Set Erdos1084.Chain3D Erdos1084.Chain3D.PaperB Classical
noncomputable section
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
variable {X : Finset Pt} {o : Pt}

def actualRegionalChi (hX : UnitSeparated X) [Fintype (ActualOriginalMeshFacet (o:=o) hX)]
    (D : ActualAuxDualComponent (o:=o) hX) : ℝ :=
  (Fintype.card (ActualRegionalMeshFacet hX D):ℝ)-((actualRegionalAuxEdgeFinset hX D).card:ℝ)+
    ((actualRegionalFreeVertexFinset hX D).card:ℝ)

theorem actualRegional_global_count_equality (hX : UnitSeparated X)
    [Fintype (ActualOriginalMeshFacet (o:=o) hX)] [Fintype (ActualAuxDualComponent (o:=o) hX)]
    [Nontrivial (ContactStarVertex X o)] (hconn : (contactShortGraph X o).Connected) :
    Fintype.card (ActualOriginalMeshFacet (o:=o) hX)+(actualMeshFreeVertexFinset (o:=o) hX).card=
      (actualMeshAuxEdgeFinset (o:=o) hX).card+Fintype.card (ActualAuxDualComponent (o:=o) hX) := by
  let C := actualOriginalPlaneMesh (o:=o) hX
  let T := actualMeshFacetTriple C
  have HE := finiteProperMesh_euler T (actualMeshFacetTriple_proper C)
    (fun i j hij=>by simpa only [finiteMeshTripleVertices,actualFacetVertices] using
      actualMeshFacetTriple_distinct C i j hij)
    (actualMeshFacetTriple_conforming C) (actualMeshFacetTriple_sphere_cover C)
  have HEnat : (finiteMeshVertexFinset T).card+Fintype.card (ActualOriginalMeshFacet (o:=o) hX)=
      (finiteMeshEdgeFinset T).card+2 := by
    exact_mod_cast (show ((finiteMeshVertexFinset T).card:ℝ)+
      (Fintype.card (ActualOriginalMeshFacet (o:=o) hX):ℝ)=((finiteMeshEdgeFinset T).card:ℝ)+2 by
        linarith only [HE])
  have hU : actualMeshFreeVertexFinset (o:=o) hX⊆finiteMeshVertexFinset T :=
    fun q hq=>(Finset.mem_filter.mp hq).1
  have hA : actualMeshAuxEdgeFinset (o:=o) hX⊆finiteMeshEdgeFinset T :=
    fun e he=>(Finset.mem_filter.mp he).1
  have HV := Finset.card_sdiff_add_card_eq_card hU
  have HA := Finset.card_sdiff_add_card_eq_card hA
  have Hbalance := actual_trace_subdivision_balance (o:=o) hX
  change (finiteMeshEdgeFinset T\actualMeshAuxEdgeFinset (o:=o) hX).card+
    Fintype.card (ContactStarVertex X o)=(contactShortGraph X o).edgeFinset.card+
      (finiteMeshVertexFinset T\actualMeshFreeVertexFinset (o:=o) hX).card at Hbalance
  have Hcards := actual_connected_euler_cardinalities hX hconn
  have Horig : Fintype.card (ContactStarVertex X o)+Nat.card (ActualAuxDualComponent (o:=o) hX)=
      (contactShortGraph X o).edgeFinset.card+2 := by
    rw [Hcards.2.2]
    exact Hcards.1
  rw [Nat.card_eq_fintype_card] at Horig
  omega

theorem actualRegional_chi_sum (hX : UnitSeparated X)
    [Fintype (ActualOriginalMeshFacet (o:=o) hX)] [Fintype (ActualAuxDualComponent (o:=o) hX)]
    [Nontrivial (ContactStarVertex X o)] (hconn : (contactShortGraph X o).Connected) :
    (∑D : ActualAuxDualComponent (o:=o) hX,actualRegionalChi hX D)=
      (Fintype.card (ActualAuxDualComponent (o:=o) hX):ℝ) := by
  have HF : (∑D : ActualAuxDualComponent (o:=o) hX,(Fintype.card (ActualRegionalMeshFacet hX D):ℝ))=
      (Fintype.card (ActualOriginalMeshFacet (o:=o) hX):ℝ) := by
    exact_mod_cast actualRegional_facets_card_sum (o:=o) hX
  have HU : (∑D : ActualAuxDualComponent (o:=o) hX,((actualRegionalFreeVertexFinset hX D).card:ℝ))=
      ((actualMeshFreeVertexFinset (o:=o) hX).card:ℝ) := by
    exact_mod_cast actualRegional_free_vertices_card_sum (o:=o) hX
  have HA : (∑D : ActualAuxDualComponent (o:=o) hX,((actualRegionalAuxEdgeFinset hX D).card:ℝ))=
      ((actualMeshAuxEdgeFinset (o:=o) hX).card:ℝ) := by
    exact_mod_cast actualRegional_aux_edges_card_sum (o:=o) hX
  have HG : (Fintype.card (ActualOriginalMeshFacet (o:=o) hX):ℝ)+
      ((actualMeshFreeVertexFinset (o:=o) hX).card:ℝ)=((actualMeshAuxEdgeFinset (o:=o) hX).card:ℝ)+
        (Fintype.card (ActualAuxDualComponent (o:=o) hX):ℝ) := by
    exact_mod_cast actualRegional_global_count_equality hX hconn
  unfold actualRegionalChi
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,HF,HA,HU]
  linarith only [HG]

theorem actualRegional_deficits_sum_zero (hX : UnitSeparated X)
    [Fintype (ActualOriginalMeshFacet (o:=o) hX)] [Fintype (ActualAuxDualComponent (o:=o) hX)]
    [Nontrivial (ContactStarVertex X o)] (hconn : (contactShortGraph X o).Connected) :
    (∑D : ActualAuxDualComponent (o:=o) hX,(1-actualRegionalChi hX D))=0 := by
  rw [Finset.sum_sub_distrib,actualRegional_chi_sum hX hconn]
  simp

theorem actualRegionalMesh_chi_real_eq_one (hX : UnitSeparated X)
    [Fintype (ActualOriginalMeshFacet (o:=o) hX)] [Nontrivial (ContactStarVertex X o)]
    (hconn : (contactShortGraph X o).Connected) (D : ActualAuxDualComponent (o:=o) hX) :
    (Fintype.card (ActualRegionalMeshFacet hX D):ℝ)-((actualRegionalAuxEdgeFinset hX D).card:ℝ)+
      ((actualRegionalFreeVertexFinset hX D).card:ℝ)=1 := by
  letI : Fintype (ActualAuxDualComponent (o:=o) hX) := Fintype.ofFinite _
  let u : ContactStarVertex X o := Classical.choice hconn.nonempty
  have hn : ∀E∈(Finset.univ:Finset (ActualAuxDualComponent (o:=o) hX)),0≤1-actualRegionalChi hX E := by
    intro E _
    have H := actualRegionalMesh_chi_real_le_one hX u E
    change actualRegionalChi hX E≤1 at H
    linarith only [H]
  have H := (Finset.sum_eq_zero_iff_of_nonneg hn).mp (actualRegional_deficits_sum_zero hX hconn) D (Finset.mem_univ D)
  change actualRegionalChi hX D=1
  linarith only [H]

theorem actualRegionalMesh_chi_eq_one (hX : UnitSeparated X)
    [Fintype (ActualOriginalMeshFacet (o:=o) hX)] [Nontrivial (ContactStarVertex X o)]
    (hconn : (contactShortGraph X o).Connected) (D : ActualAuxDualComponent (o:=o) hX) :
    Fintype.card (ActualRegionalMeshFacet hX D)+(actualRegionalFreeVertexFinset hX D).card=
      (actualRegionalAuxEdgeFinset hX D).card+1 := by
  have H := actualRegionalMesh_chi_real_eq_one hX hconn D
  exact_mod_cast (show (Fintype.card (ActualRegionalMeshFacet hX D):ℝ)+
    ((actualRegionalFreeVertexFinset hX D).card:ℝ)=((actualRegionalAuxEdgeFinset hX D).card:ℝ)+1 by
      linarith only [H])

theorem actualOriginalPlaneMesh_regional_chi_eq_one (hX : UnitSeparated X)
    [Nontrivial (ContactStarVertex X o)] (hconn : (contactShortGraph X o).Connected) :
    letI : Fintype (ActualOriginalMeshFacet (o:=o) hX) := Fintype.ofFinite _
    ∀D : ActualAuxDualComponent (o:=o) hX,Fintype.card (ActualRegionalMeshFacet hX D)+
      (actualRegionalFreeVertexFinset hX D).card=(actualRegionalAuxEdgeFinset hX D).card+1 := by
  letI : Fintype (ActualOriginalMeshFacet (o:=o) hX) := Fintype.ofFinite _
  exact actualRegionalMesh_chi_eq_one hX hconn

#print axioms actualRegional_global_count_equality
#print axioms actualRegional_chi_sum
#print axioms actualRegional_deficits_sum_zero
#print axioms actualRegionalMesh_chi_eq_one
#print axioms actualRegionalMesh_chi_real_eq_one
end
end Erdos1084.PaperBCompletion
