import PaperBCompletion.FiniteProperMeshEdgeUniquenessReorder
import PaperBCompletion.FiniteProperMeshEdgeExistence
import Lean.Elab.Tactic.Omega

/-! At most two facets on a literal edge, derived from exact conformance.
No sphere-cover, incidence, topology, area, angle, or Euler input is used. -/
namespace Erdos1084.PaperBCompletion
open Erdos1084.Chain3D Erdos1084.Chain3D.PaperB Set Classical
noncomputable section
set_option maxHeartbeats 600000
set_option maxRecDepth 4096

def finiteMeshFacetPositiveSide (L : Pt →ₗ[ℝ] ℝ) (t : Pt×Pt×Pt) : Prop :=
  ∃w∈finiteMeshTripleVertices t,0<L w

theorem finiteMesh_edge_support_kernel (u v a : Pt) (h : LinearIndependent ℝ ![u,v,a])
    (L : Pt →ₗ[ℝ] ℝ) (hu : L u=0) (hv : L v=0) (ha : L a=1) :
    LinearMap.ker L=Submodule.span ℝ ({u,v}:Set Pt) := by
  apply le_antisymm
  · intro p hp
    change L p=0 at hp
    obtain ⟨α,β,γ,he⟩ := finiteMesh_edge_basis_coordinates u v a p h
    have H := congrArg L he
    simp only [map_add,_root_.map_smul,hu,hv,ha,smul_eq_mul,mul_zero,mul_one,zero_add] at H
    have hγ : γ=0 := H.symm.trans hp
    rw [he,hγ,zero_smul,add_zero]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  · apply Submodule.span_le.mpr
    intro p hp
    rcases hp with rfl|rfl
    · exact hu
    · exact hv

theorem finiteMesh_edge_positive_third (L : Pt →ₗ[ℝ] ℝ) (u v a : Pt)
    (hu : L u=0) (hv : L v=0)
    (h : ∃w∈({u,v,a}:Set Pt),0<L w) : 0<L a := by
  obtain ⟨w,hw,hwpos⟩ := h
  rcases hw with rfl|rfl|rfl
  · rw [hu] at hwpos
    exact (lt_irrefl _ hwpos).elim
  · rw [hv] at hwpos
    exact (lt_irrefl _ hwpos).elim
  · exact hwpos

variable {ι : Type*}

theorem finiteMesh_edge_positive_side_unique (T : ι → Pt×Pt×Pt)
    (hT : ∀i,ActualProperConeTriangle (T i).1 (T i).2.1 (T i).2.2)
    (hd : ∀i j,i≠j → finiteMeshTripleVertices (T i)≠finiteMeshTripleVertices (T j))
    (hc : ∀i j,ConeTrianglesConforming (T i).1 (T i).2.1 (T i).2.2
      (T j).1 (T j).2.1 (T j).2.2)
    (u v : Pt) (huv : u≠v) (L : Pt →ₗ[ℝ] ℝ) (hu : L u=0) (hv : L v=0)
    (i j : ι) (hui : u∈finiteMeshTripleVertices (T i)) (hvi : v∈finiteMeshTripleVertices (T i))
    (huj : u∈finiteMeshTripleVertices (T j)) (hvj : v∈finiteMeshTripleVertices (T j))
    (hpi : finiteMeshFacetPositiveSide L (T i)) (hpj : finiteMeshFacetPositiveSide L (T j)) : i=j := by
  by_contra hij
  obtain ⟨a,ha,hVa⟩ := finiteMesh_reorder_literal_edge (T i) (hT i) u v hui hvi huv
  obtain ⟨b,hb,hVb⟩ := finiteMesh_reorder_literal_edge (T j) (hT j) u v huj hvj huv
  have hab : a≠b := by intro he;apply hd i j hij;rw [hVa,hVb,he]
  have hconf := finiteMesh_conforming_vertex_set_congr (T i) (T j) (u,v,a) (u,v,b)
    hVa hVb (hc i j)
  have haL : 0<L a := finiteMesh_edge_positive_third L u v a hu hv (by rwa [←hVa])
  have hbL : 0<L b := finiteMesh_edge_positive_third L u v b hu hv (by rwa [←hVb])
  have hn := finiteMesh_edge_other_negative u v a b ha.independent hb.independent hab hconf L hu hv haL
  linarith only [hn,hbL]

theorem finiteMesh_edge_other_side_negative (T : ι → Pt×Pt×Pt)
    (hT : ∀i,ActualProperConeTriangle (T i).1 (T i).2.1 (T i).2.2)
    (hd : ∀i j,i≠j → finiteMeshTripleVertices (T i)≠finiteMeshTripleVertices (T j))
    (hc : ∀i j,ConeTrianglesConforming (T i).1 (T i).2.1 (T i).2.2
      (T j).1 (T j).2.1 (T j).2.2)
    (u v : Pt) (huv : u≠v) (L : Pt →ₗ[ℝ] ℝ) (hu : L u=0) (hv : L v=0)
    (i j : ι) (hij : i≠j)
    (hui : u∈finiteMeshTripleVertices (T i)) (hvi : v∈finiteMeshTripleVertices (T i))
    (huj : u∈finiteMeshTripleVertices (T j)) (hvj : v∈finiteMeshTripleVertices (T j))
    (hpi : finiteMeshFacetPositiveSide L (T i)) :
    ∃w∈finiteMeshTripleVertices (T j),L w<0 := by
  obtain ⟨a,ha,hVa⟩ := finiteMesh_reorder_literal_edge (T i) (hT i) u v hui hvi huv
  obtain ⟨b,hb,hVb⟩ := finiteMesh_reorder_literal_edge (T j) (hT j) u v huj hvj huv
  have hab : a≠b := by intro he;apply hd i j hij;rw [hVa,hVb,he]
  have hconf := finiteMesh_conforming_vertex_set_congr (T i) (T j) (u,v,a) (u,v,b)
    hVa hVb (hc i j)
  have haL : 0<L a := finiteMesh_edge_positive_third L u v a hu hv (by rwa [←hVa])
  refine ⟨b,?_,finiteMesh_edge_other_negative u v a b ha.independent hb.independent hab hconf L hu hv haL⟩
  rw [hVb]
  simp

theorem finiteMesh_edge_no_three_distinct (T : ι → Pt×Pt×Pt)
    (hT : ∀i,ActualProperConeTriangle (T i).1 (T i).2.1 (T i).2.2)
    (hd : ∀i j,i≠j → finiteMeshTripleVertices (T i)≠finiteMeshTripleVertices (T j))
    (hc : ∀i j,ConeTrianglesConforming (T i).1 (T i).2.1 (T i).2.2
      (T j).1 (T j).2.1 (T j).2.2)
    (u v : Pt) (huv : u≠v) (i j k : ι)
    (hui : u∈finiteMeshTripleVertices (T i)) (hvi : v∈finiteMeshTripleVertices (T i))
    (huj : u∈finiteMeshTripleVertices (T j)) (hvj : v∈finiteMeshTripleVertices (T j))
    (huk : u∈finiteMeshTripleVertices (T k)) (hvk : v∈finiteMeshTripleVertices (T k)) :
    i=j ∨ i=k ∨ j=k := by
  rcases eq_or_ne i j with hij|hij
  · exact Or.inl hij
  rcases eq_or_ne i k with hik|hik
  · exact Or.inr (Or.inl hik)
  obtain ⟨a,ha,hVa⟩ := finiteMesh_reorder_literal_edge (T i) (hT i) u v hui hvi huv
  obtain ⟨L,hL⟩ := faceSupport_coordinate ![u,v,a] ha.independent (2:Fin 3)
  have huL : L u=0 := by simpa using hL 0
  have hvL : L v=0 := by simpa using hL 1
  have haL : L a=1 := by simpa using hL 2
  have hpi : finiteMeshFacetPositiveSide L (T i) := by
    refine ⟨a,?_,by rw [haL];norm_num⟩
    rw [hVa]
    simp
  obtain ⟨b,hb,hbL⟩ := finiteMesh_edge_other_side_negative T hT hd hc u v huv L huL hvL
    i j hij hui hvi huj hvj hpi
  obtain ⟨c,hc',hcL⟩ := finiteMesh_edge_other_side_negative T hT hd hc u v huv L huL hvL
    i k hik hui hvi huk hvk hpi
  have hpj : finiteMeshFacetPositiveSide (-L) (T j) :=
    ⟨b,hb,by simpa only [LinearMap.neg_apply] using neg_pos.mpr hbL⟩
  have hpk : finiteMeshFacetPositiveSide (-L) (T k) :=
    ⟨c,hc',by simpa only [LinearMap.neg_apply] using neg_pos.mpr hcL⟩
  exact Or.inr (Or.inr (finiteMesh_edge_positive_side_unique T hT hd hc u v huv (-L)
    (by simp only [LinearMap.neg_apply,huL,neg_zero])
    (by simp only [LinearMap.neg_apply,hvL,neg_zero]) j k huj hvj huk hvk hpj hpk))

/-- Literal finite-index incidence bound. Sphere cover is unnecessary for
this upper bound; the separate existence proof must supply the lower bound. -/
theorem finiteProperMesh_edge_incidence_at_most_two [Fintype ι] (T : ι → Pt×Pt×Pt)
    (hT : ∀i,ActualProperConeTriangle (T i).1 (T i).2.1 (T i).2.2)
    (hd : ∀i j,i≠j → finiteMeshTripleVertices (T i)≠finiteMeshTripleVertices (T j))
    (hc : ∀i j,ConeTrianglesConforming (T i).1 (T i).2.1 (T i).2.2
      (T j).1 (T j).2.1 (T j).2.2)
    (u v : Pt) (huv : u≠v) :
    (Finset.univ.filter (fun i=>u∈finiteMeshTripleVertices (T i) ∧
      v∈finiteMeshTripleVertices (T i))).card≤2 := by
  classical
  let I := Finset.univ.filter (fun i=>u∈finiteMeshTripleVertices (T i) ∧
    v∈finiteMeshTripleVertices (T i))
  change I.card≤2
  by_cases hI : I.Nonempty
  · obtain ⟨i,hi⟩ := hI
    have hErase : (I.erase i).card≤1 := Finset.card_le_one.mpr (by
      intro j hj k hk
      obtain ⟨hji,hjI⟩ := Finset.mem_erase.mp hj
      obtain ⟨hki,hkI⟩ := Finset.mem_erase.mp hk
      have hi' := (Finset.mem_filter.mp hi).2
      have hj' := (Finset.mem_filter.mp hjI).2
      have hk' := (Finset.mem_filter.mp hkI).2
      rcases finiteMesh_edge_no_three_distinct T hT hd hc u v huv i j k
        hi'.1 hi'.2 hj'.1 hj'.2 hk'.1 hk'.2 with H|H|H
      · exact (hji H.symm).elim
      · exact (hki H.symm).elim
      · exact H)
    have Hcard := Finset.card_erase_add_one hi
    omega
  · have he : I=∅ := Finset.not_nonempty_iff_eq_empty.mp hI
    rw [he]
    norm_num

/-- Exact incidence for a literal edge that occurs in the actual sphere cover.
The lower bound invokes the separately constructed actual across-edge facet. -/
theorem finiteProperMesh_edge_incidence_exact_two [Fintype ι] (T : ι → Pt×Pt×Pt)
    (hT : ∀i,ActualProperConeTriangle (T i).1 (T i).2.1 (T i).2.2)
    (hd : ∀i j,i≠j → finiteMeshTripleVertices (T i)≠finiteMeshTripleVertices (T j))
    (hc : ∀i j,ConeTrianglesConforming (T i).1 (T i).2.1 (T i).2.2
      (T j).1 (T j).2.1 (T j).2.2)
    (hcover : (⋃i,sphericalMinorTriangle (T i).1 (T i).2.1 (T i).2.2)=univ)
    (u v : Pt) (huv : u≠v)
    (he : ∃i,u∈finiteMeshTripleVertices (T i) ∧ v∈finiteMeshTripleVertices (T i)) :
    (Finset.univ.filter (fun i=>u∈finiteMeshTripleVertices (T i) ∧
      v∈finiteMeshTripleVertices (T i))).card=2 := by
  classical
  let I := Finset.univ.filter (fun i=>u∈finiteMeshTripleVertices (T i) ∧
    v∈finiteMeshTripleVertices (T i))
  change I.card=2
  have hupper : I.card≤2 := finiteProperMesh_edge_incidence_at_most_two T hT hd hc u v huv
  obtain ⟨i,hui,hvi⟩ := he
  obtain ⟨j,hji,huj,hvj⟩ := finiteProperMesh_edge_has_other_facet T hT hc hcover i u v hui hvi
  have hi : i∈I := by simp only [I,Finset.mem_filter,Finset.mem_univ,true_and];exact ⟨hui,hvi⟩
  have hj : j∈I := by simp only [I,Finset.mem_filter,Finset.mem_univ,true_and];exact ⟨huj,hvj⟩
  have hsub : ({i,j}:Finset ι)⊆I := by
    intro k hk
    simp only [Finset.mem_insert,Finset.mem_singleton] at hk
    rcases hk with rfl|rfl
    · exact hi
    · exact hj
  have hp : ({i,j}:Finset ι).card=2 := by simp [Ne.symm hji]
  have hlower : 2≤I.card := by rw [←hp];exact Finset.card_le_card hsub
  exact le_antisymm hupper hlower

#print axioms finiteMesh_edge_support_kernel
#print axioms finiteMesh_edge_positive_side_unique
#print axioms finiteMesh_edge_other_side_negative
#print axioms finiteProperMesh_edge_incidence_at_most_two
#print axioms finiteProperMesh_edge_incidence_exact_two
end
end Erdos1084.PaperBCompletion
