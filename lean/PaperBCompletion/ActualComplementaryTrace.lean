import PaperBCompletion.ActualComplementaryArc
import PaperBCompletion.ActualDartOrbits
import PaperBCompletion.SphericalTriangleMeasureArcs
import Chain3D.PaperBDiskDebit
import Mathlib.Geometry.Manifold.Instances.Sphere

/-! The actual finite drawing, its open complement and genuine connected regions.
Isolated original contact vertices are retained. No Euler or orbit/face premise. -/
namespace Erdos1084.PaperBCompletion
open Set MeasureTheory Erdos1084.Chain3D Erdos1084.Chain3D.PaperB
open scoped RealInnerProductSpace
noncomputable section

def complementaryVertexDirection {X : Finset Pt} {o : Pt}
    (u : ContactStarVertex X o) : UnitDirections :=
  ⟨contactStarRay u,by simpa only [Metric.mem_sphere,dist_zero_right] using contactStarRay_norm u⟩

def complementarySphereArcPoint (u v : Pt) (hu : ‖u‖=1) (hv : ‖v‖=1)
    (hc : (1/3 : ℝ)≤⟪u,v⟫) (t : ComplementaryArcInterval) : UnitDirections :=
  ⟨complementaryArcPoint u v t,by
    rw [Metric.mem_sphere,dist_zero_right]
    exact rayPoint_norm_one _ (complementaryArcVector_norm_pos u v hu hv hc t)⟩

theorem complementary_sphericalArc_isCompact (u v : Pt) (hu : ‖u‖=1) (hv : ‖v‖=1)
    (hc : (1/3 : ℝ)≤⟪u,v⟫) : IsCompact (sphericalMinorArc u v) := by
  have hr : Set.range (complementarySphereArcPoint u v hu hv hc)=sphericalMinorArc u v := by
    ext p
    constructor
    · rintro ⟨t,rfl⟩
      exact (complementaryArcPoint_range u v).subset ⟨t,rfl⟩
    · intro hp
      obtain ⟨t,ht⟩ := (complementaryArcPoint_range u v).symm.subset hp
      exact ⟨t,Subtype.ext ht⟩
  rw [←hr]
  exact isCompact_range ((complementaryArcPoint_continuous u v hu hv hc).subtype_mk _)

/-- Includes isolated vertices; every unoriented edge occurs twice, harmlessly, as a set. -/
def actualSphericalTrace (X : Finset Pt) (o : Pt) : Set UnitDirections :=
  Set.range (@complementaryVertexDirection X o) ∪
    ⋃ d : ActualStarDart X o, sphericalMinorArc (contactStarRay d.fst) (contactStarRay d.snd)

def actualComplement (X : Finset Pt) (o : Pt) : Set UnitDirections :=
  (actualSphericalTrace X o)ᶜ

def actualComplementaryRegion (X : Finset Pt) (o : Pt) (p : UnitDirections) : Set UnitDirections :=
  connectedComponentIn (actualComplement X o) p

theorem actualSphericalTrace_isCompact (X : Finset Pt) (o : Pt) :
    IsCompact (actualSphericalTrace X o) := by
  classical
  apply (Set.finite_range (@complementaryVertexDirection X o)).isCompact.union
  apply isCompact_iUnion
  intro d
  exact complementary_sphericalArc_isCompact _ _ (contactStarRay_norm _) (contactStarRay_norm _)
    d.adj.2.le

theorem actualComplement_isOpen (X : Finset Pt) (o : Pt) : IsOpen (actualComplement X o) :=
  (actualSphericalTrace_isCompact X o).isClosed.isOpen_compl

/-- Obtained from the actual stereographic charts of the two-dimensional sphere. -/
local instance complementarySphere_locallyConnected : LocallyConnectedSpace UnitDirections :=
  ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) UnitDirections

theorem actualComplementaryRegion_isOpen (X : Finset Pt) (o : Pt) (p : UnitDirections) :
    IsOpen (actualComplementaryRegion X o p) :=
  (actualComplement_isOpen X o).connectedComponentIn

theorem actualComplementaryRegion_isConnected {X : Finset Pt} {o : Pt} {p : UnitDirections}
    (hp : p ∈ actualComplement X o) : IsConnected (actualComplementaryRegion X o p) :=
  isConnected_connectedComponentIn_iff.mpr hp

theorem actualComplementaryRegion_subset (X : Finset Pt) (o : Pt) (p : UnitDirections) :
    actualComplementaryRegion X o p ⊆ actualComplement X o := connectedComponentIn_subset _ _

theorem actualComplementaryRegion_eq_or_disjoint (X : Finset Pt) (o : Pt) (p q : UnitDirections) :
    actualComplementaryRegion X o p=actualComplementaryRegion X o q ∨
      Disjoint (actualComplementaryRegion X o p) (actualComplementaryRegion X o q) := by
  by_cases h : ∃r, r∈actualComplementaryRegion X o p ∧ r∈actualComplementaryRegion X o q
  · obtain ⟨r,hrp,hrq⟩ := h
    exact Or.inl ((connectedComponentIn_eq hrp).trans (connectedComponentIn_eq hrq).symm)
  · exact Or.inr (Set.disjoint_left.mpr (by intro r hrp hrq; exact h ⟨r,hrp,hrq⟩))

theorem actualComplement_eq_union_regions (X : Finset Pt) (o : Pt) :
    actualComplement X o=⋃p∈actualComplement X o,actualComplementaryRegion X o p := by
  apply Set.Subset.antisymm
  · intro p hp
    exact Set.mem_iUnion.mpr ⟨p,Set.mem_iUnion.mpr ⟨hp,mem_connectedComponentIn hp⟩⟩
  · intro p hp
    obtain ⟨q,hq⟩ := Set.mem_iUnion.mp hp
    obtain ⟨_,hpq⟩ := Set.mem_iUnion.mp hq
    exact actualComplementaryRegion_subset X o q hpq

private theorem complementary_direction_norm (p : UnitDirections) : ‖(p:Pt)‖=1 := by
  simpa only [Metric.mem_sphere,dist_zero_right] using p.property

private theorem complementary_singleton_null (p : UnitDirections) :
    solidAngle ({p}:Set UnitDirections)=0 := by
  apply measure_mono_null (t:=unitCap (p:Pt) 1)
  · intro q hq
    have he := Set.mem_singleton_iff.mp hq
    subst q
    change (1:ℝ)≤⟪(p:Pt),(p:Pt)⟫
    rw [real_inner_self_eq_norm_sq,complementary_direction_norm]
    norm_num
  · rw [unitCap_solidAngle _ (complementary_direction_norm p) 1 (by norm_num) (by norm_num)]
    norm_num

theorem actualSphericalTrace_solidAngle_zero {X : Finset Pt} {o : Pt} (hX : UnitSeparated X) :
    solidAngle (actualSphericalTrace X o)=0 := by
  classical
  apply measure_union_null
  · have he : Set.range (@complementaryVertexDirection X o)=
        ⋃u : ContactStarVertex X o,({complementaryVertexDirection u}:Set UnitDirections) := by
      ext p
      constructor
      · rintro ⟨u,rfl⟩
        exact Set.mem_iUnion.mpr ⟨u,Set.mem_singleton _⟩
      · intro hp
        obtain ⟨u,hu⟩ := Set.mem_iUnion.mp hp
        exact ⟨u,(Set.mem_singleton_iff.mp hu).symm⟩
    rw [he]
    exact measure_iUnion_null (fun u=>complementary_singleton_null _)
  · apply measure_iUnion_null
    intro d
    exact actual_short_arc_solidAngle_zero _ _ (contactStarRay_norm _) (contactStarRay_norm _)
      d.adj.2.le (contactStarRay_inner_le_half hX _ _ d.adj.1)

/-- Actual free directions avoid the complete trace, including its original isolated vertices. -/
theorem contactFree_subset_actualComplement (X : Finset Pt) (o : Pt) :
    contactFreeUnitDirections X o ⊆ actualComplement X o := by
  intro p hp ht
  rcases ht with hv|he
  · obtain ⟨u,hu⟩ := hv
    have hm : u.val∈contactNeighbors X o := by rw [←contactStarSites_eq_neighbors];exact u.property
    have H := hp u.val hm
    have hh : (p:Pt)=contactStarRay u := congrArg Subtype.val hu.symm
    change (158731/100000:ℝ)*⟪(p:Pt),contactStarRay u⟫≤1 at H
    rw [hh,real_inner_self_eq_norm_sq,contactStarRay_norm] at H
    norm_num at H
  · obtain ⟨d,hd⟩ := Set.mem_iUnion.mp he
    have H := short_arc_endpoint_coverage _ _ (contactStarRay_norm d.fst) (contactStarRay_norm d.snd)
      d.adj.2.le (p:Pt) hd
    have hm (u : ContactStarVertex X o) : u.val∈contactNeighbors X o := by
      rw [←contactStarSites_eq_neighbors];exact u.property
    have H1 := hp d.fst.val (hm d.fst)
    have H2 := hp d.snd.val (hm d.snd)
    change (158731/100000:ℝ)*⟪(p:Pt),contactStarRay d.fst⟫≤1 at H1
    change (158731/100000:ℝ)*⟪(p:Pt),contactStarRay d.snd⟫≤1 at H2
    rw [real_inner_comm] at H1 H2
    rcases H with H|H <;> linarith

#print axioms actualSphericalTrace_isCompact
#print axioms actualComplementaryRegion_isOpen
#print axioms actualSphericalTrace_solidAngle_zero
#print axioms contactFree_subset_actualComplement
end
end Erdos1084.PaperBCompletion
