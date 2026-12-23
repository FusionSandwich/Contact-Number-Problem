import PaperBCompletion.FiniteProperMeshAnglesNullity
import PaperBCompletion.FiniteProperMeshAnglesNeighborhood
import PaperBCompletion.ActualProperTriangleCornerCap
import Chain3D.PaperBCapIntegration

/-! Generic finite proper spherical mesh angle closure. The actual mesh
hypotheses are explicit; no area, angle-closure, or Euler premise is used. -/
namespace Erdos1084.PaperBCompletion
open Erdos1084.Chain3D Erdos1084.Chain3D.PaperB Set MeasureTheory Classical
open scoped BigOperators RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 600000
set_option maxRecDepth 4096

def finiteMeshFacetAngle (u : Pt) (t : Pt×Pt×Pt) : ℝ := by
  classical
  exact if u=t.1 then actualTriangleAngle t.1 t.2.1 t.2.2 else
    if u=t.2.1 then actualTriangleAngle t.2.1 t.1 t.2.2 else
      actualTriangleAngle t.2.2 t.1 t.2.1

def finiteMeshIncidentAngle (u : Pt) (t : Pt×Pt×Pt) : ℝ := by
  classical
  exact if u∈finiteMeshTripleVertices t then finiteMeshFacetAngle u t else 0

theorem finiteMesh_incident_corner_cap_area (t : Pt×Pt×Pt)
    (h : ActualProperConeTriangle t.1 t.2.1 t.2.2) (u : Pt)
    (hu : u∈finiteMeshTripleVertices t) :
    ∃c0 : ℝ,0<c0 ∧ c0<1 ∧ ∀d : ℝ,c0≤d → d≤1 →
      solidAngle.real (unitCap u d∩sphericalMinorTriangle t.1 t.2.1 t.2.2)=
        (1-d)*finiteMeshFacetAngle u t := by
  classical
  rcases t with ⟨a,b,c⟩
  change u∈({a,b,c}:Set Pt) at hu
  obtain ⟨hab,hac,hbc⟩ := properSplit_literal_distinct a b c h.independent
  rcases hu with hu|hu|hu
  · subst u
    simpa [finiteMeshFacetAngle] using actual_proper_triangle_corner_cap_area h
  · subst u
    obtain ⟨c0,hc0,hc1,H⟩ := actual_proper_triangle_corner_cap_area
      (properSplit_triangle_swap_first h)
    have hs : sphericalMinorTriangle b a c=sphericalMinorTriangle a b c := by
      ext p
      change (p:Pt)∈nonnegativeThreeCone b a c ↔ (p:Pt)∈nonnegativeThreeCone a b c
      rw [nonnegativeThreeCone_swap_first b a c]
    refine ⟨c0,hc0,hc1,?_⟩
    intro d hd hd1
    have K := H d hd hd1
    rw [hs] at K
    simpa [finiteMeshFacetAngle,Ne.symm hab] using K
  · subst u
    obtain ⟨c0,hc0,hc1,H⟩ := actual_proper_triangle_corner_cap_area
      (properSplit_triangle_swap_first (properSplit_triangle_swap_last h))
    have hs : sphericalMinorTriangle c a b=sphericalMinorTriangle a b c := by
      ext p
      change (p:Pt)∈nonnegativeThreeCone c a b ↔ (p:Pt)∈nonnegativeThreeCone a b c
      rw [←nonnegativeThreeCone_rotate a b c]
    refine ⟨c0,hc0,hc1,?_⟩
    intro d hd hd1
    have K := H d hd hd1
    rw [hs] at K
    simpa [finiteMeshFacetAngle,Ne.symm hac,Ne.symm hbc] using K

/-- Sum of actual intrinsic corner angles at EVERY actual mesh vertex.
The finite mesh is an explicit generic hypothesis, not an asserted packing mesh. -/
theorem finiteProperMesh_actual_angle_closure {ι : Type*} [Fintype ι]
    (T : ι → Pt×Pt×Pt)
    (hT : ∀i,ActualProperConeTriangle (T i).1 (T i).2.1 (T i).2.2)
    (hdistinct : ∀i j,i≠j → finiteMeshTripleVertices (T i)≠finiteMeshTripleVertices (T j))
    (hconf : ∀i j,ConeTrianglesConforming (T i).1 (T i).2.1 (T i).2.2
      (T j).1 (T j).2.1 (T j).2.2)
    (hcover : (⋃i,sphericalMinorTriangle (T i).1 (T i).2.1 (T i).2.2)=univ)
    (u : Pt) (hu : ∃i,u∈finiteMeshTripleVertices (T i)) :
    (∑i,finiteMeshIncidentAngle u (T i))=2*Real.pi := by
  classical
  have HI (i : ι) : ∃c0 : ℝ,0<c0 ∧ c0<1 ∧ ∀d : ℝ,c0≤d → d≤1 →
      solidAngle.real (unitCap u d∩sphericalMinorTriangle (T i).1 (T i).2.1 (T i).2.2)=
        (1-d)*finiteMeshIncidentAngle u (T i) := by
    by_cases hi : u∈finiteMeshTripleVertices (T i)
    · obtain ⟨c0,hc0,hc1,H⟩ := finiteMesh_incident_corner_cap_area (T i) (hT i) u hi
      exact ⟨c0,hc0,hc1,fun d hd hd1=>by simpa only [finiteMeshIncidentAngle,if_pos hi] using H d hd hd1⟩
    · obtain ⟨c0,hc0,hc1,H⟩ := finiteMesh_nonincident_cap_avoid T hT hconf u hu i hi
      refine ⟨c0,hc0,hc1,?_⟩
      intro d hd hd1
      have he : unitCap u d∩sphericalMinorTriangle (T i).1 (T i).2.1 (T i).2.2=∅ := by
        ext p
        constructor
        · rintro ⟨hp,hf⟩
          exact (H p (hd.trans hp)) hf
        · exact False.elim
      simp [he,finiteMeshIncidentAngle,hi,Measure.real]
  choose ci hci0 hci1 harea using HI
  obtain ⟨C,hC0,hC1,hC⟩ := finiteMesh_uniform_threshold (Finset.univ:Finset ι) ci
    (fun i _=>hci1 i)
  let d : ℝ := (1+C)/2
  have hd0 : 0<d := by dsimp only [d];linarith only [hC0]
  have hd1 : d<1 := by dsimp only [d];linarith only [hC1]
  have hCd : C≤d := by dsimp only [d];linarith only [hC1]
  let F : ι → Set UnitDirections := fun i=>unitCap u d∩
    sphericalMinorTriangle (T i).1 (T i).2.1 (T i).2.2
  have hm (i : ι) : MeasurableSet (F i) :=
    (unitCap_isClosed u d).measurableSet.inter (actual_proper_triangle_isClosed (hT i)).measurableSet
  have hn (i j : ι) (hij : i≠j) : solidAngle (F i∩F j)=0 := by
    apply measure_mono_null (t:=sphericalMinorTriangle (T i).1 (T i).2.1 (T i).2.2∩
      sphericalMinorTriangle (T j).1 (T j).2.1 (T j).2.2) _
      (finiteMesh_distinct_triangle_inter_null _ _ _ _ _ _ (hT i) (hT j)
        (hdistinct i j hij) (hconf i j))
    intro p hp
    exact ⟨hp.1.2,hp.2.2⟩
  have HS := finiteMesh_real_area_iUnion F hm hn
  have hU : (⋃i,F i)=unitCap u d := by
    dsimp only [F]
    rw [←Set.inter_iUnion,hcover,Set.inter_univ]
  rw [hU] at HS
  have HA (i : ι) : solidAngle.real (F i)=(1-d)*finiteMeshIncidentAngle u (T i) :=
    harea i d ((hC i (Finset.mem_univ i)).trans hCd) hd1.le
  have H : (1-d)*(∑i,finiteMeshIncidentAngle u (T i))=(1-d)*(2*Real.pi) := by
    calc
      _=∑i,(1-d)*finiteMeshIncidentAngle u (T i) := Finset.mul_sum _ _ _
      _=∑i,solidAngle.real (F i) := Finset.sum_congr rfl (fun i _=>(HA i).symm)
      _=solidAngle.real (unitCap u d) := HS.symm
      _=2*Real.pi*(1-d) := unitCap_real_area u (finiteMesh_vertex_norm T hT u hu) d hd0 hd1.le
      _=_ := by ring
  exact mul_left_cancel₀ (sub_pos.mpr hd1).ne' H

/-- Literal incident-facet filter form for downstream finite mesh counting. -/
theorem finiteProperMesh_actual_angle_closure_filter {ι : Type*} [Fintype ι]
    (T : ι → Pt×Pt×Pt)
    (hT : ∀i,ActualProperConeTriangle (T i).1 (T i).2.1 (T i).2.2)
    (hdistinct : ∀i j,i≠j → finiteMeshTripleVertices (T i)≠finiteMeshTripleVertices (T j))
    (hconf : ∀i j,ConeTrianglesConforming (T i).1 (T i).2.1 (T i).2.2
      (T j).1 (T j).2.1 (T j).2.2)
    (hcover : (⋃i,sphericalMinorTriangle (T i).1 (T i).2.1 (T i).2.2)=univ)
    (u : Pt) (hu : ∃i,u∈finiteMeshTripleVertices (T i)) :
    (∑i∈Finset.univ.filter (fun i=>u∈finiteMeshTripleVertices (T i)),finiteMeshFacetAngle u (T i))=
      2*Real.pi := by
  classical
  simpa only [Finset.sum_filter,finiteMeshIncidentAngle] using
    finiteProperMesh_actual_angle_closure T hT hdistinct hconf hcover u hu

#print axioms finiteMesh_incident_corner_cap_area
#print axioms finiteProperMesh_actual_angle_closure
#print axioms finiteProperMesh_actual_angle_closure_filter
end
end Erdos1084.PaperBCompletion
