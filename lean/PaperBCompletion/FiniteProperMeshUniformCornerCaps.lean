import PaperBCompletion.FiniteProperMeshAngles

/-! A single derived small-cap threshold for ALL actual facets at a mesh
vertex. Nonincident closed facets contribute zero. This is the local
measure calculation already used for angle closure, exposed for regional
accounts; no selected-region coverage or Euler premise is required. -/
namespace Erdos1084.PaperBCompletion
open Erdos1084.Chain3D Erdos1084.Chain3D.PaperB Set MeasureTheory Classical
open scoped RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 600000

theorem finiteProperMesh_uniform_corner_cap_area {ι : Type*} [Fintype ι]
    (T : ι → Pt×Pt×Pt)
    (hT : ∀i,ActualProperConeTriangle (T i).1 (T i).2.1 (T i).2.2)
    (hconf : ∀i j,ConeTrianglesConforming (T i).1 (T i).2.1 (T i).2.2
      (T j).1 (T j).2.1 (T j).2.2)
    (u : Pt) (hu : ∃i,u∈finiteMeshTripleVertices (T i)) :
    ∃C : ℝ,0<C ∧ C<1 ∧ ∀d : ℝ,C≤d → d≤1 → ∀i,
      solidAngle.real (unitCap u d∩sphericalMinorTriangle (T i).1 (T i).2.1 (T i).2.2)=
        (1-d)*finiteMeshIncidentAngle u (T i) := by
  classical
  have HI (i : ι) : ∃c0 : ℝ,0<c0 ∧ c0<1 ∧ ∀d : ℝ,c0≤d → d≤1 →
      solidAngle.real (unitCap u d∩sphericalMinorTriangle (T i).1 (T i).2.1 (T i).2.2)=
        (1-d)*finiteMeshIncidentAngle u (T i) := by
    by_cases hi : u∈finiteMeshTripleVertices (T i)
    · obtain ⟨c0,hc0,hc1,H⟩ := finiteMesh_incident_corner_cap_area (T i) (hT i) u hi
      exact ⟨c0,hc0,hc1,fun d hd hd1=>by
        simpa only [finiteMeshIncidentAngle,if_pos hi] using H d hd hd1⟩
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
  exact ⟨C,hC0,hC1,fun d hd hd1 i=>
    harea i d ((hC i (Finset.mem_univ i)).trans hd) hd1⟩

#print axioms finiteProperMesh_uniform_corner_cap_area
end
end Erdos1084.PaperBCompletion
