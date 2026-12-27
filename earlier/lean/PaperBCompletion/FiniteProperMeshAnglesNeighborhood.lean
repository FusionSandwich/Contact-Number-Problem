import PaperBCompletion.FiniteProperMeshAnglesSupport
import PaperBCompletion.ActualProperTriangleCapThreshold

/-! A sufficiently small ACTUAL CLOSED cap misses every nonincident facet.
The neighborhoods are derived from closed proper facets, not supplied. -/
namespace Erdos1084.PaperBCompletion
open Erdos1084.Chain3D Erdos1084.Chain3D.PaperB Set MeasureTheory Classical
open scoped RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 400000
set_option maxRecDepth 4096

theorem finiteMesh_closed_cap_subset_open (u : UnitDirections) (O : Set UnitDirections)
    (hO : IsOpen O) (hu : u∈O) :
    ∃c0 : ℝ,0<c0 ∧ c0<1 ∧ ∀p:UnitDirections,c0≤⟪(p:Pt),(u:Pt)⟫ → p∈O := by
  obtain ⟨δ,hδ,hball⟩ := Metric.isOpen_iff.mp hO u hu
  let m : ℝ := min (δ^2/4) (1/2)
  have hm : 0<m := lt_min (div_pos (sq_pos_of_pos hδ) (by norm_num)) (by norm_num)
  have hmhalf : m≤(1/2:ℝ) := min_le_right _ _
  have hmdelta : m≤δ^2/4 := min_le_left _ _
  refine ⟨1-m,by linarith only [hmhalf],by linarith only [hm],?_⟩
  intro p hp
  have hu1 : ‖(u:Pt)‖=1 := by simpa only [Metric.mem_sphere,dist_zero_right] using u.property
  have hp1 : ‖(p:Pt)‖=1 := by simpa only [Metric.mem_sphere,dist_zero_right] using p.property
  have H := norm_sub_sq_real (p:Pt) (u:Pt)
  rw [hp1,hu1] at H
  have hsq : ‖(p:Pt)-(u:Pt)‖^2<δ^2 := by
    nlinarith only [H,hp,hmdelta,sq_pos_of_pos hδ]
  have hd : ‖(p:Pt)-(u:Pt)‖<δ := by
    nlinarith only [hsq,hδ,norm_nonneg ((p:Pt)-(u:Pt))]
  apply hball
  change dist (p:Pt) (u:Pt)<δ
  simpa only [dist_eq_norm] using hd

theorem finiteMesh_vertex_norm {ι : Type*} (T : ι → Pt×Pt×Pt)
    (hT : ∀i,ActualProperConeTriangle (T i).1 (T i).2.1 (T i).2.2)
    (u : Pt) (hu : ∃i,u∈finiteMeshTripleVertices (T i)) : ‖u‖=1 := by
  obtain ⟨i,hi⟩ := hu
  rcases hi with rfl|rfl|rfl
  · exact (hT i).norm_a
  · exact (hT i).norm_b
  · exact (hT i).norm_c

theorem finiteMesh_nonincident_cap_avoid {ι : Type*} (T : ι → Pt×Pt×Pt)
    (hT : ∀i,ActualProperConeTriangle (T i).1 (T i).2.1 (T i).2.2)
    (hconf : ∀i j,ConeTrianglesConforming (T i).1 (T i).2.1 (T i).2.2
      (T j).1 (T j).2.1 (T j).2.2)
    (u : Pt) (hu : ∃i,u∈finiteMeshTripleVertices (T i)) (j : ι)
    (hj : u∉finiteMeshTripleVertices (T j)) :
    ∃c0 : ℝ,0<c0 ∧ c0<1 ∧ ∀p:UnitDirections,c0≤⟪(p:Pt),u⟫ →
      p∉sphericalMinorTriangle (T j).1 (T j).2.1 (T j).2.2 := by
  have hun := finiteMesh_vertex_norm T hT u hu
  let U : UnitDirections := ⟨u,by simpa only [Metric.mem_sphere,dist_zero_right] using hun⟩
  have hnot : U∉sphericalMinorTriangle (T j).1 (T j).2.1 (T j).2.2 := by
    intro hp
    obtain ⟨i,hi⟩ := hu
    apply hj
    exact finiteMesh_original_generator_mem_other (T i).1 (T i).2.1 (T i).2.2
      (T j).1 (T j).2.1 (T j).2.2 (hT i).independent (hconf i j) u hi hp
  exact finiteMesh_closed_cap_subset_open U _ (actual_proper_triangle_isClosed (hT j)).isOpen_compl hnot

/-- A bounded finite maximum, with positivity even for an empty index set. -/
theorem finiteMesh_uniform_threshold {ι : Type*} (I : Finset ι) (c : ι → ℝ)
    (hc : ∀i∈I,c i<1) : ∃C : ℝ,0<C ∧ C<1 ∧ ∀i∈I,c i≤C := by
  classical
  induction I using Finset.induction_on with
  | empty => exact ⟨1/2,by norm_num,by norm_num,by simp⟩
  | @insert a I ha ih =>
    obtain ⟨C,hC0,hC1,hC⟩ := ih (fun i hi=>hc i (Finset.mem_insert_of_mem hi))
    refine ⟨max (c a) C,lt_of_lt_of_le hC0 (le_max_right _ _),
      max_lt (hc a (Finset.mem_insert_self _ _)) hC1,?_⟩
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl|hi
    · exact le_max_left _ _
    · exact le_trans (hC i hi) (le_max_right _ _)

#print axioms finiteMesh_closed_cap_subset_open
#print axioms finiteMesh_nonincident_cap_avoid
#print axioms finiteMesh_uniform_threshold
end
end Erdos1084.PaperBCompletion
