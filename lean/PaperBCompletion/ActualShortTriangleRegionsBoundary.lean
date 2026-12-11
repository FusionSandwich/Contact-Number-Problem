import PaperBCompletion.ActualShortTriangleRegionsCone

/-! The actual triangle boundary consists of original short arcs, and no
other original separated contact ray belongs even to the closed triangle. -/
namespace Erdos1084.PaperBCompletion
open Set Erdos1084.Chain3D Erdos1084.Chain3D.PaperB
open scoped RealInnerProductSpace BigOperators
noncomputable section

theorem shortTriangleClosed_coeff_sum_pos {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (t : ActualShortTriangle X o) (p : UnitDirections)
    (hp : p∈actualShortTriangleClosed hX t) :
    0<shortTriangleCoord hX t (p:Pt) 0+shortTriangleCoord hX t (p:Pt) 1+
      shortTriangleCoord hX t (p:Pt) 2 := by
  by_contra hn
  have H0 := hp 0
  have H1 := hp 1
  have H2 := hp 2
  have hz0 : shortTriangleCoord hX t (p:Pt) 0=0 := by linarith
  have hz1 : shortTriangleCoord hX t (p:Pt) 1=0 := by linarith
  have hz2 : shortTriangleCoord hX t (p:Pt) 2=0 := by linarith
  have he := shortTriangleCoord_reconstruct_three hX t (p:Pt)
  simp only [hz0,hz1,hz2,zero_smul,zero_add] at he
  have hnorm : ‖(p:Pt)‖=1 := by simpa only [Metric.mem_sphere,dist_zero_right] using p.property
  rw [he,norm_zero] at hnorm
  norm_num at hnorm

theorem shortTriangleClosed_boundary_arcs {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (t : ActualShortTriangle X o) :
    actualShortTriangleClosed hX t \ actualShortTriangleInterior hX t⊆
      sphericalMinorArc (contactStarRay t.a) (contactStarRay t.b) ∪
      sphericalMinorArc (contactStarRay t.a) (contactStarRay t.c) ∪
      sphericalMinorArc (contactStarRay t.b) (contactStarRay t.c) := by
  intro p hp
  have hs := shortTriangleClosed_coeff_sum_pos hX t p hp.1
  have he := shortTriangleCoord_reconstruct_three hX t (p:Pt)
  have hnorm : ‖(p:Pt)‖=1 := by simpa only [Metric.mem_sphere,dist_zero_right] using p.property
  have hr : rayPoint (p:Pt)=(p:Pt) := by simp only [rayPoint,hnorm,inv_one,one_smul]
  have hn := hp.2
  change ¬∀i,0<shortTriangleCoord hX t (p:Pt) i at hn
  push_neg at hn
  obtain ⟨i,hi⟩ := hn
  have hz : shortTriangleCoord hX t (p:Pt) i=0 := le_antisymm hi (hp.1 i)
  fin_cases i
  · change shortTriangleCoord hX t (p:Pt) 0=0 at hz
    right
    refine ⟨_,_,hp.1 1,hp.1 2,?_,?_⟩
    · linarith only [hs,hz]
    · rw [hz,zero_smul,zero_add] at he
      rw [←he,hr]
  · change shortTriangleCoord hX t (p:Pt) 1=0 at hz
    left;right
    refine ⟨_,_,hp.1 0,hp.1 2,?_,?_⟩
    · linarith only [hs,hz]
    · rw [hz,zero_smul,add_zero] at he
      rw [←he,hr]
  · change shortTriangleCoord hX t (p:Pt) 2=0 at hz
    left;left
    refine ⟨_,_,hp.1 0,hp.1 1,?_,?_⟩
    · linarith only [hs,hz]
    · rw [hz,zero_smul,add_zero] at he
      rw [←he,hr]

theorem shortTriangleClosed_boundary_subset_trace {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (t : ActualShortTriangle X o) :
    actualShortTriangleClosed hX t \ actualShortTriangleInterior hX t⊆actualSphericalTrace X o := by
  intro p hp
  rcases shortTriangleClosed_boundary_arcs hX t hp with (hp|hp)|hp
  · exact Or.inr (Set.mem_iUnion.mpr ⟨⟨(t.a,t.b),t.ab⟩,hp⟩)
  · exact Or.inr (Set.mem_iUnion.mpr ⟨⟨(t.a,t.c),t.ac⟩,hp⟩)
  · exact Or.inr (Set.mem_iUnion.mpr ⟨⟨(t.b,t.c),t.bc⟩,hp⟩)

theorem shortTriangle_no_other_original_ray {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (t : ActualShortTriangle X o) (z : ContactStarVertex X o)
    (hza : z≠t.a) (hzb : z≠t.b) (hzc : z≠t.c) :
    complementaryVertexDirection z∉actualShortTriangleClosed hX t := by
  rw [actualShortTriangleClosed_eq]
  exact actualSphericalTriangle_no_separated_ray _ _ _ (contactStarRay_norm t.a)
    (contactStarRay_norm t.b) (contactStarRay_norm t.c) t.ab.2.le t.ac.2.le t.bc.2.le
    (complementaryVertexDirection z)
    (contactStarRay_inner_le_half hX t.a z hza.symm)
    (contactStarRay_inner_le_half hX t.b z hzb.symm)
    (contactStarRay_inner_le_half hX t.c z hzc.symm)

theorem shortTriangleInterior_no_original_vertex {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (t : ActualShortTriangle X o) (z : ContactStarVertex X o) :
    complementaryVertexDirection z∉actualShortTriangleInterior hX t := by
  intro hp
  by_cases ha : z=t.a
  · have H := hp 1
    have hv := shortTriangleCoord_vertex hX t 0 1
    change shortTriangleCoord hX t (contactStarRay t.a) 1=0 at hv
    change 0<shortTriangleCoord hX t (contactStarRay z) 1 at H
    rw [ha,hv] at H
    exact lt_irrefl _ H
  by_cases hb : z=t.b
  · have H := hp 0
    have hv := shortTriangleCoord_vertex hX t 1 0
    change shortTriangleCoord hX t (contactStarRay t.b) 0=0 at hv
    change 0<shortTriangleCoord hX t (contactStarRay z) 0 at H
    rw [hb,hv] at H
    exact lt_irrefl _ H
  by_cases hc : z=t.c
  · have H := hp 0
    have hv := shortTriangleCoord_vertex hX t 2 0
    change shortTriangleCoord hX t (contactStarRay t.c) 0=0 at hv
    change 0<shortTriangleCoord hX t (contactStarRay z) 0 at H
    rw [hc,hv] at H
    exact lt_irrefl _ H
  exact shortTriangle_no_other_original_ray hX t z ha hb hc (fun i=>(hp i).le)

#print axioms shortTriangleClosed_boundary_arcs
#print axioms shortTriangleClosed_boundary_subset_trace
#print axioms shortTriangle_no_other_original_ray
#print axioms shortTriangleInterior_no_original_vertex
end
end Erdos1084.PaperBCompletion
