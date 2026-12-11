import PaperBCompletion.ActualShortTriangleRegionsCornerRegistration

/-! Actual triangular-sector hubs. Every local geometric conclusion below
is derived; the all-triangular-sector condition remains explicit. -/
namespace Erdos1084.PaperBCompletion
open Set Erdos1084.Chain3D Erdos1084.Chain3D.PaperB
open scoped RealInnerProductSpace BigOperators
noncomputable section

def ActualTriangularHubSectors {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (u : ContactStarVertex X o) : Prop :=
  ∀i : DartAngleIndex u,∃t : ActualShortTriangle X o,
    actualCyclicSectorRegion hX u i=actualShortTriangleFace hX t

theorem hubRadial_norm_pos {X : Finset Pt} {o : Pt}
    (u : ContactStarVertex X o) (θ r : ℝ) :
    0<‖contactStarRay u+r • dartAngularTangent (contactStarRay u) θ‖ := by
  apply norm_pos_iff.mpr
  intro hz
  have H := congrArg (fun p : Pt=>⟪contactStarRay u,p⟫) hz
  rw [inner_add_right,real_inner_smul_right,dartAngularTangent_orthogonal _ (contactStarRay_norm u) θ,
    mul_zero,real_inner_self_eq_norm_sq,contactStarRay_norm,inner_zero_right] at H
  norm_num at H

def hubRadialPoint {X : Finset Pt} {o : Pt}
    (u : ContactStarVertex X o) (θ r : ℝ) : UnitDirections :=
  ⟨rayPoint (contactStarRay u+r • dartAngularTangent (contactStarRay u) θ),by
    simpa only [Metric.mem_sphere,dist_zero_right] using (rayPoint_norm_one _ (hubRadial_norm_pos u θ r))⟩

theorem hubRadialPoint_continuous {X : Finset Pt} {o : Pt}
    (u : ContactStarVertex X o) (θ : ℝ) : Continuous (hubRadialPoint u θ) := by
  apply Continuous.subtype_mk
  have H : Continuous (fun r : ℝ=>contactStarRay u+r • dartAngularTangent (contactStarRay u) θ) :=
    continuous_const.add (continuous_id.smul continuous_const)
  exact (H.norm.inv₀ (fun r=>(hubRadial_norm_pos u θ r).ne')).smul H

theorem hubRadialPoint_zero {X : Finset Pt} {o : Pt}
    (u : ContactStarVertex X o) (θ : ℝ) :
    hubRadialPoint u θ 0=complementaryVertexDirection u := by
  apply Subtype.ext
  simp only [hubRadialPoint,zero_smul,add_zero,rayPoint,contactStarRay_norm,inv_one,one_smul]
  rfl

theorem actual_cyclic_sector_vertex_mem_closure {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (u : ContactStarVertex X o) (i : DartAngleIndex u) :
    complementaryVertexDirection u∈closure (actualCyclicSectorRegion hX u i).val := by
  let θ := (dartAngleIndexValue u i+dartCyclicSectorEnd u i)/2
  have hθ : θ∈Ioo (dartAngleIndexValue u i) (dartCyclicSectorEnd u i) := by
    have H := dartCyclicSectorEnd_gt u i
    constructor <;> dsimp [θ] <;> linarith only [H]
  have hc : IsClosed (hubRadialPoint u θ ⁻¹' closure (actualCyclicSectorRegion hX u i).val) :=
    isClosed_closure.preimage (hubRadialPoint_continuous u θ)
  have hs : Ioo (0:ℝ) (1/2)⊆hubRadialPoint u θ ⁻¹' closure (actualCyclicSectorRegion hX u i).val := by
    intro r hr
    apply subset_closure
    let s : DartCyclicSectorParameters u i := ⟨⟨r,hr⟩,⟨θ,hθ⟩⟩
    have he : hubRadialPoint u θ r=dartSectorPoint (contactStarRay u) (contactStarRay_norm u) _ _ s := by
      apply Subtype.ext
      rfl
    rw [he]
    exact actualCyclicSectorRegion_contains hX u i s
  have h0 : (0:ℝ)∈closure (Ioo (0:ℝ) (1/2)) := by
    rw [closure_Ioo (by norm_num : (0:ℝ)≠1/2)]
    norm_num
  have H := (closure_minimal hs hc) h0
  change hubRadialPoint u θ 0∈closure (actualCyclicSectorRegion hX u i).val at H
  rwa [hubRadialPoint_zero] at H

theorem actual_triangular_sector_hub_is_corner {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (u : ContactStarVertex X o) (i : DartAngleIndex u)
    (t : ActualShortTriangle X o)
    (hi : actualCyclicSectorRegion hX u i=actualShortTriangleFace hX t) :
    u=t.a ∨ u=t.b ∨ u=t.c := by
  have hs : (actualCyclicSectorRegion hX u i).val⊆actualShortTriangleClosed hX t := by
    rw [hi,actualShortTriangleFace_val]
    intro p hp j
    exact (hp j).le
  have H := (closure_minimal hs (actualShortTriangleClosed_isClosed hX t))
    (actual_cyclic_sector_vertex_mem_closure hX u i)
  by_cases ha : u=t.a
  · exact Or.inl ha
  by_cases hb : u=t.b
  · exact Or.inr (Or.inl hb)
  by_cases hc : u=t.c
  · exact Or.inr (Or.inr hc)
  exact False.elim (shortTriangle_no_other_original_ray hX t u ha hb hc H)

theorem actual_triangular_sector_rebase {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (u : ContactStarVertex X o) (i : DartAngleIndex u)
    (t : ActualShortTriangle X o)
    (hi : actualCyclicSectorRegion hX u i=actualShortTriangleFace hX t) :
    ∃t' : ActualShortTriangle X o,t'.a=u ∧
      actualCyclicSectorRegion hX u i=actualShortTriangleFace hX t' := by
  obtain ha|ha|ha := actual_triangular_sector_hub_is_corner hX u i t hi
  · exact ⟨t,ha.symm,hi⟩
  · exact ⟨t.rotate,ha.symm,hi.trans (actualShortTriangleFace_rotate hX t).symm⟩
  · exact ⟨t.rotate.rotate,ha.symm,hi.trans
      ((actualShortTriangleFace_rotate hX t.rotate).trans (actualShortTriangleFace_rotate hX t)).symm⟩

theorem actual_triangular_sector_acute {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (u : ContactStarVertex X o) (i : DartAngleIndex u)
    (ht : ∃t : ActualShortTriangle X o,actualCyclicSectorRegion hX u i=actualShortTriangleFace hX t) :
    Real.pi/3<dartCyclicSectorEnd u i-dartAngleIndexValue u i ∧
      dartCyclicSectorEnd u i-dartAngleIndexValue u i<Real.pi/2 := by
  obtain ⟨t,hi⟩ := ht
  obtain ⟨t',ha,hlabel⟩ := actual_triangular_sector_rebase hX u i t hi
  subst u
  exact actualShortTriangle_cyclic_gap_acute hX t' i hlabel

noncomputable def hubIndexNeighbor {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (u : ContactStarVertex X o) (i : DartAngleIndex u) : ActualShortNeighbor u :=
  (actualNeighborIndexEquiv hX u).symm i

theorem actual_triangular_sector_rim {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (u : ContactStarVertex X o) (i : DartAngleIndex u)
    (ht : ∃t : ActualShortTriangle X o,actualCyclicSectorRegion hX u i=actualShortTriangleFace hX t) :
    (contactShortGraph X o).Adj (hubIndexNeighbor hX u i).val
      (hubIndexNeighbor hX u (dartNextAngleIndex i)).val := by
  obtain ⟨t,hi⟩ := ht
  obtain ⟨t',ha,hlabel⟩ := actual_triangular_sector_rebase hX u i t hi
  subst u
  obtain h|h := actualShortTriangle_gap_endpoint_pair hX t' i hlabel
  · change (hubIndexNeighbor hX t'.a i).val=t'.b ∧
      (hubIndexNeighbor hX t'.a (dartNextAngleIndex i)).val=t'.c at h
    rw [h.1,h.2]
    exact t'.bc
  · change (hubIndexNeighbor hX t'.a i).val=t'.c ∧
      (hubIndexNeighbor hX t'.a (dartNextAngleIndex i)).val=t'.b at h
    rw [h.1,h.2]
    exact t'.bc.symm

#print axioms actual_cyclic_sector_vertex_mem_closure
#print axioms actual_triangular_sector_hub_is_corner
#print axioms actual_triangular_sector_acute
#print axioms actual_triangular_sector_rim
end
end Erdos1084.PaperBCompletion
