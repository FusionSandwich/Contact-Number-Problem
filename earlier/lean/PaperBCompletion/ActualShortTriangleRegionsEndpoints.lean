import PaperBCompletion.ActualShortTriangleRegionsCyclic

/-! Closed endpoint limits of the actual triangular corner gap. The only
possible actual endpoint neighbours are the two ORIGINAL triangle sides. -/
namespace Erdos1084.PaperBCompletion
open Set Erdos1084.Chain3D Erdos1084.Chain3D.PaperB
open scoped RealInnerProductSpace BigOperators
noncomputable section

theorem shortTriangle_tangent_reconstruct {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (t : ActualShortTriangle X o) (q : Pt)
    (hq : ⟪contactStarRay t.a,q⟫=0) :
    q=shortTriangleCoord hX t q 1 • shortTangent (contactStarRay t.a) (contactStarRay t.b)+
      shortTriangleCoord hX t q 2 • shortTangent (contactStarRay t.a) (contactStarRay t.c) := by
  have haa : ⟪contactStarRay t.a,contactStarRay t.a⟫=1 := by
    rw [real_inner_self_eq_norm_sq,contactStarRay_norm];norm_num
  have H := congrArg (fun p : Pt=>⟪contactStarRay t.a,p⟫) (shortTriangleCoord_reconstruct_three hX t q)
  simp only [inner_add_right,real_inner_smul_right,haa,mul_one] at H
  rw [hq] at H
  have h0 : shortTriangleCoord hX t q 0=
      -shortTriangleCoord hX t q 1*⟪contactStarRay t.a,contactStarRay t.b⟫-
      shortTriangleCoord hX t q 2*⟪contactStarRay t.a,contactStarRay t.c⟫ := by linarith only [H]
  calc
    q=shortTriangleCoord hX t q 0 • contactStarRay t.a+
      shortTriangleCoord hX t q 1 • contactStarRay t.b+
      shortTriangleCoord hX t q 2 • contactStarRay t.c := shortTriangleCoord_reconstruct_three hX t q
    _=_ := by rw [h0];unfold shortTangent;module

theorem shortTriangle_closed_wedge_neighbor {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (t : ActualShortTriangle X o) (z : ContactStarVertex X o)
    (haz : (contactShortGraph X o).Adj t.a z)
    (hB : 0≤shortTriangleCoord hX t (shortTangent (contactStarRay t.a) (contactStarRay z)) 1)
    (hC : 0≤shortTriangleCoord hX t (shortTangent (contactStarRay t.a) (contactStarRay z)) 2) :
    z=t.b ∨ z=t.c := by
  let q := shortTangent (contactStarRay t.a) (contactStarRay z)
  have hn : 0<‖q‖ := by
    have H := shortTangent_norm_lower _ _ (contactStarRay_norm t.a) (contactStarRay_norm z)
      haz.2.le (contactStarRay_inner_le_half hX t.a z haz.1)
    linarith only [H]
  have horth : ⟪contactStarRay t.a,q⟫=0 := by
    have haa : ⟪contactStarRay t.a,contactStarRay t.a⟫=1 := by
      rw [real_inner_self_eq_norm_sq,contactStarRay_norm];norm_num
    change ⟪contactStarRay t.a,contactStarRay z-⟪contactStarRay t.a,contactStarRay z⟫ • contactStarRay t.a⟫=0
    rw [inner_sub_right,real_inner_smul_right,haa,mul_one,sub_self]
  have he := shortTriangle_tangent_reconstruct hX t q horth
  by_cases hB0 : shortTriangleCoord hX t q 1=0
  · have hCpos : 0<shortTriangleCoord hX t q 2 := by
      by_contra hh
      have hC0 : shortTriangleCoord hX t q 2=0 := le_antisymm (le_of_not_gt hh) hC
      have hq0 : q=0 := by simpa only [hB0,hC0,zero_smul,zero_add] using he
      rw [hq0,norm_zero] at hn
      exact lt_irrefl _ hn
    right
    by_contra hzc
    apply actual_incident_tangent_distinct hX t.a z t.c haz t.ac hzc
    change rayPoint q=rayPoint _
    rw [he,hB0,zero_smul,zero_add,rayPoint_pos_smul _ hCpos]
  · have hBpos : 0<shortTriangleCoord hX t q 1 := lt_of_le_of_ne hB (Ne.symm hB0)
    have hC0 : shortTriangleCoord hX t q 2=0 := by
      by_contra hh
      have hCpos : 0<shortTriangleCoord hX t q 2 := lt_of_le_of_ne hC (Ne.symm hh)
      exact shortTriangleCornerWedge_no_original_neighbor hX t z haz
        ((shortTriangleCornerWedge_coordinates hX t q).mpr ⟨horth,hBpos,hCpos⟩)
    left
    by_contra hzb
    apply actual_incident_tangent_distinct hX t.a z t.b haz t.ab hzb
    change rayPoint q=rayPoint _
    rw [he,hC0,zero_smul,add_zero,rayPoint_pos_smul _ hBpos]

theorem shortTriangle_gap_endpoint_coordinates {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (t : ActualShortTriangle X o) (i : DartAngleIndex t.a)
    (hi : actualCyclicSectorRegion hX t.a i=actualShortTriangleFace hX t) (j : Fin 3)
    (hj : j=1 ∨ j=2) :
    0≤shortTriangleCoord hX t (dartAngularTangent (contactStarRay t.a) (dartAngleIndexValue t.a i)) j ∧
    0≤shortTriangleCoord hX t (dartAngularTangent (contactStarRay t.a) (dartCyclicSectorEnd t.a i)) j := by
  let C : Set ℝ := {θ|0≤shortTriangleCoord hX t (dartAngularTangent (contactStarRay t.a) θ) j}
  have hc : IsClosed C := isClosed_le continuous_const ((continuous_apply j).comp
    ((shortTriangleCoord_continuous hX t).comp (dartAngularTangent_continuous _)))
  have hs : Ioo (dartAngleIndexValue t.a i) (dartCyclicSectorEnd t.a i)⊆C := by
    intro θ hθ
    have H := (shortTriangleCornerWedge_coordinates hX t _).mp
      (actualShortTriangle_cyclic_sector_tangent_wedge hX t i hi θ hθ)
    rcases hj with rfl|rfl
    · exact H.2.1.le
    · exact H.2.2.le
  have H := closure_minimal hs hc
  have hlt := dartCyclicSectorEnd_gt t.a i
  constructor
  · apply H
    rw [closure_Ioo hlt.ne]
    exact ⟨le_refl _,hlt.le⟩
  · apply H
    rw [closure_Ioo hlt.ne]
    exact ⟨hlt.le,le_refl _⟩

theorem shortTriangle_angular_add_pi (u : Pt) (θ : ℝ) :
    dartAngularTangent u (θ+Real.pi)=-dartAngularTangent u θ := by
  have H : quadCoord 0 (Real.cos (θ+Real.pi)) (Real.sin (θ+Real.pi))=
      -quadCoord 0 (Real.cos θ) (Real.sin θ) := by
    rw [Real.cos_add_pi,Real.sin_add_pi]
    ext i
    fin_cases i <;> simp [quadCoord,PiLp.single_apply]
  rw [dartAngularTangent,H,map_neg]
  rfl

theorem actualShortTriangle_cyclic_gap_le_pi {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (t : ActualShortTriangle X o) (i : DartAngleIndex t.a)
    (hi : actualCyclicSectorRegion hX t.a i=actualShortTriangleFace hX t) :
    dartCyclicSectorEnd t.a i-dartAngleIndexValue t.a i≤Real.pi := by
  by_contra hn
  have hθ : dartAngleIndexValue t.a i+Real.pi∈
      Ioo (dartAngleIndexValue t.a i) (dartCyclicSectorEnd t.a i) := by
    constructor <;> linarith [Real.pi_pos]
  have H := (shortTriangleCornerWedge_coordinates hX t _).mp
    (actualShortTriangle_cyclic_sector_tangent_wedge hX t i hi _ hθ)
  have he := (shortTriangle_gap_endpoint_coordinates hX t i hi 1 (Or.inl rfl)).1
  have hp := H.2.1
  rw [shortTriangle_angular_add_pi,map_neg] at hp
  change 0< -shortTriangleCoord hX t (dartAngularTangent (contactStarRay t.a) (dartAngleIndexValue t.a i)) 1 at hp
  linarith only [hp,he]

noncomputable def shortTriangleIndexNeighbor {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (t : ActualShortTriangle X o) (i : DartAngleIndex t.a) : ActualShortNeighbor t.a :=
  (actualNeighborIndexEquiv hX t.a).symm i

theorem shortTriangle_index_tangent_polar {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (t : ActualShortTriangle X o) (i : DartAngleIndex t.a) :
    shortTangent (contactStarRay t.a) (contactStarRay (shortTriangleIndexNeighbor hX t i).val)=
      ‖shortTangent (contactStarRay t.a) (contactStarRay (shortTriangleIndexNeighbor hX t i).val)‖ •
        dartAngularTangent (contactStarRay t.a) (dartAngleIndexValue t.a i) := by
  let z := shortTriangleIndexNeighbor hX t i
  have hi : dartAngleIndexValue t.a i=actualOrientedTangentAngle (contactStarRay t.a) (contactStarRay z.val) := by
    have H := rightTransport_angle_index hX t.a z
    change dartAngleIndexValue t.a (actualNeighborIndexEquiv hX t.a ((actualNeighborIndexEquiv hX t.a).symm i))=_ at H
    rwa [Equiv.apply_symm_apply] at H
  have H := rightTransportTangent_polar _ _ (contactStarRay_norm t.a) (contactStarRay_norm z.val)
    z.property.2.le (contactStarRay_inner_le_half hX t.a z.val z.property.1)
  rw [←hi] at H
  exact H

theorem shortTriangle_index_closed_neighbor {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (t : ActualShortTriangle X o) (i : DartAngleIndex t.a)
    (hB : 0≤shortTriangleCoord hX t (dartAngularTangent (contactStarRay t.a) (dartAngleIndexValue t.a i)) 1)
    (hC : 0≤shortTriangleCoord hX t (dartAngularTangent (contactStarRay t.a) (dartAngleIndexValue t.a i)) 2) :
    (shortTriangleIndexNeighbor hX t i).val=t.b ∨ (shortTriangleIndexNeighbor hX t i).val=t.c := by
  apply shortTriangle_closed_wedge_neighbor hX t _ (shortTriangleIndexNeighbor hX t i).property
  · rw [shortTriangle_index_tangent_polar,map_smul]
    exact mul_nonneg (norm_nonneg _) hB
  · rw [shortTriangle_index_tangent_polar,map_smul]
    exact mul_nonneg (norm_nonneg _) hC

theorem shortTriangle_cyclic_end_tangent {X : Finset Pt} {o : Pt}
    (t : ActualShortTriangle X o) (i : DartAngleIndex t.a) :
    dartAngularTangent (contactStarRay t.a) (dartCyclicSectorEnd t.a i)=
      dartAngularTangent (contactStarRay t.a) (dartAngleIndexValue t.a (dartNextAngleIndex i)) := by
  unfold dartCyclicSectorEnd
  split_ifs
  · rfl
  · exact rightTransportAngular_add_two_pi _ _

theorem actualShortTriangle_gap_endpoint_neighbors {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (t : ActualShortTriangle X o) (i : DartAngleIndex t.a)
    (hi : actualCyclicSectorRegion hX t.a i=actualShortTriangleFace hX t) :
    ((shortTriangleIndexNeighbor hX t i).val=t.b ∨ (shortTriangleIndexNeighbor hX t i).val=t.c) ∧
    ((shortTriangleIndexNeighbor hX t (dartNextAngleIndex i)).val=t.b ∨
      (shortTriangleIndexNeighbor hX t (dartNextAngleIndex i)).val=t.c) := by
  have H1 := shortTriangle_gap_endpoint_coordinates hX t i hi 1 (Or.inl rfl)
  have H2 := shortTriangle_gap_endpoint_coordinates hX t i hi 2 (Or.inr rfl)
  constructor
  · exact shortTriangle_index_closed_neighbor hX t i H1.1 H2.1
  · have h1 := H1.2
    have h2 := H2.2
    rw [shortTriangle_cyclic_end_tangent] at h1 h2
    exact shortTriangle_index_closed_neighbor hX t (dartNextAngleIndex i) h1 h2

theorem actualShortTriangle_corner_card_two_le {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (t : ActualShortTriangle X o) :
    2≤(orientedIncidentAngleSet t.a).card := by
  let i := actualNeighborIndexEquiv hX t.a ⟨t.b,t.ab⟩
  let j := actualNeighborIndexEquiv hX t.a ⟨t.c,t.ac⟩
  have hij : i≠j := by
    intro he
    have H := (actualNeighborIndexEquiv hX t.a).injective he
    exact t.bc.1 (congrArg Subtype.val H)
  have hilt := i.isLt
  have hjlt := j.isLt
  by_contra hn
  apply hij
  apply Fin.ext
  omega

theorem actualShortTriangle_next_ne {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (t : ActualShortTriangle X o) (i : DartAngleIndex t.a) :
    dartNextAngleIndex i≠i := by
  have hN := actualShortTriangle_corner_card_two_le hX t
  intro he
  have H := congrArg Fin.val he
  unfold dartNextAngleIndex at H
  split_ifs at H <;> simp only [Fin.val_mk] at H <;> have hi:=i.isLt <;> omega

theorem actualShortTriangle_gap_endpoint_pair {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (t : ActualShortTriangle X o) (i : DartAngleIndex t.a)
    (hi : actualCyclicSectorRegion hX t.a i=actualShortTriangleFace hX t) :
    ((shortTriangleIndexNeighbor hX t i).val=t.b ∧
      (shortTriangleIndexNeighbor hX t (dartNextAngleIndex i)).val=t.c) ∨
    ((shortTriangleIndexNeighbor hX t i).val=t.c ∧
      (shortTriangleIndexNeighbor hX t (dartNextAngleIndex i)).val=t.b) := by
  have hne : (shortTriangleIndexNeighbor hX t i).val≠
      (shortTriangleIndexNeighbor hX t (dartNextAngleIndex i)).val := by
    intro he
    have H : shortTriangleIndexNeighbor hX t i=shortTriangleIndexNeighbor hX t (dartNextAngleIndex i) := Subtype.ext he
    have HH := congrArg (actualNeighborIndexEquiv hX t.a) H
    change actualNeighborIndexEquiv hX t.a ((actualNeighborIndexEquiv hX t.a).symm i)=
      actualNeighborIndexEquiv hX t.a ((actualNeighborIndexEquiv hX t.a).symm (dartNextAngleIndex i)) at HH
    simp only [Equiv.apply_symm_apply] at HH
    exact actualShortTriangle_next_ne hX t i HH.symm
  obtain ⟨h0,h1⟩ := actualShortTriangle_gap_endpoint_neighbors hX t i hi
  rcases h0 with h0|h0 <;> rcases h1 with h1|h1
  · exact False.elim (hne (h0.trans h1.symm))
  · exact Or.inl ⟨h0,h1⟩
  · exact Or.inr ⟨h0,h1⟩
  · exact False.elim (hne (h0.trans h1.symm))

#print axioms shortTriangle_closed_wedge_neighbor
#print axioms shortTriangle_gap_endpoint_coordinates
#print axioms actualShortTriangle_cyclic_gap_le_pi
#print axioms actualShortTriangle_gap_endpoint_pair
end
end Erdos1084.PaperBCompletion
