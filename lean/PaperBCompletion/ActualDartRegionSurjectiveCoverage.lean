import PaperBCompletion.ActualDartRegionSurjectiveGaps

/-! Actual off-trace chart points exhaust the proved cyclic sectors. -/
namespace Erdos1084.PaperBCompletion
open Set Erdos1084.Chain3D Erdos1084.Chain3D.PaperB
open scoped RealInnerProductSpace
noncomputable section

theorem rightSurjective_point_in_cyclicSector {X : Finset Pt} {o : Pt} (hX : UnitSeparated X)
    (u : ContactStarVertex X o) (v0 : ActualShortNeighbor u) (p : UnitDirections)
    (hp : p∈actualComplement X o) (hnear : (4/5:ℝ)<⟪contactStarRay u,(p:Pt)⟫) :
    ∃i : DartAngleIndex u,p∈(actualCyclicSectorRegion hX u i).val := by
  classical
  let q : RightWideTangentDisk (contactStarRay u) :=
    ⟨dartGnomonic (contactStarRay u) (p:Pt),rightSurjective_chart_bound _ (contactStarRay_norm u) p hnear⟩
  have hqp : rightWideGnomonicInverse (contactStarRay u) (contactStarRay_norm u) q=p :=
    rightSurjective_chart_inverse_point _ (contactStarRay_norm u) p hnear
  have hc : (q:Pt)≠0 ∧ ∀v : ContactStarVertex X o,(contactShortGraph X o).Adj u v→
      ∀k : ℝ,0≤k→(q:Pt)≠k • shortTangent (contactStarRay u) (contactStarRay v) := by
    apply (actualRightWide_gnomonic_complement_iff hX u q).mp
    rwa [hqp]
  have hn : 0<‖(q:Pt)‖ := norm_pos_iff.mpr hc.1
  let θ := Complex.arg (orientedTangentComplex (contactStarRay u) (rayPoint (q:Pt)))
  have hpolar : (q:Pt)=‖(q:Pt)‖ • dartAngularTangent (contactStarRay u) θ :=
    rightSurjective_tangent_polar _ _ (contactStarRay_norm u) q.property.1 hn
  have hθ : θ∈Ioc (-Real.pi) Real.pi := Complex.arg_mem_Ioc _
  have hne (i : DartAngleIndex u) : θ≠dartAngleIndexValue u i := by
    intro hei
    let z : ActualShortNeighbor u := (actualNeighborIndexEquiv hX u).symm i
    have hi : dartAngleIndexValue u i=orientedIncidentAngle u z := by
      have H := rightTransport_angle_index hX u z
      rwa [Equiv.apply_symm_apply] at H
    have heθ : θ=actualOrientedTangentAngle (contactStarRay u) (contactStarRay z.val) := hei.trans hi
    have h0 : (1/3:ℝ)≤⟪contactStarRay u,contactStarRay z.val⟫ := z.property.2.le
    have h1 := contactStarRay_inner_le_half hX u z.val z.property.1
    have ht := rightTransportTangent_polar _ _ (contactStarRay_norm u) (contactStarRay_norm z.val) h0 h1
    have htn : 0<‖shortTangent (contactStarRay u) (contactStarRay z.val)‖ := by
      have H := shortTangent_norm_lower _ _ (contactStarRay_norm u) (contactStarRay_norm z.val) h0 h1
      linarith
    let k := ‖(q:Pt)‖/‖shortTangent (contactStarRay u) (contactStarRay z.val)‖
    have hk : 0≤k := div_nonneg (norm_nonneg _) htn.le
    have H := congrArg (fun w:Pt=>k • w) ht
    rw [smul_smul] at H
    have hcancel : k*‖shortTangent (contactStarRay u) (contactStarRay z.val)‖=‖(q:Pt)‖ :=
      div_mul_cancel₀ _ htn.ne'
    rw [hcancel,←heθ] at H
    exact hc.2 z.val z.property k hk (hpolar.trans H.symm)
  have hN : 0<(orientedIncidentAngleSet u).card :=
    lt_of_le_of_lt (Nat.zero_le _) (actualNeighborIndexEquiv hX u v0).isLt
  obtain ⟨i,t,htgap,hteq⟩ := rightSurjective_cyclic_gap_exhaustive u hN θ hθ hne
  let s : RightWideCyclicSectorParameters u i := ⟨⟨‖(q:Pt)‖,hn,q.property.2⟩,⟨t,htgap⟩⟩
  have heT : dartAngularTangent (contactStarRay u) t=dartAngularTangent (contactStarRay u) θ := by
    rcases hteq with rfl|rfl
    · rfl
    · exact rightTransportAngular_add_two_pi _ _
  have hvec : (rightWideSectorTangent (contactStarRay u) (contactStarRay_norm u) _ _ s:Pt)=(q:Pt) := by
    change ‖(q:Pt)‖ • dartAngularTangent (contactStarRay u) t=(q:Pt)
    rw [heT]
    exact hpolar.symm
  have hpEq : rightWideSectorPoint (contactStarRay u) (contactStarRay_norm u) _ _ s=p := by
    apply Subtype.ext
    change rayPoint (contactStarRay u+(rightWideSectorTangent (contactStarRay u) (contactStarRay_norm u) _ _ s:Pt))=(p:Pt)
    rw [hvec]
    exact congrArg Subtype.val hqp
  refine ⟨i,?_⟩
  rw [←hpEq]
  exact actualRightWide_cyclic_sector_contains hX u i s

#print axioms rightSurjective_point_in_cyclicSector
end
end Erdos1084.PaperBCompletion
