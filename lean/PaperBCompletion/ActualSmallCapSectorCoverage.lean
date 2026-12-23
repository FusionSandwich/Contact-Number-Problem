import PaperBCompletion.ActualSmallCapSectors

/-! Converse small-cap coverage by the ORIGINAL cyclic sectors, outside
one actual null meridian. A genuine neighbor excludes the isolated-vertex
counterexample to exact corner-bank coverage. -/
namespace Erdos1084.PaperBCompletion
open Erdos1084.Chain3D Erdos1084.Chain3D.PaperB Set Classical
open scoped RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 600000

theorem regionCyclicAzimuth_of_lift {X : Finset Pt} {o : Pt}
    (u : ContactStarVertex X o) (i : DartAngleIndex u) (phi : ℝ)
    (hphi : phi∈Ioo (-Real.pi) Real.pi) (t : ℝ)
    (ht : t∈Ioo (dartAngleIndexValue u i) (dartCyclicSectorEnd u i))
    (he : t=phi ∨ t=phi+2*Real.pi) : phi∈regionCyclicAzimuth u i := by
  unfold regionCyclicAzimuth
  by_cases h : i.val+1<(orientedIncidentAngleSet u).card
  · rw [if_pos h]
    rw [dartCyclicSectorEnd,if_pos h] at ht
    rcases he with rfl|rfl
    · exact ht
    · have H := (dartAngleIndexValue_principal u (dartNextAngleIndex i)).2
      have H0 := hphi.1
      exact False.elim (by linarith only [ht.2,H,H0])
  · rw [if_neg h]
    rw [dartCyclicSectorEnd,if_neg h] at ht
    rcases he with rfl|rfl
    · exact Or.inl ⟨ht.1,hphi.2⟩
    · exact Or.inr ⟨hphi.1,by linarith only [ht.2]⟩

theorem actualSmallCapSector_coverage {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (u : ContactStarVertex X o) (v0 : ActualShortNeighbor u)
    (c : ℝ) (hc : Real.sqrt (2/3)≤c) (p : UnitDirections)
    (hp : p∈actualComplement X o) (hcap : c≤⟪(p:Pt),contactStarRay u⟫)
    (hmer : ((orientedTangentFrame (contactStarRay u)).symm (p:Pt)) 2≠0) :
    ∃i : DartAngleIndex u,p∈actualSmallCapSector u c i := by
  classical
  have hγ : (4/5:ℝ)<Real.sqrt (2/3) := by
    have H := Real.sq_sqrt (by norm_num : (0:ℝ)≤2/3)
    have H0 := Real.sqrt_nonneg (2/3:ℝ)
    nlinarith only [H,H0]
  have hnear : (4/5:ℝ)<⟪contactStarRay u,(p:Pt)⟫ := by
    rw [real_inner_comm]
    exact hγ.trans_le (hc.trans hcap)
  have haxis : p∉regionCapAxis (contactStarRay u) := fun h=>hmer h.2
  have hpiece : p∈regionCapPiece (contactStarRay u) univ :=
    ⟨(regionCapFramed_mem_iff _ (contactStarRay_norm u) _ univ p).mpr ⟨hc.trans hcap,by trivial⟩,haxis⟩
  obtain ⟨hn,h4,hpolar⟩ := regionCapPiece_tangent_polar _ (contactStarRay_norm u) univ p hpiece
  let q : RightWideTangentDisk (contactStarRay u) :=
    ⟨dartGnomonic (contactStarRay u) (p:Pt),rightSurjective_chart_bound _ (contactStarRay_norm u) p hnear⟩
  have hqp : rightWideGnomonicInverse (contactStarRay u) (contactStarRay_norm u) q=p :=
    rightSurjective_chart_inverse_point _ (contactStarRay_norm u) p hnear
  have hcomp : (q:Pt)≠0 ∧ ∀v : ContactStarVertex X o,(contactShortGraph X o).Adj u v→
      ∀k : ℝ,0≤k→(q:Pt)≠k • shortTangent (contactStarRay u) (contactStarRay v) := by
    apply (actualRightWide_gnomonic_complement_iff hX u q).mp
    rwa [hqp]
  let phi := Complex.arg (orientedTangentComplex (contactStarRay u) (p:Pt))
  have hphi : phi∈Ioo (-Real.pi) Real.pi := by
    have H := Complex.arg_mem_Ioc (orientedTangentComplex (contactStarRay u) (p:Pt))
    refine ⟨H.1,lt_of_le_of_ne H.2 ?_⟩
    intro he
    have K := Complex.norm_mul_sin_arg (orientedTangentComplex (contactStarRay u) (p:Pt))
    change Complex.arg (orientedTangentComplex (contactStarRay u) (p:Pt))=Real.pi at he
    rw [he,Real.sin_pi,mul_zero] at K
    exact hmer K.symm
  have hne (i : DartAngleIndex u) : phi≠dartAngleIndexValue u i := by
    intro hei
    let z : ActualShortNeighbor u := (actualNeighborIndexEquiv hX u).symm i
    have hi : dartAngleIndexValue u i=orientedIncidentAngle u z := by
      have H := rightTransport_angle_index hX u z
      rwa [Equiv.apply_symm_apply] at H
    have hephi : phi=actualOrientedTangentAngle (contactStarRay u) (contactStarRay z.val) := hei.trans hi
    have h0 : (1/3:ℝ)≤⟪contactStarRay u,contactStarRay z.val⟫ := z.property.2.le
    have h1 := contactStarRay_inner_le_half hX u z.val z.property.1
    have ht := rightTransportTangent_polar _ _ (contactStarRay_norm u) (contactStarRay_norm z.val) h0 h1
    have htn : 0<‖shortTangent (contactStarRay u) (contactStarRay z.val)‖ := by
      have H := shortTangent_norm_lower _ _ (contactStarRay_norm u) (contactStarRay_norm z.val) h0 h1
      linarith
    let k := ‖(q:Pt)‖/‖shortTangent (contactStarRay u) (contactStarRay z.val)‖
    have hk : 0≤k := div_nonneg (norm_nonneg _) htn.le
    have H := congrArg (fun w:Pt=>k • w) ht
    rw [smul_smul,show k*‖shortTangent (contactStarRay u) (contactStarRay z.val)‖=‖(q:Pt)‖ from
      div_mul_cancel₀ _ htn.ne',←hephi] at H
    exact hcomp.2 z.val z.property k hk (hpolar.trans H.symm)
  have hN : 0<(orientedIncidentAngleSet u).card :=
    lt_of_le_of_lt (Nat.zero_le _) (actualNeighborIndexEquiv hX u v0).isLt
  obtain ⟨i,t,ht,he⟩ := rightSurjective_cyclic_gap_exhaustive u hN phi ⟨hphi.1,hphi.2.le⟩ hne
  refine ⟨i,?_,haxis⟩
  exact (regionCapFramed_mem_iff _ (contactStarRay_norm u) c _ p).mpr
    ⟨hcap,regionCyclicAzimuth_of_lift u i phi hphi t ht he⟩

#print axioms regionCyclicAzimuth_of_lift
#print axioms actualSmallCapSector_coverage
end
end Erdos1084.PaperBCompletion
