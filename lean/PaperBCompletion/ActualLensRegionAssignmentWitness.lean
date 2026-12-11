import PaperBCompletion.ActualLensRegionAssignmentMidpoint

/-! A witness in the SAME literal midpoint family of frozen actual right
transport. Both terminal-sector placement and strict lens membership derive. -/
namespace Erdos1084.PaperBCompletion
open Set Erdos1084.Chain3D Erdos1084.Chain3D.PaperB
open scoped RealInnerProductSpace
noncomputable section

private theorem assignment_polar_point (u w : Pt) (hu : ‖u‖=1) (hd : 0<⟪u,w⟫)
    (a b : ℝ) (s : RightWideSectorParameters a b)
    (hq : (rightWideSectorTangent u hu a b s:Pt)=dartGnomonic u w) :
    (rightWideSectorPoint u hu a b s:Pt)=rayPoint w := by
  change rayPoint (u+(rightWideSectorTangent u hu a b s:Pt))=rayPoint w
  rw [hq]
  have he : u+dartGnomonic u w=⟪u,w⟫⁻¹ • w := by unfold dartGnomonic;abel
  rw [he]
  exact rayPoint_pos_smul _ (inv_pos.mpr hd) _

theorem assignment_terminal_midpoint_witness {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (d : ActualStarDart X o) (eps : ℝ)
    (he0 : 0<Real.arctan eps) (he4 : |eps|≤1/4)
    (hgap : Real.arctan eps<
      dartCyclicSectorEnd d.snd (actualNeighborIndexEquiv hX d.snd
        ⟨d.fst,(contactShortGraph X o).adj_symm d.adj⟩)-
      dartAngleIndexValue d.snd (actualNeighborIndexEquiv hX d.snd
        ⟨d.fst,(contactShortGraph X o).adj_symm d.adj⟩)) :
    ∃p : UnitDirections,
      (p:Pt)=rayPoint (rightTransportMidpointVector (contactStarRay d.fst) (contactStarRay d.snd) eps) ∧
      p∈(actualDartRightRegion hX d).val := by
  let u := d.fst
  let v := d.snd
  let vu : ActualShortNeighbor v := ⟨u,(contactShortGraph X o).adj_symm d.adj⟩
  let j := actualNeighborIndexEquiv hX v vu
  have h0 : (1/3:ℝ)≤⟪contactStarRay u,contactStarRay v⟫ := d.adj.2.le
  have h1 := contactStarRay_inner_le_half hX u v d.adj.1
  have hs0 : (1/3:ℝ)≤⟪contactStarRay v,contactStarRay u⟫ := by rw [real_inner_comm];exact h0
  have hs1 : ⟪contactStarRay v,contactStarRay u⟫≤(1/2:ℝ) := by rw [real_inner_comm];exact h1
  let r := rightTransportPhaseRadius (contactStarRay v) (contactStarRay u) eps
  have hr : 0<r := rightTransportPhaseRadius_pos _ _ (contactStarRay_norm v) (contactStarRay_norm u) hs0 hs1 eps
  have hr4 : r<(4/5:ℝ) := rightTransport_phase_radius_right_lt _ _
    (contactStarRay_norm u) (contactStarRay_norm v) h0 h1 eps he4
  let s : RightWideCyclicSectorParameters v j :=
    ⟨⟨r,hr,hr4⟩,⟨dartAngleIndexValue v j+Real.arctan eps,by
      change Real.arctan eps<dartCyclicSectorEnd v j-dartAngleIndexValue v j at hgap
      constructor <;> linarith⟩⟩
  let W := rightTransportMidpointVector (contactStarRay u) (contactStarRay v) eps
  have hd : 0<⟪contactStarRay v,W⟫ := by
    rw [rightTransportMidpoint_inner_right _ _ (contactStarRay_norm v)]
    linarith only [h0]
  have hq : (rightWideSectorTangent (contactStarRay v) (contactStarRay_norm v) _ _ s:Pt)=
      dartGnomonic (contactStarRay v) W := by
    change r • dartAngularTangent (contactStarRay v) (dartAngleIndexValue v j+Real.arctan eps)=_
    rw [rightTransport_angle_index hX v vu]
    exact (rightTransport_midpoint_phase_right _ _ (contactStarRay_norm u) (contactStarRay_norm v) h0 h1 eps).symm
  refine ⟨rightWideSectorPoint (contactStarRay v) (contactStarRay_norm v) _ _ s,
    assignment_polar_point _ _ (contactStarRay_norm v) hd _ _ s hq,?_⟩
  exact actualRightWide_cyclic_sector_contains hX v j s

/-- The actual right region and the actual strict negative lens share a
constructed point. Epsilon is chosen from the real gap and lens margin. -/
theorem assignment_negative_lens_region_witness {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (d : ActualStarDart X o) :
    (actualDartLensStrictNeg d ∩ (actualDartRightRegion hX d).val).Nonempty := by
  let j := actualNeighborIndexEquiv hX d.snd ⟨d.fst,(contactShortGraph X o).adj_symm d.adj⟩
  let B := dartCyclicSectorEnd d.snd j-dartAngleIndexValue d.snd j
  let delta := (3*⟪contactStarRay d.fst,contactStarRay d.snd⟫-1)/4
  have hB : 0<B := sub_pos.mpr (dartCyclicSectorEnd_gt d.snd j)
  have hdelta : 0<delta := by dsimp only [delta];linarith only [d.adj.2]
  have hatan : 0<Real.arctan delta := by
    simpa only [Real.arctan_zero] using Real.arctan_strictMono hdelta
  obtain ⟨eps,he0,he4,hphi0,hphiA,hphi1⟩ := rightPhase_exists_small (min B (Real.arctan delta)) 1
    (lt_min hB hatan) (by norm_num)
  have hedelta : eps≤delta := by
    have H : Real.arctan eps<Real.arctan delta := hphiA.trans_le (min_le_right _ _)
    exact ((Real.arctan_strictMono.lt_iff_lt).mp H).le
  have hphiB : Real.arctan eps<B := hphiA.trans_le (min_le_left _ _)
  obtain ⟨p,hp,hpR⟩ := assignment_terminal_midpoint_witness hX d eps hphi0
    (by rw [abs_of_pos he0];exact he4) hphiB
  have H := assignment_midpoint_strict_caps (contactStarRay d.fst) (contactStarRay d.snd)
    (contactStarRay_norm d.fst) (contactStarRay_norm d.snd) d.adj.2
    (contactStarRay_inner_le_half hX d.fst d.snd d.adj.1) eps he0 he4 hedelta
  refine ⟨p,?_,hpR⟩
  change (Real.sqrt (2/3)≤⟪(p:Pt),contactStarRay d.fst⟫ ∧
    Real.sqrt (2/3)≤⟪(p:Pt),contactStarRay d.snd⟫) ∧
      ⟪(p:Pt),rightTransportCross (contactStarRay d.fst) (contactStarRay d.snd)⟫<0
  rw [hp]
  exact ⟨⟨H.2.1.le,H.2.2.1.le⟩,H.2.2.2⟩

#print axioms assignment_terminal_midpoint_witness
#print axioms assignment_negative_lens_region_witness
end
end Erdos1084.PaperBCompletion
