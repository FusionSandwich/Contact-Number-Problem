import PaperBCompletion.ActualDartRightTransportIndices

/-! The same constructed signed midpoint lies in both genuine endpoint right
sectors. Actual placement is derived from exact phase and original gap widths. -/
namespace Erdos1084.PaperBCompletion
open Set Erdos1084.Chain3D Erdos1084.Chain3D.PaperB
open scoped RealInnerProductSpace
noncomputable section

theorem rightTransport_phase_radius_left_lt (u v : Pt) (hu : ‖u‖=1) (hv : ‖v‖=1)
    (h0 : (1/3:ℝ)≤⟪u,v⟫) (h1 : ⟪u,v⟫≤(1/2:ℝ)) (ε : ℝ) (hε : |ε|≤(1/4:ℝ)) :
    rightTransportPhaseRadius u v ε<(4/5:ℝ) := by
  have H := (rightTransportMidpoint_wide_at_left u v hu hv h0 h1 ε hε).2
  rw [rightTransport_midpoint_phase_left u v hu hv h0 h1,norm_smul,Real.norm_eq_abs,
    abs_of_pos (rightTransportPhaseRadius_pos u v hu hv h0 h1 ε),dartAngularTangent_norm,mul_one] at H
  exact H

theorem rightTransport_phase_radius_right_lt (u v : Pt) (hu : ‖u‖=1) (hv : ‖v‖=1)
    (h0 : (1/3:ℝ)≤⟪u,v⟫) (h1 : ⟪u,v⟫≤(1/2:ℝ)) (ε : ℝ) (hε : |ε|≤(1/4:ℝ)) :
    rightTransportPhaseRadius v u ε<(4/5:ℝ) := by
  have hs0 : (1/3:ℝ)≤⟪v,u⟫ := by rw [real_inner_comm u v];exact h0
  have hs1 : ⟪v,u⟫≤(1/2:ℝ) := by rw [real_inner_comm u v];exact h1
  have H := (rightTransportMidpoint_wide_at_right u v hu hv h0 h1 ε hε).2
  rw [rightTransport_midpoint_phase_right u v hu hv h0 h1,norm_smul,Real.norm_eq_abs,
    abs_of_pos (rightTransportPhaseRadius_pos v u hv hu hs0 hs1 ε),dartAngularTangent_norm,mul_one] at H
  exact H

private theorem rightTransport_polar_point (u w : Pt) (hu : ‖u‖=1) (hd : 0<⟪u,w⟫)
    (a b : ℝ) (s : RightWideSectorParameters a b)
    (hq : (rightWideSectorTangent u hu a b s:Pt)=dartGnomonic u w) :
    (rightWideSectorPoint u hu a b s:Pt)=rayPoint w := by
  change rayPoint (u+(rightWideSectorTangent u hu a b s:Pt))=rayPoint w
  rw [hq]
  have he : u+dartGnomonic u w=⟪u,w⟫⁻¹ • w := by unfold dartGnomonic;abel
  rw [he]
  exact rayPoint_pos_smul _ (inv_pos.mpr hd) _

/-- Actual side transport: one original sphere point identifies the two
endpoint right sectors. No sector placement or region equality is assumed. -/
theorem rightTransport_endpoint_sector_eq {X : Finset Pt} {o : Pt} (hX : UnitSeparated X)
    (d : ActualStarDart X o) :
    actualCyclicSectorRegion hX d.fst
      (rightTransportPredIndex (actualNeighborIndexEquiv hX d.fst ⟨d.snd,d.adj⟩))=
      actualDartTerminalRightSectorRegion hX d := by
  let u := d.fst
  let v := d.snd
  let uv : ActualShortNeighbor u := ⟨v,d.adj⟩
  let vu : ActualShortNeighbor v := ⟨u,(contactShortGraph X o).adj_symm d.adj⟩
  let i := rightTransportPredIndex (actualNeighborIndexEquiv hX u uv)
  let j := actualNeighborIndexEquiv hX v vu
  let A := dartCyclicSectorEnd u i-dartAngleIndexValue u i
  let B := dartCyclicSectorEnd v j-dartAngleIndexValue v j
  have hA : 0<A := sub_pos.mpr (dartCyclicSectorEnd_gt u i)
  have hB : 0<B := sub_pos.mpr (dartCyclicSectorEnd_gt v j)
  obtain ⟨ε,hε0,hε4,hφ0,hφA,hφB⟩ := rightPhase_exists_small A B hA hB
  have hε : |ε|≤(1/4:ℝ) := by rw [abs_of_pos hε0];exact hε4
  have h0 : (1/3:ℝ)≤⟪contactStarRay u,contactStarRay v⟫ := d.adj.2.le
  have h1 := contactStarRay_inner_le_half hX u v d.adj.1
  have hs0 : (1/3:ℝ)≤⟪contactStarRay v,contactStarRay u⟫ := by rw [real_inner_comm (contactStarRay u) (contactStarRay v)];exact h0
  have hs1 : ⟪contactStarRay v,contactStarRay u⟫≤(1/2:ℝ) := by rw [real_inner_comm (contactStarRay u) (contactStarRay v)];exact h1
  let r := rightTransportPhaseRadius (contactStarRay u) (contactStarRay v) ε
  let t := rightTransportPhaseRadius (contactStarRay v) (contactStarRay u) ε
  have hr : 0<r := rightTransportPhaseRadius_pos _ _ (contactStarRay_norm u) (contactStarRay_norm v) h0 h1 ε
  have ht : 0<t := rightTransportPhaseRadius_pos _ _ (contactStarRay_norm v) (contactStarRay_norm u) hs0 hs1 ε
  have hr4 : r<(4/5:ℝ) := rightTransport_phase_radius_left_lt _ _ (contactStarRay_norm u) (contactStarRay_norm v) h0 h1 ε hε
  have ht4 : t<(4/5:ℝ) := rightTransport_phase_radius_right_lt _ _ (contactStarRay_norm u) (contactStarRay_norm v) h0 h1 ε hε
  let s : RightWideCyclicSectorParameters u i :=
    ⟨⟨r,hr,hr4⟩,⟨dartCyclicSectorEnd u i-Real.arctan ε,by
      dsimp only [A] at hφA
      constructor <;> linarith⟩⟩
  let z : RightWideCyclicSectorParameters v j :=
    ⟨⟨t,ht,ht4⟩,⟨dartAngleIndexValue v j+Real.arctan ε,by
      dsimp only [B] at hφB
      constructor <;> linarith⟩⟩
  let w := rightTransportMidpointVector (contactStarRay u) (contactStarRay v) ε
  have hdu : 0<⟪contactStarRay u,w⟫ := by rw [rightTransportMidpoint_inner_left _ _ (contactStarRay_norm u)];linarith
  have hdv : 0<⟪contactStarRay v,w⟫ := by rw [rightTransportMidpoint_inner_right _ _ (contactStarRay_norm v)];linarith
  have hqu : (rightWideSectorTangent (contactStarRay u) (contactStarRay_norm u) _ _ s:Pt)=dartGnomonic (contactStarRay u) w := by
    change r • dartAngularTangent (contactStarRay u) (dartCyclicSectorEnd u i-Real.arctan ε)=_
    rw [rightTransport_pred_end_angular hX u uv]
    exact (rightTransport_midpoint_phase_left _ _ (contactStarRay_norm u) (contactStarRay_norm v) h0 h1 ε).symm
  have hqv : (rightWideSectorTangent (contactStarRay v) (contactStarRay_norm v) _ _ z:Pt)=dartGnomonic (contactStarRay v) w := by
    change t • dartAngularTangent (contactStarRay v) (dartAngleIndexValue v j+Real.arctan ε)=_
    rw [rightTransport_angle_index hX v vu]
    exact (rightTransport_midpoint_phase_right _ _ (contactStarRay_norm u) (contactStarRay_norm v) h0 h1 ε).symm
  have hpu := rightTransport_polar_point _ _ (contactStarRay_norm u) hdu _ _ s hqu
  have hpv := rightTransport_polar_point _ _ (contactStarRay_norm v) hdv _ _ z hqv
  have he : rightWideSectorPoint (contactStarRay u) (contactStarRay_norm u) _ _ s=
      rightWideSectorPoint (contactStarRay v) (contactStarRay_norm v) _ _ z := Subtype.ext (hpu.trans hpv.symm)
  have huF := actualRightWide_cyclic_sector_contains hX u i s
  have hvF := actualRightWide_cyclic_sector_contains hX v j z
  change actualCyclicSectorRegion hX u i=actualCyclicSectorRegion hX v j
  by_contra hne
  exact Set.disjoint_left.mp (actualComplementaryFace_pairwiseDisjoint X o hne) huF (he.symm ▸ hvF)

#print axioms rightTransport_endpoint_sector_eq
end
end Erdos1084.PaperBCompletion
