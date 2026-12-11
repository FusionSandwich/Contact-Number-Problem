import PaperBCompletion.ActualLensRegionAssignmentCone
import PaperBCompletion.ActualDartRightTransportSuccessor

/-! Both strict halves of an ACTUAL short-edge lens avoid the COMPLETE
original spherical trace, including vertices and every incident arc. -/
namespace Erdos1084.PaperBCompletion
open Set MeasureTheory Erdos1084.Chain3D Erdos1084.Chain3D.PaperB
open scoped RealInnerProductSpace
noncomputable section

private theorem assignment_gamma_half : (1/2:ℝ)<Real.sqrt (2/3) := by
  have H := Real.sq_sqrt (by norm_num : (0:ℝ)≤2/3)
  have H0 := Real.sqrt_nonneg (2/3:ℝ)
  nlinarith

private theorem assignment_gamma_physical : (1:ℝ)<(158731/100000)*Real.sqrt (2/3) := by
  have H := Real.sq_sqrt (by norm_num : (0:ℝ)≤2/3)
  have H0 := Real.sqrt_nonneg (2/3:ℝ)
  nlinarith

theorem actual_lens_off_plane_subset_complement {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (d : ActualStarDart X o) (n : Pt)
    (hnu : ⟪n,contactStarRay d.fst⟫=0) (hnv : ⟪n,contactStarRay d.snd⟫=0) :
    {p : UnitDirections | p∈unitLens (contactStarRay d.fst) (contactStarRay d.snd)
      (Real.sqrt (2/3)) ∧ ⟪(p:Pt),n⟫≠0}⊆actualComplement X o := by
  intro p hp htrace
  rcases htrace with hv|he
  · obtain ⟨w,rfl⟩ := hv
    by_cases hw : w=d.fst
    · have H := hp.1.2
      change Real.sqrt (2/3)≤⟪contactStarRay w,contactStarRay d.snd⟫ at H
      rw [hw] at H
      exact not_le_of_gt ((contactStarRay_inner_le_half hX d.fst d.snd d.adj.1).trans_lt assignment_gamma_half) H
    · have H := hp.1.1
      change Real.sqrt (2/3)≤⟪contactStarRay w,contactStarRay d.fst⟫ at H
      exact not_le_of_gt ((contactStarRay_inner_le_half hX w d.fst hw).trans_lt assignment_gamma_half) H
  · obtain ⟨e,he⟩ := Set.mem_iUnion.mp he
    have clear (z : ContactStarVertex X o) (hz : z≠e.fst ∧ z≠e.snd)
        (hcap : Real.sqrt (2/3)≤⟪(p:Pt),contactStarRay z⟫) : False := by
      have H := actual_nonincident_physical_cap_clearance hX e.fst e.snd z e.adj
        hz.1 hz.2 (p:Pt) he
      rw [real_inner_comm (p:Pt) (contactStarRay z)] at H
      have HM := mul_le_mul_of_nonneg_left hcap (by norm_num : (0:ℝ)≤158731/100000)
      linarith only [H,HM,assignment_gamma_physical]
    by_cases hu : d.fst≠e.fst ∧ d.fst≠e.snd
    · exact clear d.fst hu hp.1.1
    by_cases hv : d.snd≠e.fst ∧ d.snd≠e.snd
    · exact clear d.snd hv hp.1.2
    push_neg at hu hv
    have hu' : d.fst=e.fst ∨ d.fst=e.snd := by
      by_cases h : d.fst=e.fst
      · exact Or.inl h
      · exact Or.inr (hu h)
    have hv' : d.snd=e.fst ∨ d.snd=e.snd := by
      by_cases h : d.snd=e.fst
      · exact Or.inl h
      · exact Or.inr (hv h)
    have hpair : (e.fst=d.fst ∧ e.snd=d.snd) ∨ (e.fst=d.snd ∧ e.snd=d.fst) := by
      rcases hu' with hu|hu <;> rcases hv' with hv|hv
      · exact False.elim (d.adj.1 (hu.trans hv.symm))
      · exact Or.inl ⟨hu.symm,hv.symm⟩
      · exact Or.inr ⟨hv.symm,hu.symm⟩
      · exact False.elim (d.adj.1 (hu.trans hv.symm))
    have hna : ⟪n,contactStarRay e.fst⟫=0 := by
      rcases hpair with h|h
      · rw [h.1];exact hnu
      · rw [h.1];exact hnv
    have hnb : ⟪n,contactStarRay e.snd⟫=0 := by
      rcases hpair with h|h
      · rw [h.2];exact hnv
      · rw [h.2];exact hnu
    obtain ⟨A,B,hA,hB,hs,hEq⟩ := he
    have hzero : ⟪(p:Pt),n⟫=0 := by
      rw [hEq,real_inner_comm n (rayPoint _),rayPoint_inner,inner_add_right,
        real_inner_smul_right,real_inner_smul_right,hna,hnb]
      simp only [mul_zero,zero_add,zero_div]
    exact hp.2 hzero

def actualDartLensNormal {X : Finset Pt} {o : Pt} (d : ActualStarDart X o) : Pt :=
  rightTransportCross (contactStarRay d.fst) (contactStarRay d.snd)

def actualDartLensStrictPos {X : Finset Pt} {o : Pt} (d : ActualStarDart X o) : Set UnitDirections :=
  actualRLensStrictPos (contactStarRay d.fst) (contactStarRay d.snd) (actualDartLensNormal d)

def actualDartLensStrictNeg {X : Finset Pt} {o : Pt} (d : ActualStarDart X o) : Set UnitDirections :=
  actualRLensStrictNeg (contactStarRay d.fst) (contactStarRay d.snd) (actualDartLensNormal d)

theorem actualDartLensNormal_ne_zero {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (d : ActualStarDart X o) : actualDartLensNormal d≠0 := by
  have H := rightTransportCross_norm_sq (contactStarRay d.fst) (contactStarRay d.snd)
  rw [contactStarRay_norm,contactStarRay_norm] at H
  have h0 := d.adj.2
  have h1 := contactStarRay_inner_le_half hX d.fst d.snd d.adj.1
  intro hz
  change rightTransportCross (contactStarRay d.fst) (contactStarRay d.snd)=0 at hz
  rw [hz,norm_zero] at H
  nlinarith only [H,h0,h1]

theorem actualDartLensStrictPos_subset_complement {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (d : ActualStarDart X o) :
    actualDartLensStrictPos d⊆actualComplement X o := by
  intro p hp
  apply actual_lens_off_plane_subset_complement hX d (actualDartLensNormal d)
    (by rw [real_inner_comm];exact rightTransportCross_orthogonal_left _ _)
    (by rw [real_inner_comm];exact rightTransportCross_orthogonal_right _ _)
  exact ⟨hp.1,ne_of_gt hp.2⟩

theorem actualDartLensStrictNeg_subset_complement {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (d : ActualStarDart X o) :
    actualDartLensStrictNeg d⊆actualComplement X o := by
  intro p hp
  apply actual_lens_off_plane_subset_complement hX d (actualDartLensNormal d)
    (by rw [real_inner_comm];exact rightTransportCross_orthogonal_left _ _)
    (by rw [real_inner_comm];exact rightTransportCross_orthogonal_right _ _)
  exact ⟨hp.1,ne_of_lt hp.2⟩

#print axioms actual_lens_off_plane_subset_complement
#print axioms actualDartLensNormal_ne_zero
#print axioms actualDartLensStrictPos_subset_complement
#print axioms actualDartLensStrictNeg_subset_complement
end
end Erdos1084.PaperBCompletion
