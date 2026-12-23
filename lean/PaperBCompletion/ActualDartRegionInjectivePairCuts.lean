import PaperBCompletion.ActualDartRegionInjectiveFaceSupport
import PaperBCompletion.ActualProperConeSplitSignedVertices

/-! A shared old edge has one shared new cut. Within either closed cutting
halfspace its allowed vertices belong to a genuinely independent family.
This is the one-dimensional boundary compatibility needed across parents. -/
namespace Erdos1084.PaperBCompletion
open Set Erdos1084.Chain3D Erdos1084.Chain3D.PaperB
noncomputable section
set_option maxHeartbeats 400000
set_option maxRecDepth 4096

theorem pairCut_allowed_exact (L : Pt →ₗ[ℝ] ℝ) (a b : Pt) :
    properConeAllowedSignedVertices L ({a,b}:Set Pt)=
      if L a*L b<0 then {a,b,planeEdgeCutPoint L a b} else {a,b} := by
  classical
  ext p
  constructor
  · rintro (hp | ⟨u,hu,v,hv,hop,rfl⟩)
    · rcases hp with rfl|rfl <;> split_ifs <;> simp
    · rcases hu with hu|hu <;> rcases hv with hv|hv <;> rw [hu,hv] at hop ⊢
      · have hnn : 0≤L a*L a := mul_self_nonneg _
        exact (not_lt_of_ge hnn hop).elim
      · rw [if_pos hop]
        simp
      · have hop' : L a*L b<0 := by simpa only [mul_comm] using hop
        rw [if_pos hop',planeEdgeCutPoint_symm L b a]
        simp
      · have hnn : 0≤L b*L b := mul_self_nonneg _
        exact (not_lt_of_ge hnn hop).elim
  · split_ifs with hop
    · rintro (rfl|rfl|rfl)
      · exact Or.inl (by simp)
      · exact Or.inl (by simp)
      · exact Or.inr ⟨a,by simp,b,by simp,hop,rfl⟩
    · intro hp
      exact Or.inl hp

theorem pairCut_left_independent (L : Pt →ₗ[ℝ] ℝ) (a b c : Pt)
    (h : LinearIndependent ℝ ![a,b,c]) (ha : 0<L a) (hb : L b<0) :
    LinearIndependent ℝ ![a,planeEdgeCutPoint L a b,c] := by
  have hraw := properSplit_li_abx a c b (properSplit_li_swap_last a b c h)
    (-L b) (L a) ha.ne'
  have hn := (properSplit_li_norm_pos a c (coneClipCrossing L a b) hraw).2.2
  have hnorm := properSplit_li_smul a c (coneClipCrossing L a b) hraw 1 1
    ‖coneClipCrossing L a b‖⁻¹ (by norm_num) (by norm_num) (inv_ne_zero hn.ne')
  simp only [one_smul] at hnorm
  change LinearIndependent ℝ ![a,c,rayPoint (coneClipCrossing L a b)] at hnorm
  rw [properSplit_crossing_rayPoint L a b ha hb] at hnorm
  exact properSplit_li_swap_last a c (planeEdgeCutPoint L a b) hnorm

theorem pairCut_positive_container (L : Pt →ₗ[ℝ] ℝ) (a b c : Pt)
    (h : LinearIndependent ℝ ![a,b,c]) :
    ∃ v : Fin 3→Pt, LinearIndependent ℝ v ∧
      ∀p∈properConeAllowedSignedVertices L ({a,b}:Set Pt),0≤L p → p∈Set.range v := by
  classical
  by_cases hop : L a*L b<0
  · by_cases ha : 0<L a
    · have hb : L b<0 := by
        by_contra hn
        exact (not_le_of_gt hop) (mul_nonneg ha.le (le_of_not_gt hn))
      refine ⟨![a,planeEdgeCutPoint L a b,c],pairCut_left_independent L a b c h ha hb,?_⟩
      intro p hp hLp
      rw [pairCut_allowed_exact L a b,if_pos hop] at hp
      rcases hp with rfl|rfl|rfl
      · exact ⟨0,rfl⟩
      · exact (not_le_of_gt hb hLp).elim
      · exact ⟨1,rfl⟩
    · have hne : L a≠0 := (mul_ne_zero_iff.mp hop.ne).1
      have ha' : L a<0 := lt_of_le_of_ne (le_of_not_gt ha) hne
      have hb : 0<L b := by
        by_contra hn
        exact (not_le_of_gt hop) (mul_nonneg_of_nonpos_of_nonpos ha'.le (le_of_not_gt hn))
      have hi := pairCut_left_independent L b a c (properSplit_li_swap_first a b c h) hb ha'
      rw [planeEdgeCutPoint_symm L b a] at hi
      refine ⟨![b,planeEdgeCutPoint L a b,c],hi,?_⟩
      intro p hp hLp
      rw [pairCut_allowed_exact L a b,if_pos hop] at hp
      rcases hp with rfl|rfl|rfl
      · exact (not_le_of_gt ha' hLp).elim
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
  · refine ⟨![a,b,c],h,?_⟩
    intro p hp hLp
    rw [pairCut_allowed_exact L a b,if_neg hop] at hp
    rcases hp with rfl|rfl
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩

theorem pairCut_negative_container (L : Pt →ₗ[ℝ] ℝ) (a b c : Pt)
    (h : LinearIndependent ℝ ![a,b,c]) :
    ∃ v : Fin 3→Pt, LinearIndependent ℝ v ∧
      ∀p∈properConeAllowedSignedVertices L ({a,b}:Set Pt),L p≤0 → p∈Set.range v := by
  obtain ⟨v,hv,hmem⟩ := pairCut_positive_container (-L) a b c h
  refine ⟨v,hv,?_⟩
  intro p hp hLp
  exact hmem p (by simpa only [properSplit_signed_allowed_neg] using hp)
    (by simpa using neg_nonneg.mpr hLp)

#print axioms pairCut_allowed_exact
#print axioms pairCut_positive_container
#print axioms pairCut_negative_container
end
end Erdos1084.PaperBCompletion
