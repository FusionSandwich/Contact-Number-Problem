import PaperBCompletion.ActualDartSidesGnomonic

/-! Exact actual local trace = radial slits in a constructed gnomonic disk. -/
namespace Erdos1084.PaperBCompletion
open Set Erdos1084.Chain3D Erdos1084.Chain3D.PaperB
open scoped RealInnerProductSpace
noncomputable section

theorem actualDart_gnomonic_trace_iff {X : Finset Pt} {o : Pt} (hX : UnitSeparated X)
    (u : ContactStarVertex X o) (q : DartTangentDisk (contactStarRay u)) :
    dartGnomonicInverse (contactStarRay u) (contactStarRay_norm u) q∈actualSphericalTrace X o ↔
      (q:Pt)=0 ∨ ∃v : ContactStarVertex X o,(contactShortGraph X o).Adj u v ∧
        ∃k : ℝ,0≤k ∧ (q:Pt)=k • shortTangent (contactStarRay u) (contactStarRay v) := by
  rw [actualDart_local_trace_iff hX u _
    (dartGnomonicInverse_near (contactStarRay u) (contactStarRay_norm u) q)]
  have hchart := dartGnomonic_inverse (contactStarRay u) (contactStarRay_norm u) q
  have hu : dartGnomonic (contactStarRay u) (contactStarRay u)=0 := by
    simp only [dartGnomonic,real_inner_self_eq_norm_sq,contactStarRay_norm,one_pow,inv_one,one_smul,sub_self]
  constructor
  · rintro (hp|⟨v,huv,hp⟩)
    · left
      rw [hp,hu] at hchart
      exact hchart.symm
    · right
      obtain ⟨k,hk,he⟩ := dartGnomonic_minorArc _ _ _ (contactStarRay_norm u)
        (contactStarRay_norm v) huv.2.le hp
      exact ⟨v,huv,k,hk,hchart.symm.trans he⟩
  · rintro (hq|⟨v,huv,k,hk,hq⟩)
    · left
      change rayPoint (contactStarRay u+(q:Pt))=contactStarRay u
      simp only [hq,add_zero,rayPoint,contactStarRay_norm,inv_one,one_smul]
    · exact Or.inr ⟨v,huv,dartGnomonicInverse_on_minorArc _ _
        (contactStarRay_norm u) (contactStarRay_norm v) huv.2.le
        (contactStarRay_inner_le_half hX _ _ huv.1) q k hk hq⟩

theorem actualDart_gnomonic_complement_iff {X : Finset Pt} {o : Pt} (hX : UnitSeparated X)
    (u : ContactStarVertex X o) (q : DartTangentDisk (contactStarRay u)) :
    dartGnomonicInverse (contactStarRay u) (contactStarRay_norm u) q∈actualComplement X o ↔
      (q:Pt)≠0 ∧ ∀v : ContactStarVertex X o,(contactShortGraph X o).Adj u v→
        ∀k : ℝ,0≤k→(q:Pt)≠k • shortTangent (contactStarRay u) (contactStarRay v) := by
  change ¬(_∈actualSphericalTrace X o)↔_
  rw [actualDart_gnomonic_trace_iff hX u q]
  push_neg
  rfl

#print axioms actualDart_gnomonic_trace_iff
#print axioms actualDart_gnomonic_complement_iff
end
end Erdos1084.PaperBCompletion
