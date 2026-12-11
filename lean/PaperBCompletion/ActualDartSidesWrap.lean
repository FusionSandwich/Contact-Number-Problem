import PaperBCompletion.ActualDartSidesSectors

/-! Actual cyclic wrapping sectors, including the one-ray slit sector. -/
namespace Erdos1084.PaperBCompletion
open Set Erdos1084.Chain3D Erdos1084.Chain3D.PaperB
open scoped RealInnerProductSpace
noncomputable section

theorem dartAngularTangent_sub_two_pi (u : Pt) (θ : ℝ) :
    dartAngularTangent u (θ-2*Real.pi)=dartAngularTangent u θ := by
  simp only [dartAngularTangent,Real.cos_sub_two_pi,Real.sin_sub_two_pi]

theorem actualDart_wrapping_sector_in_complement {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (u : ContactStarVertex X o) (i j : DartAngleIndex u)
    (hi : i.val=0) (hj : j.val+1=(orientedIncidentAngleSet u).card)
    (s : DartSectorParameters (dartAngleIndexValue u j) (dartAngleIndexValue u i+2*Real.pi)) :
    dartSectorPoint (contactStarRay u) (contactStarRay_norm u) _ _ s∈actualComplement X o := by
  apply (actualDart_gnomonic_complement_iff hX u _).mpr
  refine ⟨dartSectorTangent_ne_zero _ _ _ _ s,?_⟩
  intro v huv k hk he
  have hb := actualDart_extreme_angle_bounds u i j hi hj ⟨v,huv⟩
  by_cases hcut : (s.2:ℝ)≤Real.pi
  · have hθ : (s.2:ℝ)∈Ioc (-Real.pi) Real.pi :=
      ⟨lt_trans (dartAngleIndexValue_principal u j).1 s.2.2.1,hcut⟩
    have H := dartAngularTangent_ray_angle (contactStarRay u) (contactStarRay v) (s.2:ℝ) (s.1:ℝ)
      k hθ s.1.2.1 hk he
    change (s.2:ℝ)=orientedIncidentAngle u ⟨v,huv⟩ at H
    have hs := s.2.2.1
    linarith [hb.2]
  · have hθ : (s.2:ℝ)-2*Real.pi∈Ioc (-Real.pi) Real.pi := by
      have hs := s.2.2.2
      have hpi := (dartAngleIndexValue_principal u i).2
      constructor <;> linarith
    have he' : (s.1:ℝ) • dartAngularTangent (contactStarRay u) ((s.2:ℝ)-2*Real.pi)=
        k • shortTangent (contactStarRay u) (contactStarRay v) := by
      rw [dartAngularTangent_sub_two_pi]
      exact he
    have H := dartAngularTangent_ray_angle (contactStarRay u) (contactStarRay v)
      ((s.2:ℝ)-2*Real.pi) (s.1:ℝ) k hθ s.1.2.1 hk he'
    change (s.2:ℝ)-2*Real.pi=orientedIncidentAngle u ⟨v,huv⟩ at H
    have hs := s.2.2.2
    linarith [hb.1]

/-- Wrapping is a single genuine connected local region, even for degree one. -/
theorem actualDart_wrapping_sector_same_region {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (u : ContactStarVertex X o) (i j : DartAngleIndex u)
    (hi : i.val=0) (hj : j.val+1=(orientedIncidentAngleSet u).card)
    (s t : DartSectorParameters (dartAngleIndexValue u j) (dartAngleIndexValue u i+2*Real.pi)) :
    dartSectorPoint (contactStarRay u) (contactStarRay_norm u) _ _ s∈actualComplementaryRegion X o
      (dartSectorPoint (contactStarRay u) (contactStarRay_norm u) _ _ t) := by
  have H := dartSectorPoint_range_isPreconnected (contactStarRay u) (contactStarRay_norm u)
    (dartAngleIndexValue u j) (dartAngleIndexValue u i+2*Real.pi)
  apply H.subset_connectedComponentIn (Set.mem_range_self t) ?_ (Set.mem_range_self s)
  rintro p ⟨r,rfl⟩
  exact actualDart_wrapping_sector_in_complement hX u i j hi hj r

#print axioms actualDart_wrapping_sector_in_complement
#print axioms actualDart_wrapping_sector_same_region
end
end Erdos1084.PaperBCompletion
