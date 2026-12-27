import PaperBCompletion.ActualDartRightTransportWide

/-! Radius4/5 actual cyclic sectors belong to the SAME already constructed
half-radius complementary regions, using a common actual interior point. -/
namespace Erdos1084.PaperBCompletion
open Set Erdos1084.Chain3D Erdos1084.Chain3D.PaperB
open scoped RealInnerProductSpace
noncomputable section

abbrev RightWideSectorParameters (a b : ℝ) := Ioo (0:ℝ) (4/5) × Ioo a b

def rightWideSectorTangent (u : Pt) (hu : ‖u‖=1) (a b : ℝ) (s : RightWideSectorParameters a b) : RightWideTangentDisk u :=
  ⟨(s.1:ℝ) • dartAngularTangent u (s.2:ℝ),by
    constructor
    · rw [real_inner_smul_right,dartAngularTangent_orthogonal u hu,mul_zero]
    · rw [norm_smul,Real.norm_eq_abs,abs_of_pos s.1.2.1,dartAngularTangent_norm,mul_one]
      exact s.1.2.2⟩

def rightWideSectorPoint (u : Pt) (hu : ‖u‖=1) (a b : ℝ) (s : RightWideSectorParameters a b) : UnitDirections :=
  rightWideGnomonicInverse u hu (rightWideSectorTangent u hu a b s)

theorem rightWideSectorPoint_continuous (u : Pt) (hu : ‖u‖=1) (a b : ℝ) :
    Continuous (rightWideSectorPoint u hu a b) := by
  apply (rightWideGnomonicInverse_continuous u hu).comp
  apply Continuous.subtype_mk
  exact (continuous_subtype_val.comp continuous_fst).smul
    ((dartAngularTangent_continuous u).comp (continuous_subtype_val.comp continuous_snd))

theorem rightWideSectorPoint_range_isPreconnected (u : Pt) (hu : ‖u‖=1) (a b : ℝ) :
    IsPreconnected (Set.range (rightWideSectorPoint u hu a b)) := by
  letI : PreconnectedSpace (Ioo (0:ℝ) (4/5)) := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioo
  letI : PreconnectedSpace (Ioo a b) := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioo
  exact isPreconnected_range (rightWideSectorPoint_continuous u hu a b)

theorem rightWideSectorTangent_ne_zero (u : Pt) (hu : ‖u‖=1) (a b : ℝ) (s : RightWideSectorParameters a b) :
    (rightWideSectorTangent u hu a b s:Pt)≠0 := by
  intro he
  have H := congrArg norm he
  change ‖(s.1:ℝ) • dartAngularTangent u (s.2:ℝ)‖=‖(0:Pt)‖ at H
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos s.1.2.1,dartAngularTangent_norm,mul_one,norm_zero] at H
  exact s.1.2.1.ne' H

theorem actualRightWide_nonwrapping_sector_in_complement {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (u : ContactStarVertex X o) (i j : DartAngleIndex u)
    (hij : j.val=i.val+1)
    (s : RightWideSectorParameters (dartAngleIndexValue u i) (dartAngleIndexValue u j)) :
    rightWideSectorPoint (contactStarRay u) (contactStarRay_norm u) _ _ s∈actualComplement X o := by
  apply (actualRightWide_gnomonic_complement_iff hX u _).mpr
  refine ⟨rightWideSectorTangent_ne_zero _ _ _ _ s,?_⟩
  intro v huv k hk he
  have hθ : (s.2:ℝ)∈Ioc (-Real.pi) Real.pi :=
    ⟨lt_trans (dartAngleIndexValue_principal u i).1 s.2.2.1,
      le_trans s.2.2.2.le (dartAngleIndexValue_principal u j).2⟩
  have H := dartAngularTangent_ray_angle (contactStarRay u) (contactStarRay v) (s.2:ℝ) (s.1:ℝ)
    k hθ s.1.2.1 hk he
  change (s.2:ℝ)=orientedIncidentAngle u ⟨v,huv⟩ at H
  apply actualDart_nonwrapping_gap u i j hij ⟨v,huv⟩
  rw [←H]
  exact s.2.2

/-- Derived genuine region consistency across a complete local angular sector. -/
theorem actualRightWide_nonwrapping_sector_same_region {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (u : ContactStarVertex X o) (i j : DartAngleIndex u)
    (hij : j.val=i.val+1)
    (s t : RightWideSectorParameters (dartAngleIndexValue u i) (dartAngleIndexValue u j)) :
    rightWideSectorPoint (contactStarRay u) (contactStarRay_norm u) _ _ s∈actualComplementaryRegion X o
      (rightWideSectorPoint (contactStarRay u) (contactStarRay_norm u) _ _ t) := by
  have H := rightWideSectorPoint_range_isPreconnected (contactStarRay u) (contactStarRay_norm u)
    (dartAngleIndexValue u i) (dartAngleIndexValue u j)
  apply H.subset_connectedComponentIn (Set.mem_range_self t) ?_ (Set.mem_range_self s)
  rintro p ⟨r,rfl⟩
  exact actualRightWide_nonwrapping_sector_in_complement hX u i j hij r

theorem actualRightWide_wrapping_sector_in_complement {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (u : ContactStarVertex X o) (i j : DartAngleIndex u)
    (hi : i.val=0) (hj : j.val+1=(orientedIncidentAngleSet u).card)
    (s : RightWideSectorParameters (dartAngleIndexValue u j) (dartAngleIndexValue u i+2*Real.pi)) :
    rightWideSectorPoint (contactStarRay u) (contactStarRay_norm u) _ _ s∈actualComplement X o := by
  apply (actualRightWide_gnomonic_complement_iff hX u _).mpr
  refine ⟨rightWideSectorTangent_ne_zero _ _ _ _ s,?_⟩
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
theorem actualRightWide_wrapping_sector_same_region {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (u : ContactStarVertex X o) (i j : DartAngleIndex u)
    (hi : i.val=0) (hj : j.val+1=(orientedIncidentAngleSet u).card)
    (s t : RightWideSectorParameters (dartAngleIndexValue u j) (dartAngleIndexValue u i+2*Real.pi)) :
    rightWideSectorPoint (contactStarRay u) (contactStarRay_norm u) _ _ s∈actualComplementaryRegion X o
      (rightWideSectorPoint (contactStarRay u) (contactStarRay_norm u) _ _ t) := by
  have H := rightWideSectorPoint_range_isPreconnected (contactStarRay u) (contactStarRay_norm u)
    (dartAngleIndexValue u j) (dartAngleIndexValue u i+2*Real.pi)
  apply H.subset_connectedComponentIn (Set.mem_range_self t) ?_ (Set.mem_range_self s)
  rintro p ⟨r,rfl⟩
  exact actualRightWide_wrapping_sector_in_complement hX u i j hi hj r

abbrev RightWideCyclicSectorParameters {X : Finset Pt} {o : Pt} (u : ContactStarVertex X o)
    (i : DartAngleIndex u) := RightWideSectorParameters (dartAngleIndexValue u i) (dartCyclicSectorEnd u i)

theorem actualRightWide_cyclic_sector_in_complement {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (u : ContactStarVertex X o) (i : DartAngleIndex u)
    (s : RightWideCyclicSectorParameters u i) :
    rightWideSectorPoint (contactStarRay u) (contactStarRay_norm u) _ _ s∈actualComplement X o := by
  by_cases h : i.val+1<(orientedIncidentAngleSet u).card
  · have he : dartCyclicSectorEnd u i=dartAngleIndexValue u (dartNextAngleIndex i) := if_pos h
    have hs : (s.2:ℝ)∈Ioo (dartAngleIndexValue u i) (dartAngleIndexValue u (dartNextAngleIndex i)) :=
      he ▸ s.2.property
    let t : RightWideSectorParameters (dartAngleIndexValue u i) (dartAngleIndexValue u (dartNextAngleIndex i)) :=
      ⟨s.1,⟨(s.2:ℝ),hs⟩⟩
    have hij : (dartNextAngleIndex i).val=i.val+1 := by simp only [dartNextAngleIndex,dif_pos h]
    exact actualRightWide_nonwrapping_sector_in_complement hX u i (dartNextAngleIndex i) hij t
  · have he : dartCyclicSectorEnd u i=dartAngleIndexValue u (dartNextAngleIndex i)+2*Real.pi := if_neg h
    have hs : (s.2:ℝ)∈Ioo (dartAngleIndexValue u i) (dartAngleIndexValue u (dartNextAngleIndex i)+2*Real.pi) :=
      he ▸ s.2.property
    let t : RightWideSectorParameters (dartAngleIndexValue u i) (dartAngleIndexValue u (dartNextAngleIndex i)+2*Real.pi) :=
      ⟨s.1,⟨(s.2:ℝ),hs⟩⟩
    have hi : (dartNextAngleIndex i).val=0 := by simp only [dartNextAngleIndex,dif_neg h]
    have hj : i.val+1=(orientedIncidentAngleSet u).card :=
      le_antisymm (Nat.succ_le_of_lt i.isLt) (le_of_not_gt h)
    exact actualRightWide_wrapping_sector_in_complement hX u (dartNextAngleIndex i) i hi hj t

theorem actualRightWide_cyclic_sector_contains {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (u : ContactStarVertex X o) (i : DartAngleIndex u)
    (s : RightWideCyclicSectorParameters u i) :
    rightWideSectorPoint (contactStarRay u) (contactStarRay_norm u) _ _ s∈(actualCyclicSectorRegion hX u i).val := by
  let c : RightWideCyclicSectorParameters u i := ⟨⟨1/4,by norm_num⟩,(dartCyclicSectorCenter u i).2⟩
  have hc : rightWideSectorPoint (contactStarRay u) (contactStarRay_norm u) _ _ c=
      dartSectorPoint (contactStarRay u) (contactStarRay_norm u) _ _ (dartCyclicSectorCenter u i) := rfl
  change _∈actualComplementaryRegion X o _
  rw [←hc]
  have H := rightWideSectorPoint_range_isPreconnected (contactStarRay u) (contactStarRay_norm u)
    (dartAngleIndexValue u i) (dartCyclicSectorEnd u i)
  apply H.subset_connectedComponentIn (Set.mem_range_self c) ?_ (Set.mem_range_self s)
  rintro p ⟨r,rfl⟩
  exact actualRightWide_cyclic_sector_in_complement hX u i r

#print axioms actualRightWide_cyclic_sector_in_complement
#print axioms actualRightWide_cyclic_sector_contains
end
end Erdos1084.PaperBCompletion
