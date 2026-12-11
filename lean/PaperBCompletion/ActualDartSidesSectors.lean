import PaperBCompletion.ActualDartSidesGaps

/-! Connected actual gnomonic sectors between consecutive original ray angles.
This file handles nonwrapping sectors; no global dart-side assignment is supplied. -/
namespace Erdos1084.PaperBCompletion
open Set Erdos1084.Chain3D Erdos1084.Chain3D.PaperB
open scoped RealInnerProductSpace
noncomputable section

abbrev DartSectorParameters (a b : ℝ) := Ioo (0:ℝ) (1/2) × Ioo a b

def dartSectorTangent (u : Pt) (hu : ‖u‖=1) (a b : ℝ) (s : DartSectorParameters a b) : DartTangentDisk u :=
  ⟨(s.1:ℝ) • dartAngularTangent u (s.2:ℝ),by
    constructor
    · rw [real_inner_smul_right,dartAngularTangent_orthogonal u hu,mul_zero]
    · rw [norm_smul,Real.norm_eq_abs,abs_of_pos s.1.2.1,dartAngularTangent_norm,mul_one]
      exact s.1.2.2⟩

def dartSectorPoint (u : Pt) (hu : ‖u‖=1) (a b : ℝ) (s : DartSectorParameters a b) : UnitDirections :=
  dartGnomonicInverse u hu (dartSectorTangent u hu a b s)

theorem dartSectorPoint_continuous (u : Pt) (hu : ‖u‖=1) (a b : ℝ) :
    Continuous (dartSectorPoint u hu a b) := by
  apply (dartGnomonicInverse_continuous u hu).comp
  apply Continuous.subtype_mk
  exact (continuous_subtype_val.comp continuous_fst).smul
    ((dartAngularTangent_continuous u).comp (continuous_subtype_val.comp continuous_snd))

theorem dartSectorPoint_range_isPreconnected (u : Pt) (hu : ‖u‖=1) (a b : ℝ) :
    IsPreconnected (Set.range (dartSectorPoint u hu a b)) := by
  letI : PreconnectedSpace (Ioo (0:ℝ) (1/2)) := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioo
  letI : PreconnectedSpace (Ioo a b) := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioo
  exact isPreconnected_range (dartSectorPoint_continuous u hu a b)

theorem dartSectorTangent_ne_zero (u : Pt) (hu : ‖u‖=1) (a b : ℝ) (s : DartSectorParameters a b) :
    (dartSectorTangent u hu a b s:Pt)≠0 := by
  intro he
  have H := congrArg norm he
  change ‖(s.1:ℝ) • dartAngularTangent u (s.2:ℝ)‖=‖(0:Pt)‖ at H
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos s.1.2.1,dartAngularTangent_norm,mul_one,norm_zero] at H
  exact s.1.2.1.ne' H

theorem actualDart_nonwrapping_sector_in_complement {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (u : ContactStarVertex X o) (i j : DartAngleIndex u)
    (hij : j.val=i.val+1)
    (s : DartSectorParameters (dartAngleIndexValue u i) (dartAngleIndexValue u j)) :
    dartSectorPoint (contactStarRay u) (contactStarRay_norm u) _ _ s∈actualComplement X o := by
  apply (actualDart_gnomonic_complement_iff hX u _).mpr
  refine ⟨dartSectorTangent_ne_zero _ _ _ _ s,?_⟩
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
theorem actualDart_nonwrapping_sector_same_region {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (u : ContactStarVertex X o) (i j : DartAngleIndex u)
    (hij : j.val=i.val+1)
    (s t : DartSectorParameters (dartAngleIndexValue u i) (dartAngleIndexValue u j)) :
    dartSectorPoint (contactStarRay u) (contactStarRay_norm u) _ _ s∈actualComplementaryRegion X o
      (dartSectorPoint (contactStarRay u) (contactStarRay_norm u) _ _ t) := by
  have H := dartSectorPoint_range_isPreconnected (contactStarRay u) (contactStarRay_norm u)
    (dartAngleIndexValue u i) (dartAngleIndexValue u j)
  apply H.subset_connectedComponentIn (Set.mem_range_self t) ?_ (Set.mem_range_self s)
  rintro p ⟨r,rfl⟩
  exact actualDart_nonwrapping_sector_in_complement hX u i j hij r

#print axioms actualDart_nonwrapping_sector_in_complement
#print axioms actualDart_nonwrapping_sector_same_region
end
end Erdos1084.PaperBCompletion
