import PaperBCompletion.ActualRegionCapSectorsMeasure
import PaperBCompletion.ActualRegionCapSectorsGaps

/-! Every actual open Rcap piece in a literal cyclic gap is placed in its
already constructed genuine region through the qualified4/5 chart. -/
namespace Erdos1084.PaperBCompletion
open Set MeasureTheory Erdos1084.Chain3D Erdos1084.Chain3D.PaperB
open scoped RealInnerProductSpace
noncomputable section

theorem regionCyclicAzimuth_lift {X : Finset Pt} {o : Pt} (u : ContactStarVertex X o)
    (i : DartAngleIndex u) (phi : ℝ) (hp : phi∈regionCyclicAzimuth u i) :
    ∃t : ℝ,t∈Ioo (dartAngleIndexValue u i) (dartCyclicSectorEnd u i) ∧
      (t=phi ∨ t=phi+2*Real.pi) := by
  unfold regionCyclicAzimuth at hp
  by_cases h : i.val+1<(orientedIncidentAngleSet u).card
  · rw [if_pos h] at hp
    refine ⟨phi,?_,Or.inl rfl⟩
    rwa [dartCyclicSectorEnd,if_pos h]
  · rw [if_neg h] at hp
    rw [dartCyclicSectorEnd,if_neg h]
    rcases hp with hp|hp
    · refine ⟨phi,⟨hp.1,?_⟩,Or.inl rfl⟩
      have H := (dartAngleIndexValue_principal u (dartNextAngleIndex i)).1
      linarith [hp.2]
    · refine ⟨phi+2*Real.pi,⟨?_,by linarith [hp.2]⟩,Or.inr rfl⟩
      have H := (dartAngleIndexValue_principal u i).2
      linarith [hp.1]

/-- Axis removal is null, but is explicit before angular reconstruction. -/
theorem regionCapPiece_tangent_polar (u : Pt) (hu : ‖u‖=1) (E : Set ℝ)
    (p : UnitDirections) (hp : p∈regionCapPiece u E) :
    0<‖dartGnomonic u (p:Pt)‖ ∧ ‖dartGnomonic u (p:Pt)‖<(4/5:ℝ) ∧
      dartGnomonic u (p:Pt)=‖dartGnomonic u (p:Pt)‖ •
        dartAngularTangent u (Complex.arg (orientedTangentComplex u (p:Pt))) := by
  have hcap := ((regionCapFramed_mem_iff u hu _ E p).mp hp.1).1
  have hgamma : (4/5:ℝ)<Real.sqrt (2/3) := by
    have H := Real.sq_sqrt (by norm_num : (0:ℝ)≤2/3)
    have H0 := Real.sqrt_nonneg (2/3:ℝ)
    nlinarith
  have hcap' : Real.sqrt (2/3)≤⟪u,(p:Pt)⟫ := by rw [real_inner_comm];exact hcap
  have hnear : (4/5:ℝ)<⟪u,(p:Pt)⟫ := hgamma.trans_le hcap'
  have hd : 0<⟪u,(p:Pt)⟫ := by linarith
  let q := dartGnomonic u (p:Pt)
  have hO : ⟪u,q⟫=0 := rightTransportGnomonic_orthogonal u (p:Pt) hu hd
  have hcomp : orientedTangentComplex u (p:Pt)≠0 := by
    intro hz
    apply hp.2
    change ((orientedTangentFrame u).symm (p:Pt)) 1=0 ∧
      ((orientedTangentFrame u).symm (p:Pt)) 2=0
    exact ⟨congrArg Complex.re hz,congrArg Complex.im hz⟩
  have hqC : orientedTangentComplex u q=
      (((⟪u,(p:Pt)⟫⁻¹:ℝ):ℂ))*orientedTangentComplex u (p:Pt) := by
    change orientedTangentComplex u (⟪u,(p:Pt)⟫⁻¹ • (p:Pt)-u)=_
    rw [rightTransportTangentComplex_sub,rightTransportTangentComplex_smul,
      rightTransportTangentComplex_axis u hu,sub_zero]
  have hqne : q≠0 := by
    have hqcn : orientedTangentComplex u q≠0 := by
      rw [hqC]
      exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (inv_ne_zero hd.ne')) hcomp
    intro hz
    apply hqcn
    rw [hz]
    apply Complex.ext <;> simp [orientedTangentComplex]
  have hn : 0<‖q‖ := norm_pos_iff.mpr hqne
  have hsquare := rightSurjective_Rcap_chart_square u hu p hcap'
  have h4 : ‖q‖<(4/5:ℝ) := by nlinarith only [hsquare,norm_nonneg q]
  have harg : Complex.arg (orientedTangentComplex u (rayPoint q))=
      Complex.arg (orientedTangentComplex u (p:Pt)) := by
    rw [rayPoint,rightTransportTangentComplex_smul,
      Complex.arg_real_mul _ (inv_pos.mpr hn),hqC,Complex.arg_real_mul _ (inv_pos.mpr hd)]
  have H := rightSurjective_tangent_polar u q hu hO hn
  rw [harg] at H
  exact ⟨hn,h4,H⟩

noncomputable def actualRegionCapSector {X : Finset Pt} {o : Pt}
    (u : ContactStarVertex X o) (i : DartAngleIndex u) : Set UnitDirections :=
  regionCapPiece (contactStarRay u) (regionCyclicAzimuth u i)

theorem actualRegionCapSector_measurable {X : Finset Pt} {o : Pt}
    (u : ContactStarVertex X o) (i : DartAngleIndex u) : MeasurableSet (actualRegionCapSector u i) :=
  regionCapPiece_measurable _ _ (regionCyclicAzimuth_measurable u i)

theorem actualRegionCapSector_real_area {X : Finset Pt} {o : Pt}
    (u : ContactStarVertex X o) (i : DartAngleIndex u) :
    solidAngle.real (actualRegionCapSector u i)=
      (1-Real.sqrt (2/3))*(dartCyclicSectorEnd u i-dartAngleIndexValue u i) := by
  rw [actualRegionCapSector,regionCapPiece_real_area _ (contactStarRay_norm u) _
    (regionCyclicAzimuth_measurable u i) (regionCyclicAzimuth_subset_chart u i),
    regionCyclicAzimuth_real_length]

theorem actualRegionCapSector_subset_region_cap {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (u : ContactStarVertex X o) (i : DartAngleIndex u) :
    actualRegionCapSector u i⊆(actualCyclicSectorRegion hX u i).val∩actualRCap u := by
  intro p hp
  have hmem := (regionCapFramed_mem_iff _ (contactStarRay_norm u) _ _ p).mp hp.1
  have hcap : Real.sqrt (2/3)≤⟪contactStarRay u,(p:Pt)⟫ := by rw [real_inner_comm];exact hmem.1
  have hnear : (4/5:ℝ)<⟪contactStarRay u,(p:Pt)⟫ := by
    have H := Real.sq_sqrt (by norm_num : (0:ℝ)≤2/3)
    have H0 := Real.sqrt_nonneg (2/3:ℝ)
    nlinarith only [H,H0,hcap]
  obtain ⟨hn,h4,hpolar⟩ := regionCapPiece_tangent_polar _ (contactStarRay_norm u) _ p hp
  let q := dartGnomonic (contactStarRay u) (p:Pt)
  let phi := Complex.arg (orientedTangentComplex (contactStarRay u) (p:Pt))
  obtain ⟨t,ht,hteq⟩ := regionCyclicAzimuth_lift u i phi hmem.2
  let s : RightWideCyclicSectorParameters u i := ⟨⟨‖q‖,hn,h4⟩,⟨t,ht⟩⟩
  have heT : dartAngularTangent (contactStarRay u) t=dartAngularTangent (contactStarRay u) phi := by
    rcases hteq with rfl|rfl
    · rfl
    · exact rightTransportAngular_add_two_pi _ _
  have hvec : (rightWideSectorTangent (contactStarRay u) (contactStarRay_norm u) _ _ s:Pt)=q := by
    change ‖q‖ • dartAngularTangent (contactStarRay u) t=q
    rw [heT]
    exact hpolar.symm
  have hqp := rightSurjective_chart_inverse_point _ (contactStarRay_norm u) p hnear
  have hpEq : rightWideSectorPoint (contactStarRay u) (contactStarRay_norm u) _ _ s=p := by
    apply Subtype.ext
    change rayPoint (contactStarRay u+(rightWideSectorTangent (contactStarRay u) (contactStarRay_norm u) _ _ s:Pt))=(p:Pt)
    rw [hvec]
    exact congrArg Subtype.val hqp
  refine ⟨?_,hmem.1⟩
  rw [←hpEq]
  exact actualRightWide_cyclic_sector_contains hX u i s

theorem actualRegionCapSector_pairwiseDisjoint {X : Finset Pt} {o : Pt}
    (u : ContactStarVertex X o) :
    Pairwise (fun i j : DartAngleIndex u=>Disjoint (actualRegionCapSector u i) (actualRegionCapSector u j)) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro p hp hq
  have hi := ((regionCapFramed_mem_iff _ (contactStarRay_norm u) _ _ p).mp hp.1).2
  have hj := ((regionCapFramed_mem_iff _ (contactStarRay_norm u) _ _ p).mp hq.1).2
  exact Set.disjoint_left.mp (regionCyclicAzimuth_pairwiseDisjoint u hij) hi hj

#print axioms regionCyclicAzimuth_lift
#print axioms regionCapPiece_tangent_polar
#print axioms actualRegionCapSector_real_area
#print axioms actualRegionCapSector_subset_region_cap
#print axioms actualRegionCapSector_pairwiseDisjoint
end
end Erdos1084.PaperBCompletion
