import PaperBCompletion.ActualGlobalHoleAdmissionAngles
import Chain3D.PaperBAssemblyLedger

/-! The actual physical contact-free set lies in the genuine spherical
inner erosion of the actual contact-star R-free set. No face data are used. -/
namespace Erdos1084.PaperBCompletion
open Erdos1084.Chain3D Erdos1084.Chain3D.PaperB Set MeasureTheory
open scoped RealInnerProductSpace
noncomputable section

def sphericalInnerErosion (S : Set UnitDirections) (eps : ℝ) : Set UnitDirections :=
  {p | p∈S ∧ ∀ q : UnitDirections, InnerProductGeometry.angle (p : Pt) (q : Pt)<eps → q∈S}

theorem sphericalInnerErosion_zero (S : Set UnitDirections) : sphericalInnerErosion S 0=S := by
  ext p
  constructor
  · exact fun hp => hp.1
  · intro hp
    refine ⟨hp,?_⟩
    intro q hq
    exact False.elim ((not_lt_of_ge (InnerProductGeometry.angle_nonneg (p : Pt) (q : Pt))) hq)

theorem physical_contact_free_inner_upper {X : Finset Pt} {o : Pt}
    (p : UnitDirections) (hp : p∈contactFreeUnitDirections X o) (u : ContactStarVertex X o) :
    ⟪(p : Pt),contactStarRay u⟫≤(100000/158731 : ℝ) := by
  have hu : u.1∈contactNeighbors X o := by
    rw [← contactStarSites_eq_neighbors]
    exact u.property
  have H := hp u.1 hu
  change (158731/100000 : ℝ)*⟪(p : Pt),contactStarRay u⟫≤1 at H
  nlinarith only [H]

theorem physical_contact_free_angle_lower {X : Finset Pt} {o : Pt}
    (p : UnitDirections) (hp : p∈contactFreeUnitDirections X o) (u : ContactStarVertex X o) :
    Real.arccos (100000/158731 : ℝ)≤InnerProductGeometry.angle (p : Pt) (contactStarRay u) := by
  rw [InnerProductGeometry.angle,direction_norm,contactStarRay_norm,one_mul,div_one]
  exact Real.arccos_le_arccos (physical_contact_free_inner_upper p hp u)

theorem actual_R_cap_angle_upper {X : Finset Pt} {o : Pt}
    (q : UnitDirections) (u : ContactStarVertex X o) (hq : q∈actualRCap u) :
    InnerProductGeometry.angle (q : Pt) (contactStarRay u)≤lensRadius := by
  change Real.arccos (⟪(q : Pt),contactStarRay u⟫/(‖(q : Pt)‖*‖contactStarRay u‖))≤
    Real.arccos (Real.sqrt (2/3))
  rw [direction_norm,contactStarRay_norm,one_mul,div_one]
  exact Real.arccos_le_arccos hq

theorem physical_contact_free_subset_Rfree {X : Finset Pt} {o : Pt} :
    contactFreeUnitDirections X o⊆actualRFree X o := by
  intro p hp
  change p∉actualRCapUnion X o
  intro hR
  obtain ⟨u,hu⟩ := Set.mem_iUnion.mp hR
  have hlo : Real.sqrt (2/3)≤⟪(p : Pt),contactStarRay u⟫ := hu
  have hhi := physical_contact_free_inner_upper p hp u
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ)≤2/3)
  have hn := Real.sqrt_nonneg (2/3 : ℝ)
  nlinarith only [hs,hn,hlo,hhi]

/-- Every actual angular neighbor inside the exact positive margin is R-free.
The triangle inequality here was proved from unit-vector Cauchy--Schwarz. -/
theorem physical_contact_free_neighborhood_Rfree {X : Finset Pt} {o : Pt}
    (p : UnitDirections) (hp : p∈contactFreeUnitDirections X o)
    (q : UnitDirections)
    (hnear : InnerProductGeometry.angle (p : Pt) (q : Pt)<paperBFaceEpsilon) :
    q∈actualRFree X o := by
  change q∉actualRCapUnion X o
  intro hR
  obtain ⟨u,hu⟩ := Set.mem_iUnion.mp hR
  have hA := physical_contact_free_angle_lower p hp u
  have hB := actual_R_cap_angle_upper q u hu
  have htri := actual_unit_angle_triangle (p : Pt) (q : Pt) (contactStarRay u)
    (direction_norm p) (direction_norm q) (contactStarRay_norm u)
  unfold paperBFaceEpsilon at hnear
  linarith only [hA,hB,htri,hnear]

theorem physical_contact_free_subset_inner_erosion {X : Finset Pt} {o : Pt} :
    contactFreeUnitDirections X o⊆sphericalInnerErosion (actualRFree X o) paperBFaceEpsilon := by
  intro p hp
  exact ⟨physical_contact_free_subset_Rfree hp,
    fun q hq => physical_contact_free_neighborhood_Rfree p hp q hq⟩

theorem actual_RFree_measurable (X : Finset Pt) (o : Pt) : MeasurableSet (actualRFree X o) := by
  exact (MeasurableSet.iUnion (fun u : ContactStarVertex X o =>
    (unitCap_isClosed (contactStarRay u) (Real.sqrt (2/3))).measurableSet)).compl

#print axioms sphericalInnerErosion_zero
#print axioms physical_contact_free_neighborhood_Rfree
#print axioms physical_contact_free_subset_inner_erosion
end
end Erdos1084.PaperBCompletion
