import PaperBCompletion.ActualGlobalHoleAdmissionGeometry
import PaperBCompletion.ActualShortEdgeCount

/-! The general classical spherical inner-parallel input and its actual
packing consumer. The external input is quantified over ALL measurable
sphere sets of area strictly below 4pi, not a packing-specific admission. -/
namespace Erdos1084.PaperBCompletion
open Erdos1084.Chain3D Erdos1084.Chain3D.PaperB Set MeasureTheory Classical
noncomputable section

/-- Explicit GENERAL classical spherical isoperimetric parallel-set input.
The whole sphere is excluded: its erosion is still the whole sphere, whereas
the clipped disk formula at area 4pi would be smaller for positive epsilon.
This proposition is an external published/classical input, not an axiom or
an internally proved geometric theorem. -/
def GeneralSphericalInnerIsoperimetry : Prop :=
  ∀ S : Set UnitDirections, MeasurableSet S →
    0≤solidAngle.real S → solidAngle.real S<4*Real.pi →
    ∀ eps : ℝ, 0≤eps → eps≤Real.pi/2 →
      solidAngle.real (sphericalInnerErosion S eps)≤holePhi eps (solidAngle.real S)

/-- Actual physical contact-free area from a GENERAL classical input.
The contact-star neighborhood inclusion and measurability are derived. -/
theorem actual_contact_area_hole_bound
    (hIso : GeneralSphericalInnerIsoperimetry) (X : Finset Pt) (o : Pt)
    (hproper : solidAngle.real (actualRFree X o)<4*Real.pi) :
    actualContactArea X o≤(158731/100000 : ℝ)^2*
      holePhi paperBFaceEpsilon (solidAngle.real (actualRFree X o)) := by
  have hm : solidAngle.real (contactFreeUnitDirections X o)≤
      solidAngle.real (sphericalInnerErosion (actualRFree X o) paperBFaceEpsilon) :=
    measureReal_mono physical_contact_free_subset_inner_erosion
  have H := hIso (actualRFree X o) (actual_RFree_measurable X o)
    ENNReal.toReal_nonneg hproper paperBFaceEpsilon
    paperBFaceEpsilon_bounds.1 paperBFaceEpsilon_bounds.2
  exact mul_le_mul_of_nonneg_left (hm.trans H) (sq_nonneg (158731/100000 : ℝ))

/-- A supplied scalar upper cap G in [0,12] gives the actual geometric
hole bound. The forbidden area-4pi case is excluded by G<=12<4pi. -/
theorem actual_contact_area_hole_at_upper
    (hIso : GeneralSphericalInnerIsoperimetry) (X : Finset Pt) (o : Pt)
    (G : ℝ) (hfree : solidAngle.real (actualRFree X o)≤G) (hG : 0≤G) (hG12 : G≤12) :
    actualContactArea X o≤(158731/100000 : ℝ)^2*holePhi paperBFaceEpsilon G := by
  have hp : solidAngle.real (actualRFree X o)<4*Real.pi :=
    (hfree.trans hG12).trans_lt paperBFaceHole_range.2
  have H := actual_contact_area_hole_bound hIso X o hp
  exact H.trans (mul_le_mul_of_nonneg_left
    (actual_hole_le_at_upper _ G hfree hG hG12) (sq_nonneg (158731/100000 : ℝ)))

/-- The actual graph-edge account supplies the area cap. Its only extra
premise is the displayed scalar inequality for the actual degree/edge count;
no neighborhood, face, exposure, local-price or Euler proposition is assumed. -/
theorem actual_contact_area_hole_from_graph_upper
    (hIso : GeneralSphericalInnerIsoperimetry) (X : Finset Pt) (hX : UnitSeparated X)
    (o : Pt) (G : ℝ) (hG : 0≤G) (hG12 : G≤12)
    (henv : 4*Real.pi-(contactDeg X o : ℝ)*(2*Real.pi*(1-Real.sqrt (2/3)))+
      ((contactShortGraph X o).edgeFinset.card : ℝ)*lensClosed (1/2)≤G) :
    actualContactArea X o≤(158731/100000 : ℝ)^2*holePhi paperBFaceEpsilon G := by
  exact actual_contact_area_hole_at_upper hIso X o G
    ((actual_R_free_graph_edge_upper hX).trans henv) hG hG12

#print axioms actual_contact_area_hole_bound
#print axioms actual_contact_area_hole_at_upper
#print axioms actual_contact_area_hole_from_graph_upper
end
end Erdos1084.PaperBCompletion
