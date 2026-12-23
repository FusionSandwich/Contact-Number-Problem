import PaperBCompletion.ActualWholeWalkDartLens
import PaperBCompletion.ActualWholeWalkPerimeterMain
import Chain3D.PaperBFaceAdmission

/-! The recovered lens chord is applied to EVERY original face-dart
occurrence and the derived actual perimeter. Only universal classical outer
spherical isoperimetry remains an explicit input. -/
namespace Erdos1084.PaperBCompletion
open Set MeasureTheory Erdos1084.Chain3D Erdos1084.Chain3D.PaperB Classical
open scoped BigOperators RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 600000
variable {X : Finset Pt} {o : Pt}

def actualWholeWalkLensSlope : ℝ :=
  (lensClosed (1/2)/(2*lensRadius-Real.pi/3))/2

theorem actualWholeWalkLensSlope_nonneg : 0≤actualWholeWalkLensSlope := by
  have hHalf : Real.arccos (1/2 : ℝ)=Real.pi/3 := by
    rw [←Real.cos_pi_div_three]
    exact Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])
  have hstrict : Real.pi/3<2*lensRadius := by
    rw [lensRadius_double,←hHalf]
    exact Real.arccos_lt_arccos (by norm_num) (by norm_num) (by norm_num)
  exact div_nonneg (div_nonneg (lensClosed_nonneg (1/2) (by norm_num) le_rfl)
    (sub_nonneg.mpr hstrict.le)) (by norm_num)

theorem actual_original_dart_half_lens_chord (hX : UnitSeparated X)
    (d : ActualStarDart X o) :
    lensClosed ⟪contactStarRay d.fst,contactStarRay d.snd⟫/2≤
      actualWholeWalkLensSlope*
        (2*lensRadius-Real.arccos ⟪contactStarRay d.fst,contactStarRay d.snd⟫) := by
  have HB := actual_original_dart_length_bounds hX d
  have H := lens_angle_chord (Real.arccos ⟪contactStarRay d.fst,contactStarRay d.snd⟫)
    HB.1 (by rw [lensRadius_double];exact HB.2.le)
  rw [Real.cos_arccos (by linarith only [d.adj.2] : -1≤⟪contactStarRay d.fst,contactStarRay d.snd⟫)
    ((contactStarRay_inner_le_half hX d.fst d.snd d.adj.1).trans (by norm_num))] at H
  calc
    _≤(lensClosed (1/2)*(2*lensRadius-Real.arccos ⟪contactStarRay d.fst,contactStarRay d.snd⟫)/
        (2*lensRadius-Real.pi/3))/2 := div_le_div_of_nonneg_right H (by norm_num)
    _=_ := by unfold actualWholeWalkLensSlope;ring

theorem actualWholeWalk_side_income_chord (hX : UnitSeparated X)
    (F : ActualComplementaryFace X o) :
    actualRegionRShortSideIncome hX F≤actualWholeWalkLensSlope*
      ((actualWholeWalkLength hX F:ℝ)*(2*lensRadius)-actualWholeWalkPerimeter hX F) := by
  rw [actualWholeWalk_side_income_eq_dart_lenses]
  calc
    _≤∑d : ActualWholeWalkFaceDart hX F,actualWholeWalkLensSlope*
        (2*lensRadius-Real.arccos ⟪contactStarRay d.val.fst,contactStarRay d.val.snd⟫) :=
      Finset.sum_le_sum (fun d _=>actual_original_dart_half_lens_chord hX d.val)
    _=_ := by
      rw [←Finset.mul_sum,Finset.sum_sub_distrib]
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
        actualWholeWalkPerimeter,actualWholeWalkLength_eq_dart_fiber]

theorem actualWholeWalk_side_income_coupled (hOuter : GeneralSphericalOuterIsoperimetry)
    (hX : UnitSeparated X) [Nontrivial (ContactStarVertex X o)]
    (hconn : (contactShortGraph X o).Connected) (F : ActualComplementaryFace X o) :
    actualRegionRShortSideIncome hX F≤actualWholeWalkLensSlope*
      ((actualWholeWalkLength hX F:ℝ)*(2*lensRadius)-
        max ((actualWholeWalkLength hX F:ℝ)*(Real.pi/3))
          (Real.sqrt (solidAngle.real F.val*(4*Real.pi-solidAngle.real F.val)))) := by
  have Hmin := (actual_whole_walk_perimeter_bounds hX F).1
  have Hiso := actual_whole_walk_perimeter_isoperimetry hOuter hX hconn F
  exact (actualWholeWalk_side_income_chord hX F).trans
    (mul_le_mul_of_nonneg_left (sub_le_sub_left (max_le Hmin Hiso) _)
      actualWholeWalkLensSlope_nonneg)

theorem actualWholeWalk_Rfree_coupled_upper (hOuter : GeneralSphericalOuterIsoperimetry)
    (hX : UnitSeparated X) [Nontrivial (ContactStarVertex X o)]
    (hconn : (contactShortGraph X o).Connected) (F : ActualComplementaryFace X o) :
    solidAngle.real (F.val∩actualRFree X o)≤
      Real.sqrt (2/3)*solidAngle.real F.val-
        ((actualWholeWalkLength hX F:ℝ)-2)*Real.pi*(1-Real.sqrt (2/3))+
        actualWholeWalkLensSlope*((actualWholeWalkLength hX F:ℝ)*(2*lensRadius)-
          max ((actualWholeWalkLength hX F:ℝ)*(Real.pi/3))
            (Real.sqrt (solidAngle.real F.val*(4*Real.pi-solidAngle.real F.val)))) := by
  have H := actualWholeWalk_Rfree_exact hX hconn F
  have HJ := actualWholeWalk_side_income_coupled hOuter hX hconn F
  linarith only [H,HJ]

theorem actualWholeWalk_Rfree_affine_curved_upper (hOuter : GeneralSphericalOuterIsoperimetry)
    (hX : UnitSeparated X) [Nontrivial (ContactStarVertex X o)]
    (hconn : (contactShortGraph X o).Connected) (F : ActualComplementaryFace X o) :
    solidAngle.real (F.val∩actualRFree X o)≤
      Real.sqrt (2/3)*solidAngle.real F.val-
        ((actualWholeWalkLength hX F:ℝ)-2)*Real.pi*(1-Real.sqrt (2/3))+
        actualWholeWalkLensSlope*((actualWholeWalkLength hX F:ℝ)*(2*lensRadius)-
          (actualWholeWalkLength hX F:ℝ)*(Real.pi/3)) ∧
    solidAngle.real (F.val∩actualRFree X o)≤
      Real.sqrt (2/3)*solidAngle.real F.val-
        ((actualWholeWalkLength hX F:ℝ)-2)*Real.pi*(1-Real.sqrt (2/3))+
        actualWholeWalkLensSlope*((actualWholeWalkLength hX F:ℝ)*(2*lensRadius))-
        actualWholeWalkLensSlope*Real.sqrt (solidAngle.real F.val*(4*Real.pi-solidAngle.real F.val)) := by
  have H := actualWholeWalk_Rfree_coupled_upper hOuter hX hconn F
  have HE := face_coupled_envelopes (Real.sqrt (2/3))
    (-((actualWholeWalkLength hX F:ℝ)-2)*Real.pi*(1-Real.sqrt (2/3)))
    actualWholeWalkLensSlope ((actualWholeWalkLength hX F:ℝ)*(2*lensRadius))
    ((actualWholeWalkLength hX F:ℝ)*(Real.pi/3)) (solidAngle.real F.val)
    actualWholeWalkLensSlope_nonneg
  simp only [sphericalPerimeterProfile] at HE
  constructor <;> linarith only [H,HE.1,HE.2]

#print axioms actualWholeWalkLensSlope_nonneg
#print axioms actual_original_dart_half_lens_chord
#print axioms actualWholeWalk_side_income_chord
#print axioms actualWholeWalk_side_income_coupled
#print axioms actualWholeWalk_Rfree_coupled_upper
#print axioms actualWholeWalk_Rfree_affine_curved_upper
end
end Erdos1084.PaperBCompletion
