import PaperBCompletion.ProperTangentAzimuthCore
import PaperBCompletion.ActualRegionCapSectorsMeasure

/-! Actual solid-angle of a closed reference cap wedge. The axis, both
azimuth boundaries and the closed cap boundary are all retained. -/
namespace Erdos1084.PaperBCompletion
open Erdos1084.Chain3D Erdos1084.Chain3D.PaperB Set MeasureTheory
open scoped RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 300000
set_option maxRecDepth 2048

def properTangentAzimuthReferenceWedge (c C S : ℝ) : Set UnitDirections :=
  {p | c≤(p:Pt) 0 ∧ 0≤(p:Pt) 2 ∧ 0≤S*(p:Pt) 1-C*(p:Pt) 2}

theorem properTangentAzimuth_closed_chart (C S : ℝ) (hS : 0<S) :
    Icc 0 (properTangentAzimuthAngle C S)⊆Ioo (-Real.pi) Real.pi := by
  intro phi hp
  obtain ⟨_,hupper⟩ := properTangentAzimuthAngle_range C S hS
  exact ⟨lt_of_lt_of_le (neg_neg_of_pos Real.pi_pos) hp.1,lt_of_le_of_lt hp.2 hupper⟩

theorem properTangentAzimuth_closed_length (C S : ℝ) (hS : 0<S) :
    volume.real (Icc 0 (properTangentAzimuthAngle C S))=properTangentAzimuthAngle C S := by
  rw [Measure.real,Real.volume_Icc,sub_zero,
    ENNReal.toReal_ofReal (properTangentAzimuthAngle_range C S hS).1.le]

theorem properTangentAzimuth_reference_set (c C S : ℝ) (hS : 0<S) :
    regionAzimuthUnit c (Icc 0 (properTangentAzimuthAngle C S))=
      properTangentAzimuthReferenceWedge c C S := by
  ext p
  have hinner : ⟪(p:Pt),EuclideanSpace.single 0 (1:ℝ)⟫=(p:Pt) 0 := by
    simp [EuclideanSpace.inner_single_right]
  change (c≤⟪(p:Pt),EuclideanSpace.single 0 (1:ℝ)⟫ ∧
    Complex.arg (⟨(p:Pt) 1,(p:Pt) 2⟩:ℂ)∈Icc 0 (properTangentAzimuthAngle C S))↔_
  rw [hinner,properTangentAzimuth_coordinates_iff C S ((p:Pt) 1) ((p:Pt) 2) hS]
  rfl

theorem properTangentAzimuth_reference_measurable (c C S : ℝ) (hS : 0<S) :
    MeasurableSet (properTangentAzimuthReferenceWedge c C S) := by
  rw [←properTangentAzimuth_reference_set c C S hS]
  exact regionAzimuthUnit_measurable c _ measurableSet_Icc

/-- The original actual solidAngle, with no supplied wedge-area premise. -/
theorem properTangentAzimuth_reference_real_area (c C S : ℝ)
    (hc : 0<c) (hc1 : c≤1) (hS : 0<S) :
    solidAngle.real (properTangentAzimuthReferenceWedge c C S)=
      (1-c)*properTangentAzimuthAngle C S := by
  rw [←properTangentAzimuth_reference_set c C S hS,
    regionAzimuthUnit_real_area c hc hc1 _ measurableSet_Icc
      (properTangentAzimuth_closed_chart C S hS),properTangentAzimuth_closed_length C S hS]

#print axioms properTangentAzimuth_reference_set
#print axioms properTangentAzimuth_reference_real_area
end
end Erdos1084.PaperBCompletion
