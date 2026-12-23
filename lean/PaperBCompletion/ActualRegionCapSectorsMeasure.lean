import PaperBCompletion.ActualRegionCapSectorsVolume
import PaperBCompletion.ActualOrientedAngles

namespace Erdos1084.PaperBCompletion
open Erdos1084.Chain3D Erdos1084.Chain3D.PaperB Set MeasureTheory Classical
open scoped ENNReal Pointwise RealInnerProductSpace

noncomputable def regionAzimuthUnit (c : ℝ) (E : Set ℝ) : Set UnitDirections :=
  unitCap (EuclideanSpace.single 0 1) c∩{p|capSectorSpatialArg (p:Pt)∈E}

noncomputable def regionAzimuthBody (c : ℝ) (E : Set ℝ) : Set Pt :=
  unitCone (EuclideanSpace.single 0 1) c∩{p|capSectorSpatialArg p∈E}

theorem regionAzimuthUnit_measurable (c : ℝ) (E : Set ℝ) (hE : MeasurableSet E) :
    MeasurableSet (regionAzimuthUnit c E) :=
  (unitCap_isClosed _ _).measurableSet.inter
    ((capSectorSpatialArg_measurable.comp measurable_subtype_coe) hE)

theorem regionAzimuthUnit_cone (c : ℝ) (E : Set ℝ) :
    Ioo (0:ℝ) 1 • (Subtype.val '' regionAzimuthUnit c E)=
      regionAzimuthBody c E \ ({0}∪Metric.sphere (0:Pt) 1) := by
  ext p
  constructor
  · rintro ⟨a,ha,v,⟨u,hu,rfl⟩,rfl⟩
    have H : a • (u:Pt)∈Ioo (0:ℝ) 1 •
        (Subtype.val '' unitCap (EuclideanSpace.single 0 1) c) :=
      ⟨a,ha,(u:Pt),⟨u,hu.1,rfl⟩,rfl⟩
    rw [unitCap_cone] at H
    refine ⟨⟨H.1,?_⟩,H.2⟩
    change capSectorSpatialArg (a • (u:Pt))∈E
    rw [capSectorSpatialArg_pos_smul a ha.1]
    exact hu.2
  · rintro ⟨⟨hp,harg⟩,hne⟩
    have H : p∈Ioo (0:ℝ) 1 • (Subtype.val '' unitCap (EuclideanSpace.single 0 1) c) := by
      rw [unitCap_cone]
      exact ⟨hp,hne⟩
    obtain ⟨a,ha,v,⟨u,hu,rfl⟩,rfl⟩ := H
    refine ⟨a,ha,(u:Pt),⟨u,⟨hu,?_⟩,rfl⟩,rfl⟩
    change capSectorSpatialArg (a • (u:Pt))∈E at harg
    change capSectorSpatialArg (u:Pt)∈E
    rwa [capSectorSpatialArg_pos_smul a ha.1] at harg

theorem regionAzimuthBody_coordinates (c : ℝ) (hc : 0<c) (hc1 : c≤1) (E : Set ℝ) :
    regionAzimuthBody c E=triplePoint '' regionAzimuthSolid c E := by
  have he : unitCone (EuclideanSpace.single 0 1) c=axialCapBody c := by
    ext p
    simp [unitCone,axialCapBody,EuclideanSpace.inner_single_right]
  unfold regionAzimuthBody
  rw [he,axialCapBody_coordinates c hc hc1]
  ext p
  constructor
  · rintro ⟨⟨q,hq,rfl⟩,harg⟩
    exact ⟨q,⟨hq.1,hq.2,harg⟩,rfl⟩
  · rintro ⟨q,⟨hz,hq,harg⟩,rfl⟩
    exact ⟨⟨q,⟨hz,hq⟩,rfl⟩,harg⟩

theorem regionAzimuthUnit_real_area (c : ℝ) (hc : 0<c) (hc1 : c≤1)
    (E : Set ℝ) (hE : MeasurableSet E) (hsub : E⊆Ioo (-Real.pi) Real.pi) :
    solidAngle.real (regionAzimuthUnit c E)=(1-c)*volume.real E := by
  have H : solidAngle (regionAzimuthUnit c E)=ENNReal.ofReal ((1-c)*volume.real E) := by
    rw [solidAngle,(volume:Measure Pt).toSphere_apply' (regionAzimuthUnit_measurable c E hE),
      regionAzimuthUnit_cone,measure_diff_null (measure_union_null (measure_singleton 0)
        (Measure.addHaar_sphere volume (0:Pt) 1))]
    have hd : Module.finrank ℝ Pt=3 := by simp [Pt]
    rw [hd,regionAzimuthBody_coordinates c hc hc1 E,triplePoint_volume_image,
      regionAzimuthSolid_volume c hc hc1 E hE hsub]
    norm_num only [Nat.cast_ofNat]
    rw [show (3:ℝ≥0∞)=ENNReal.ofReal 3 by norm_num,
      ←ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤3)]
    congr 1
    ring
  have ha : 0≤volume.real E := ENNReal.toReal_nonneg
  rw [Measure.real,H,ENNReal.toReal_ofReal (mul_nonneg (sub_nonneg.mpr hc1) ha)]

noncomputable def regionCapFramed (u : Pt) (c : ℝ) (E : Set ℝ) : Set UnitDirections :=
  triangleSphereMap (orientedTangentFrame u).symm ⁻¹' regionAzimuthUnit c E

theorem regionCapFramed_mem_iff (u : Pt) (hu : ‖u‖=1) (c : ℝ) (E : Set ℝ) (p : UnitDirections) :
    p∈regionCapFramed u c E ↔ c≤⟪(p:Pt),u⟫ ∧ Complex.arg (orientedTangentComplex u (p:Pt))∈E := by
  have H := (orientedTangentFrame u).inner_map_map
    ((orientedTangentFrame u).symm (p:Pt)) (EuclideanSpace.single 0 1)
  rw [(orientedTangentFrame u).apply_symm_apply,orientedTangentFrame_axis u hu] at H
  change (c≤⟪(orientedTangentFrame u).symm (p:Pt),EuclideanSpace.single 0 1⟫ ∧ _)↔_
  rw [←H]
  rfl

theorem regionCapFramed_real_area (u : Pt) (_hu : ‖u‖=1) (c : ℝ) (hc : 0<c) (hc1 : c≤1)
    (E : Set ℝ) (hE : MeasurableSet E) (hsub : E⊆Ioo (-Real.pi) Real.pi) :
    solidAngle.real (regionCapFramed u c E)=(1-c)*volume.real E := by
  change (solidAngle (triangleSphereMap (orientedTangentFrame u).symm ⁻¹' regionAzimuthUnit c E)).toReal=_
  rw [solidAngle_isometry_preimage _ _ (regionAzimuthUnit_measurable c E hE)]
  exact regionAzimuthUnit_real_area c hc hc1 E hE hsub

def regionCapAxis (u : Pt) : Set UnitDirections :=
  {p|((orientedTangentFrame u).symm (p:Pt)) 1=0 ∧ ((orientedTangentFrame u).symm (p:Pt)) 2=0}

theorem regionCapAxis_measurable (u : Pt) : MeasurableSet (regionCapAxis u) :=
  (isClosed_eq (by fun_prop) continuous_const).measurableSet.inter
    (isClosed_eq (by fun_prop) continuous_const).measurableSet

theorem regionCapAxis_null (u : Pt) : solidAngle (regionCapAxis u)=0 := actualCapSector_axis_null u

noncomputable def regionCapPiece (u : Pt) (E : Set ℝ) : Set UnitDirections :=
  regionCapFramed u (Real.sqrt (2/3)) E \ regionCapAxis u

theorem regionCapPiece_measurable (u : Pt) (E : Set ℝ) (hE : MeasurableSet E) :
    MeasurableSet (regionCapPiece u E) :=
  ((regionAzimuthUnit_measurable _ E hE).preimage (triangleSphereMap_continuous _).measurable).diff
    (regionCapAxis_measurable u)

theorem regionCapPiece_real_area (u : Pt) (hu : ‖u‖=1) (E : Set ℝ)
    (hE : MeasurableSet E) (hsub : E⊆Ioo (-Real.pi) Real.pi) :
    solidAngle.real (regionCapPiece u E)=(1-Real.sqrt (2/3))*volume.real E := by
  have hc : 0<Real.sqrt (2/3:ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have hc1 : Real.sqrt (2/3:ℝ)≤1 := by
    have H := Real.sq_sqrt (by norm_num : (0:ℝ)≤2/3)
    have H0 := Real.sqrt_nonneg (2/3:ℝ)
    nlinarith
  change (solidAngle (regionCapFramed u (Real.sqrt (2/3)) E \ regionCapAxis u)).toReal=_
  rw [measure_diff_null (regionCapAxis_null u)]
  exact regionCapFramed_real_area u hu _ hc hc1 E hE hsub

#print axioms regionAzimuthUnit_real_area
#print axioms regionCapFramed_mem_iff
#print axioms regionCapAxis_null
#print axioms regionCapPiece_real_area
end Erdos1084.PaperBCompletion
