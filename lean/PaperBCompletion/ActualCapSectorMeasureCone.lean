import PaperBCompletion.ActualCapSectorMeasureSolid

namespace Erdos1084.PaperBCompletion
open Erdos1084.Chain3D Erdos1084.Chain3D.PaperB Set MeasureTheory Classical
open scoped ENNReal Pointwise RealInnerProductSpace

noncomputable def capSectorSpatialArg (p : Pt) : ℝ := capSectorPlaneArg (p 1,p 2)

theorem capSectorSpatialArg_measurable : Measurable capSectorSpatialArg :=
  capSectorPlaneArg_measurable.comp (by fun_prop)

theorem capSectorSpatialArg_pos_smul (a : ℝ) (ha : 0<a) (p : Pt) :
    capSectorSpatialArg (a • p)=capSectorSpatialArg p := by
  change Complex.arg (⟨a*p 1,a*p 2⟩ : ℂ)=Complex.arg (⟨p 1,p 2⟩ : ℂ)
  have he : (⟨a*p 1,a*p 2⟩ : ℂ)=(a:ℂ)*(⟨p 1,p 2⟩ : ℂ) := by
    rw [Complex.mk_eq_add_mul_I,Complex.mk_eq_add_mul_I,
      Complex.ofReal_mul,Complex.ofReal_mul]
    ring
  rw [he,Complex.arg_real_mul _ ha]

noncomputable def capSectorUnit (c theta : ℝ) : Set UnitDirections :=
  unitCap (EuclideanSpace.single 0 1) c ∩
    {p | capSectorSpatialArg (p:Pt)∈Icc (-theta/2) (theta/2)}

noncomputable def capSectorBody (c theta : ℝ) : Set Pt :=
  unitCone (EuclideanSpace.single 0 1) c ∩
    {p | capSectorSpatialArg p∈Icc (-theta/2) (theta/2)}

theorem capSectorUnit_measurable (c theta : ℝ) : MeasurableSet (capSectorUnit c theta) :=
  (unitCap_isClosed _ _).measurableSet.inter
    ((capSectorSpatialArg_measurable.comp measurable_subtype_coe) measurableSet_Icc)

theorem capSector_cone (c theta : ℝ) :
    Ioo (0:ℝ) 1 • (Subtype.val '' capSectorUnit c theta)=
      capSectorBody c theta \ ({0}∪Metric.sphere (0:Pt) 1) := by
  ext p
  constructor
  · rintro ⟨a,ha,v,⟨u,hu,rfl⟩,rfl⟩
    have H : a • (u:Pt)∈Ioo (0:ℝ) 1 •
        (Subtype.val '' unitCap (EuclideanSpace.single 0 1) c) :=
      ⟨a,ha,(u:Pt),⟨u,hu.1,rfl⟩,rfl⟩
    rw [unitCap_cone] at H
    refine ⟨⟨H.1,?_⟩,H.2⟩
    change capSectorSpatialArg (a • (u:Pt))∈Icc (-theta/2) (theta/2)
    rw [capSectorSpatialArg_pos_smul a ha.1]
    exact hu.2
  · rintro ⟨⟨hp,harg⟩,hne⟩
    have H : p∈Ioo (0:ℝ) 1 • (Subtype.val '' unitCap (EuclideanSpace.single 0 1) c) := by
      rw [unitCap_cone]
      exact ⟨hp,hne⟩
    obtain ⟨a,ha,v,⟨u,hu,rfl⟩,rfl⟩ := H
    refine ⟨a,ha,(u:Pt),⟨u,⟨hu,?_⟩,rfl⟩,rfl⟩
    change capSectorSpatialArg (a • (u:Pt))∈Icc (-theta/2) (theta/2) at harg
    change capSectorSpatialArg (u:Pt)∈Icc (-theta/2) (theta/2)
    rwa [capSectorSpatialArg_pos_smul a ha.1] at harg

theorem capSectorBody_coordinates (c : ℝ) (hc : 0<c) (hc1 : c≤1) (theta : ℝ) :
    capSectorBody c theta=triplePoint '' capSectorSolid 0 1 (coneSection c) theta := by
  have he : unitCone (EuclideanSpace.single 0 1) c=axialCapBody c := by
    ext p
    simp [unitCone,axialCapBody,EuclideanSpace.inner_single_right]
  unfold capSectorBody
  rw [he,axialCapBody_coordinates c hc hc1]
  ext p
  constructor
  · rintro ⟨⟨q,hq,rfl⟩,harg⟩
    refine ⟨q,⟨hq.1,hq.2,?_⟩,rfl⟩
    exact harg
  · rintro ⟨q,⟨hz,hq,harg⟩,rfl⟩
    exact ⟨⟨q,⟨hz,hq⟩,rfl⟩,harg⟩

theorem capSectorUnit_area_small (c : ℝ) (hc : 0<c) (hc1 : c≤1)
    (theta : ℝ) (ht0 : 0≤theta) (ht2 : theta<2*Real.pi) :
    solidAngle (capSectorUnit c theta)=ENNReal.ofReal ((1-c)*theta) := by
  rw [solidAngle,(volume:Measure Pt).toSphere_apply' (capSectorUnit_measurable c theta),
    capSector_cone,measure_diff_null (measure_union_null (measure_singleton 0)
      (Measure.addHaar_sphere volume (0:Pt) 1))]
  have hd : Module.finrank ℝ Pt=3 := by simp [Pt]
  rw [hd,capSectorBody_coordinates c hc hc1 theta,triplePoint_volume_image,
    capSectorSolid_cone_volume c hc hc1 theta ht0 ht2]
  norm_num only [Nat.cast_ofNat]
  rw [show (3:ℝ≥0∞)=ENNReal.ofReal 3 by norm_num,
    ←ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤3)]
  congr 1
  ring

theorem capSectorUnit_full (c : ℝ) :
    capSectorUnit c (2*Real.pi)=unitCap (EuclideanSpace.single 0 1) c := by
  ext p
  constructor
  · exact fun h=>h.1
  · intro hp
    refine ⟨hp,?_⟩
    have H := Complex.arg_mem_Ioc (⟨(p:Pt) 1,(p:Pt) 2⟩ : ℂ)
    change -(2*Real.pi)/2≤Complex.arg _ ∧ Complex.arg _≤(2*Real.pi)/2
    constructor <;> linarith [H.1,H.2]

theorem capSectorUnit_real_area (c : ℝ) (hc : 0<c) (hc1 : c≤1)
    (theta : ℝ) (ht0 : 0≤theta) (ht2 : theta≤2*Real.pi) :
    solidAngle.real (capSectorUnit c theta)=(1-c)*theta := by
  rcases ht2.eq_or_lt with ht|ht
  · rw [ht,capSectorUnit_full,unitCap_real_area _ (by simp) c hc hc1]
    ring
  · rw [Measure.real,capSectorUnit_area_small c hc hc1 theta ht0 ht,
      ENNReal.toReal_ofReal (mul_nonneg (sub_nonneg.mpr hc1) ht0)]

#print axioms capSectorSpatialArg_pos_smul
#print axioms capSector_cone
#print axioms capSectorUnit_area_small
#print axioms capSectorUnit_full
#print axioms capSectorUnit_real_area
end Erdos1084.PaperBCompletion
