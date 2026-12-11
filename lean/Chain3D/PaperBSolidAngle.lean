import Chain3D.PaperBCellUnion
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-! Exact selected polar measure and sector proofs PhysicalArea.
Ball-frontier and raw Hausdorff dependencies are not needed for this angular core. -/
namespace Erdos1084.Chain3D.PaperB
open Set MeasureTheory Classical
open scoped ENNReal RealInnerProductSpace Pointwise Interval

/- Mathlib 4.14 has the general gamma formula, before the later Fin3 alias. -/
theorem paperB_unit_ball_volume_compat :
    volume (Metric.ball (0 : Pt) 1) = ENNReal.ofReal (4*Real.pi/3) := by
  rw [EuclideanSpace.volume_ball]
  norm_num only [Fintype.card_fin,ENNReal.ofReal_one,one_pow,one_mul]
  have hg1 : Real.Gamma (3/2) = (1/2 : ℝ)*Real.sqrt Real.pi := by
    have H := Real.Gamma_add_one (s := (1/2 : ℝ)) (by norm_num)
    norm_num only [show (1/2 : ℝ)+1 = 3/2 by norm_num,Real.Gamma_one_half_eq] at H
    exact H
  have hg2 : Real.Gamma (5/2) = (3/2 : ℝ)*((1/2 : ℝ)*Real.sqrt Real.pi) := by
    have H := Real.Gamma_add_one (s := (3/2 : ℝ)) (by norm_num)
    norm_num only [show (3/2 : ℝ)+1 = 5/2 by norm_num,hg1] at H
    exact H
  rw [hg2]
  congr 1
  have hp : (Real.sqrt Real.pi)^3 = Real.pi*Real.sqrt Real.pi := by
    calc
      _ = (Real.sqrt Real.pi)^2*Real.sqrt Real.pi := by ring
      _ = _ := by rw [Real.sq_sqrt Real.pi_pos.le]
  rw [hp]
  field_simp [ne_of_gt (Real.sqrt_pos.mpr Real.pi_pos)] <;> ring

noncomputable abbrev UnitDirections := Metric.sphere (0 : Pt) 1

noncomputable def solidAngle : Measure UnitDirections := (volume : Measure Pt).toSphere

instance solidAngle_isFiniteMeasure : IsFiniteMeasure solidAngle := by
  dsimp [solidAngle]
  infer_instance

theorem solidAngle_univ : solidAngle Set.univ = ENNReal.ofReal (4*Real.pi) := by
  rw [solidAngle,Measure.toSphere_apply_univ]
  have hd : Module.finrank ℝ Pt = 3 := by simp [Pt]
  rw [hd,paperB_unit_ball_volume_compat]
  simp only [Nat.cast_ofNat,ENNReal.ofReal_one,one_pow,one_mul]
  rw [show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by norm_num,
    ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3)]
  congr 1
  ring

theorem solidAngle_real_univ : solidAngle.real Set.univ = 4*Real.pi := by
  rw [Measure.real,solidAngle_univ,ENNReal.toReal_ofReal (by positivity)]

theorem radialVolume_Ioc (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    Measure.volumeIoiPow 2 (Ioc (⟨a,ha⟩ : Ioi (0 : ℝ)) ⟨b,lt_of_lt_of_le ha hab⟩) =
      ENNReal.ofReal ((b^3-a^3)/3) := by
  rw [Measure.volumeIoiPow,withDensity_apply _ measurableSet_Ioc,
    setLIntegral_subtype measurableSet_Ioi _ (fun x : ℝ => ENNReal.ofReal (x^2)),
    image_subtype_val_Ioc]
  rw [← ofReal_integral_eq_lintegral_ofReal (intervalIntegral.intervalIntegrable_pow 2).1
    (Filter.Eventually.of_forall (fun x => sq_nonneg x)),
    ← intervalIntegral.integral_of_le hab,integral_pow]
  norm_num

def annularSector (D : Set UnitDirections) (a b : ℝ) : Set Pt :=
  {p | ∃ u ∈ D, ∃ t : ℝ, a < t ∧ t ≤ b ∧ p = t • (u : Pt)}

theorem annularSector_polar_image (D : Set UnitDirections) (a b : ℝ)
    (ha : 0 < a) (hab : a ≤ b) :
    annularSector D a b = Subtype.val '' ((homeomorphUnitSphereProd Pt) ⁻¹'
      (D ×ˢ Ioc (⟨a,ha⟩ : Ioi (0 : ℝ)) ⟨b,lt_of_lt_of_le ha hab⟩)) := by
  rw [← Homeomorph.image_symm,Set.image_image]
  ext p
  constructor
  · rintro ⟨u,hu,t,hat,htb,rfl⟩
    refine ⟨(u,⟨t,lt_trans ha hat⟩),⟨hu,hat,htb⟩,?_⟩
    simp
  · rintro ⟨⟨u,t⟩,⟨hu,hat,htb⟩,rfl⟩
    refine ⟨u,hu,t,hat,htb,?_⟩
    simp

theorem annularSector_volume (D : Set UnitDirections) (hD : MeasurableSet D)
    (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    volume (annularSector D a b) = ENNReal.ofReal ((b^3-a^3)/3)*solidAngle D := by
  let T := D ×ˢ Ioc (⟨a,ha⟩ : Ioi (0 : ℝ)) ⟨b,lt_of_lt_of_le ha hab⟩
  have hT : MeasurableSet T := hD.prod measurableSet_Ioc
  have hp := (volume : Measure Pt).measurePreserving_homeomorphUnitSphereProd
  have hd : Module.finrank ℝ Pt = 3 := by simp [Pt]
  rw [hd] at hp
  have he := hp.measure_preimage hT.nullMeasurableSet
  have hsub := MeasurableEmbedding.subtype_coe (measurableSet_singleton (0 : Pt)).compl
  rw [annularSector_polar_image D a b ha hab,← hsub.comap_apply]
  rw [he,Measure.prod_prod,radialVolume_Ioc a b ha hab,mul_comm]
  rfl


#print axioms solidAngle_univ
#print axioms solidAngle_real_univ
#print axioms annularSector_volume
end Erdos1084.Chain3D.PaperB
