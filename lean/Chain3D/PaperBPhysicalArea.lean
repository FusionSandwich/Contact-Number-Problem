import Chain3D.PaperBPerimeterCaps
import Chain3D.PaperBSolidAngle
import Chain3D.PaperBMeasureRealCompat
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Physical angular normalization from Euclidean volume

The angular measure is the canonical polar measure of the actual Lebesgue
volume, not an arbitrarily rescaled raw Hausdorff measure. Exact sector
volumes fix the normalization used in the finite ball-union growth account.
-/
namespace Erdos1084.Chain3D.PaperB
open Set MeasureTheory Classical
open scoped ENNReal RealInnerProductSpace Pointwise Interval

/- The exact raw polar prefix (UnitDirections through annularSector_volume)
is imported from the root-owned qualified PaperBSolidAngle extraction. -/

def outsideUnitDirections (X : Finset Pt) (x : Pt) (r : ℝ) : Set UnitDirections :=
  {u | ∀ y ∈ X, r ≤ dist (x+r • (u : Pt)) y}

theorem outsideUnitDirections_isClosed (X : Finset Pt) (x : Pt) (r : ℝ) :
    IsClosed (outsideUnitDirections X x r) := by
  have he : outsideUnitDirections X x r =
      ⋂ y ∈ X, {u : UnitDirections | r ≤ dist (x+r • (u : Pt)) y} := by ext u; simp [outsideUnitDirections]
  rw [he]
  exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_le continuous_const (by fun_prop)

theorem outsideUnitDirections_image (X : Finset Pt) (x : Pt) (r : ℝ) :
    Subtype.val '' outsideUnitDirections X x r = outsideDirections X x r := by
  ext u
  constructor
  · rintro ⟨v,hv,rfl⟩
    refine ⟨?_,hv⟩
    simpa only [Metric.mem_sphere,dist_zero_right] using v.property
  · rintro ⟨hu,hv⟩
    exact ⟨⟨u,by simpa only [Metric.mem_sphere,dist_zero_right] using hu⟩,hv,rfl⟩

theorem ballUnion_shell_subset_sectors (X : Finset Pt) (r R : ℝ) (hr : 0 < r) :
    ballUnion X R \ ballUnion X r ⊆ ⋃ x ∈ X,
      (fun z : Pt => x+z) '' annularSector (outsideUnitDirections X x r) r R := by
  intro p hp
  obtain ⟨z,hz,hpz⟩ := mem_iUnion₂.mp hp.1
  obtain ⟨x,hx,hmin⟩ := X.exists_min_image (fun y => dist p y) ⟨z,hz⟩
  let t := dist p x
  have hrt : r < t := by
    by_contra h
    exact hp.2 (mem_iUnion₂.mpr ⟨x,hx,le_of_not_gt h⟩)
  have htR : t ≤ R := (hmin z hz).trans hpz
  have ht : 0 < t := lt_trans hr hrt
  let u : Pt := t⁻¹ • (p-x)
  have hu : ‖u‖ = 1 := by
    dsimp [u]
    rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos ht]
    change t⁻¹*t = 1
    exact inv_mul_cancel₀ ht.ne'
  let v : UnitDirections := ⟨u,by simpa only [Metric.mem_sphere,dist_zero_right] using hu⟩
  have he : x+t • u = p := by
    dsimp [u]
    rw [smul_smul,mul_inv_cancel₀ ht.ne',one_smul]
    abel
  have hcell : x+t • u ∈ voronoiCell X x := by rw [he]; exact hmin
  have hrad := (radial_voronoi_iff X x u t).mp hcell
  have hcellr : x+r • u ∈ voronoiCell X x := by
    apply (radial_voronoi_iff X x u r).mpr
    intro y hy
    by_cases hi : 0 ≤ ⟪u,y-x⟫
    · nlinarith [hrad y hy]
    · have hn : ⟪u,y-x⟫ ≤ 0 := le_of_not_ge hi
      nlinarith [sq_nonneg ‖y-x‖]
  have hv : v ∈ outsideUnitDirections X x r :=
    ((outsideDirections_iff_voronoi X x u r hr.le).mpr ⟨hu,hcellr⟩).2
  exact mem_iUnion₂.mpr ⟨x,hx,⟨t • u,⟨v,hv,t,hrt,htR,rfl⟩,he⟩⟩

theorem ballUnion_shell_volume_upper (X : Finset Pt) (r R : ℝ) (hr : 0 < r) (hrR : r ≤ R) :
    volume (ballUnion X R \ ballUnion X r) ≤
      ENNReal.ofReal ((R^3-r^3)/3)*∑ x ∈ X, solidAngle (outsideUnitDirections X x r) := by
  calc
    _ ≤ volume (⋃ x ∈ X, (fun z : Pt => x+z) ''
        annularSector (outsideUnitDirections X x r) r R) :=
      measure_mono (ballUnion_shell_subset_sectors X r R hr)
    _ ≤ ∑ x ∈ X, volume ((fun z : Pt => x+z) ''
        annularSector (outsideUnitDirections X x r) r R) := measure_biUnion_finset_le _ _
    _ = _ := by
      simp_rw [Set.image_add_left,measure_preimage_add]
      simp_rw [annularSector_volume _ (outsideUnitDirections_isClosed X _ r).measurableSet r R hr hrR]
      rw [Finset.mul_sum]

theorem ballUnion_isCompact (X : Finset Pt) (r : ℝ) : IsCompact (ballUnion X r) := by
  exact X.isCompact_biUnion (fun x _hx => isCompact_closedBall x r)

theorem ballUnion_volume_growth_upper (X : Finset Pt) (r R : ℝ) (hr : 0 < r) (hrR : r ≤ R) :
    volume.real (ballUnion X R)-volume.real (ballUnion X r) ≤
      ((R^3-r^3)/3)*∑ x ∈ X, solidAngle.real (outsideUnitDirections X x r) := by
  have hsub : ballUnion X r ⊆ ballUnion X R := by
    intro p hp
    obtain ⟨x,hx,hp⟩ := mem_iUnion₂.mp hp
    exact mem_iUnion₂.mpr ⟨x,hx,hp.trans hrR⟩
  have hvR : volume (ballUnion X R) ≠ ⊤ := (ballUnion_isCompact X R).measure_lt_top.ne
  have hadd := measureReal_inter_add_sdiff (μ := volume) (s := ballUnion X R)
    (ballUnion_isClosed X r).measurableSet hvR
  rw [Set.inter_eq_right.mpr hsub] at hadd
  have hcoef : 0 ≤ (R^3-r^3)/3 := by
    have hp : r^3 ≤ R^3 := by gcongr
    exact div_nonneg (sub_nonneg.mpr hp) (by norm_num)
  have hsum : (∑ x ∈ X, solidAngle (outsideUnitDirections X x r)).toReal =
      ∑ x ∈ X, solidAngle.real (outsideUnitDirections X x r) := by
    rw [ENNReal.toReal_sum]
    · rfl
    · intro x hx
      exact measure_ne_top _ _
  have hfin : ENNReal.ofReal ((R^3-r^3)/3)*
      (∑ x ∈ X, solidAngle (outsideUnitDirections X x r)) ≠ ⊤ := by
    apply ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    exact ENNReal.sum_ne_top.mpr (fun x _ => measure_ne_top _ _)
  have h := ENNReal.toReal_mono hfin (ballUnion_shell_volume_upper X r R hr hrR)
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hcoef,hsum] at h
  change volume.real (ballUnion X R \ ballUnion X r) ≤ _ at h
  linarith

/-- The classical compact-set Brunn--Minkowski input, stated independently of
packing, cap estimates or perimeter. It is not claimed as an internal theorem. -/
def CompactBrunnMinkowski3 : Prop :=
  ∀ (A B : Set Pt), IsCompact A → IsCompact B → A.Nonempty → B.Nonempty →
  ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a^3 = volume.real A → b^3 = volume.real B →
    (a+b)^3 ≤ volume.real (A+B)

theorem ballUnion_add_closedBall (X : Finset Pt) (r h : ℝ) (hr : 0 ≤ r) (hh : 0 ≤ h) :
    ballUnion X r + Metric.closedBall (0 : Pt) h = ballUnion X (r+h) := by
  unfold ballUnion
  simp_rw [iUnion_add,closedBall_add_closedBall hr hh,add_zero]

theorem closedBall_volume_cube (h : ℝ) (hh : 0 ≤ h) (c : ℝ) (hc : c^3 = 4*Real.pi/3) :
    (c*h)^3 = volume.real (Metric.closedBall (0 : Pt) h) := by
  have hunit := paperB_unit_ball_volume_compat
  rw [EuclideanSpace.volume_ball] at hunit
  norm_num only [Fintype.card_fin,ENNReal.ofReal_one,one_pow,one_mul] at hunit
  rw [Measure.real,EuclideanSpace.volume_closedBall]
  norm_num only [Fintype.card_fin]
  rw [hunit,ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofReal hh,
    ENNReal.toReal_ofReal (by positivity),mul_pow,hc]
  ring

theorem ballUnion_root_expansion_of_compactBM (hBM : CompactBrunnMinkowski3)
    (X : Finset Pt) (hX : X.Nonempty) (r v c : ℝ) (hr : 0 ≤ r)
    (hv : 0 ≤ v) (hc : 0 ≤ c) (hv3 : v^3 = volume.real (ballUnion X r))
    (hc3 : c^3 = 4*Real.pi/3) (h : ℝ) (hh : 0 ≤ h) :
    (v+c*h)^3 ≤ volume.real (ballUnion X (r+h)) := by
  obtain ⟨x,hx⟩ := hX
  have hne : (ballUnion X r).Nonempty :=
    ⟨x,mem_iUnion₂.mpr ⟨x,hx,by simpa only [Metric.mem_closedBall,dist_self] using hr⟩⟩
  have hb : (Metric.closedBall (0 : Pt) h).Nonempty := ⟨0,by simpa using hh⟩
  have H := hBM (ballUnion X r) (Metric.closedBall 0 h)
    (ballUnion_isCompact X r) (isCompact_closedBall 0 h) hne hb
    v (c*h) hv (mul_nonneg hc hh) hv3 (closedBall_volume_cube h hh c hc3)
  rwa [ballUnion_add_closedBall X r h hr hh] at H

/-- The exact limiting step uses only the actual finite growth bound and a
stated volume expansion lower bound. No smooth-boundary or raw-Hausdorff
normalization premise occurs. The supplied lower bound remains explicit. -/
theorem ballUnion_exposure_lower_of_root_expansion (X : Finset Pt) (r v c : ℝ)
    (hr : 0 < r) (hv3 : v^3 = volume.real (ballUnion X r))
    (hexpand : ∀ h : ℝ, 0 < h → (v+c*h)^3 ≤ volume.real (ballUnion X (r+h))) :
    3*v^2*c ≤ r^2*∑ x ∈ X, solidAngle.real (outsideUnitDirections X x r) := by
  let S := ∑ x ∈ X, solidAngle.real (outsideUnitDirections X x r)
  have hineq : ∀ h : ℝ, 0 < h →
      3*v^2*c+3*v*c^2*h+c^3*h^2 ≤ (r^2+r*h+h^2/3)*S := by
    intro h hh
    have hl := hexpand h hh
    have hu := ballUnion_volume_growth_upper X r (r+h) hr (by linarith)
    have hm : (3*v^2*c+3*v*c^2*h+c^3*h^2)*h ≤ (r^2+r*h+h^2/3)*S*h := by
      dsimp [S]
      nlinarith [hv3]
    exact (mul_le_mul_iff_of_pos_right hh).mp hm
  have hL : Continuous (fun h : ℝ => 3*v^2*c+3*v*c^2*h+c^3*h^2) := by fun_prop
  have hR : Continuous (fun h : ℝ => (r^2+r*h+h^2/3)*S) := by fun_prop
  have he : (fun h : ℝ => 3*v^2*c+3*v*c^2*h+c^3*h^2) ≤ᶠ[nhdsWithin 0 (Ioi 0)]
      (fun h => (r^2+r*h+h^2/3)*S) :=
    by
      filter_upwards [self_mem_nhdsWithin] with h hh
      exact hineq h hh
  simpa [S] using le_of_tendsto_of_tendsto hL.continuousAt.continuousWithinAt
    hR.continuousAt.continuousWithinAt he

theorem ballUnion_exposure_lower_of_compactBM (hBM : CompactBrunnMinkowski3)
    (X : Finset Pt) (hX : X.Nonempty) (r v c : ℝ) (hr : 0 < r)
    (hv : 0 ≤ v) (hc : 0 ≤ c) (hv3 : v^3 = volume.real (ballUnion X r))
    (hc3 : c^3 = 4*Real.pi/3) :
    3*v^2*c ≤ r^2*∑ x ∈ X, solidAngle.real (outsideUnitDirections X x r) := by
  apply ballUnion_exposure_lower_of_root_expansion X r v c hr hv3
  intro h hh
  exact ballUnion_root_expansion_of_compactBM hBM X hX r v c hr.le hv hc hv3 hc3 h hh.le


#print axioms ballUnion_volume_growth_upper
#print axioms ballUnion_exposure_lower_of_compactBM
end Erdos1084.Chain3D.PaperB
