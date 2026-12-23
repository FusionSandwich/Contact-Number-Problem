import Chain3D.PaperBNativeAdmission
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.MeasureTheory.Measure.Real

/-!
# The retained original-cell volume bound

Cells are full Voronoi cells of the original packing. Intersections of distinct
cells have volume zero, rather than being incorrectly declared empty. The final
union uses the retained centres and the original protection labels.
-/

namespace Erdos1084.Chain3D.PaperB

open Set MeasureTheory Classical
open scoped RealInnerProductSpace ENNReal Pointwise

def voronoiCell (X : Finset Pt) (x : Pt) : Set Pt :=
  {p | ∀ y ∈ X, dist p x ≤ dist p y}

theorem voronoiCell_isClosed (X : Finset Pt) (x : Pt) : IsClosed (voronoiCell X x) := by
  simp only [voronoiCell, Set.setOf_forall]
  exact isClosed_iInter (fun y => isClosed_iInter (fun _hy => isClosed_le (by fun_prop) (by fun_prop)))

noncomputable def bisectorPlane (x y : Pt) : AffineSubspace ℝ Pt where
  carrier := {p | ⟪p,y-x⟫ = (‖y‖^2-‖x‖^2)/2}
  smul_vsub_vadd_mem' := by
    intro c p q r hp hq hr
    change ⟪c • (p-q)+r,y-x⟫ = _
    simp only [inner_add_left,real_inner_smul_left,inner_sub_left]
    change ⟪p,y-x⟫ = _ at hp
    change ⟪q,y-x⟫ = _ at hq
    change ⟪r,y-x⟫ = _ at hr
    rw [hp,hq,hr]
    ring

theorem bisectorPlane_proper (x y : Pt) (hxy : x ≠ y) : bisectorPlane x y ≠ ⊤ := by
  intro he
  have hx : x ∈ bisectorPlane x y := he ▸ trivial
  change ⟪x,y-x⟫ = (‖y‖^2-‖x‖^2)/2 at hx
  rw [inner_sub_right,real_inner_self_eq_norm_sq] at hx
  have hn := norm_sub_sq_real y x
  rw [real_inner_comm x y] at hn
  have hp : 0 < ‖y-x‖^2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxy.symm))
  nlinarith

theorem bisectorPlane_volume_zero (x y : Pt) (hxy : x ≠ y) :
    volume (bisectorPlane x y : Set Pt) = 0 := by
  exact Measure.addHaar_affineSubspace volume _ (bisectorPlane_proper x y hxy)

theorem equidistant_mem_bisectorPlane (p x y : Pt) (hd : dist p x = dist p y) :
    p ∈ bisectorPlane x y := by
  change ⟪p,y-x⟫ = (‖y‖^2-‖x‖^2)/2
  rw [inner_sub_right]
  have hx := norm_sub_sq_real p x
  have hy := norm_sub_sq_real p y
  rw [dist_eq_norm,dist_eq_norm] at hd
  have hs := congrArg (fun t : ℝ => t^2) hd
  change ‖p-x‖^2 = ‖p-y‖^2 at hs
  nlinarith

theorem voronoiCell_inter_subset_bisector (X : Finset Pt) (x y : Pt)
    (hx : x ∈ X) (hy : y ∈ X) :
    voronoiCell X x ∩ voronoiCell X y ⊆ (bisectorPlane x y : Set Pt) := by
  intro p hp
  exact equidistant_mem_bisectorPlane p x y (le_antisymm (hp.1 y hy) (hp.2 x hx))

theorem voronoiCell_aedisjoint (X : Finset Pt) (x y : Pt)
    (hx : x ∈ X) (hy : y ∈ X) (hxy : x ≠ y) :
    AEDisjoint volume (voronoiCell X x) (voronoiCell X y) := by
  apply measure_mono_null (voronoiCell_inter_subset_bisector X x y hx hy)
  exact bisectorPlane_volume_zero x y hxy

theorem finite_voronoiCell_union_volume (X C : Finset Pt) (hCX : C ⊆ X) :
    volume (⋃ x ∈ C, voronoiCell X x) = ∑ x ∈ C, volume (voronoiCell X x) := by
  apply measure_biUnion_finset₀
  · intro x hx y hy hxy
    exact voronoiCell_aedisjoint X x y (hCX hx) (hCX hy) hxy
  · intro x _hx
    exact (voronoiCell_isClosed X x).measurableSet.nullMeasurableSet

noncomputable def twicePacking (X : Finset Pt) : Finset Pt := X.image (fun x => (2 : ℝ) • x)

noncomputable def translatedOriginalCell (X : Finset Pt) (x : Pt) : Set Pt :=
  (fun p : Pt => (2 : ℝ) • x+p) '' shellCell (originalClassificationShell X x)

noncomputable def retainedBallUnion (Y : Finset Pt) : Set Pt :=
  ⋃ x ∈ Y, Metric.closedBall ((2 : ℝ) • x) (158731/100000)

theorem translated_origin_cell (X : Finset Pt) (x : Pt) :
    (fun p : Pt => (2 : ℝ) • x+p) '' originVoronoiCell (originalScaledPacking X x) =
      voronoiCell (twicePacking X) ((2 : ℝ) • x) := by
  have he (p y : Pt) : dist ((2 : ℝ) • x+p) ((2 : ℝ) • y) =
      dist p ((2 : ℝ) • (y-x)) := by
    rw [dist_eq_norm,dist_eq_norm,smul_sub]
    congr 1
    abel
  ext p
  constructor
  · rintro ⟨q,hq,rfl⟩ r hr
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hr
    have hd := hq _ (Finset.mem_image.mpr ⟨y,hy,rfl⟩)
    simpa only [he,sub_self,smul_zero,dist_zero_right] using hd
  · intro hp
    refine ⟨p-(2 : ℝ) • x,?_,?_⟩
    swap
    · change (2 : ℝ) • x+(p-(2 : ℝ) • x) = p
      exact (add_comm _ _).trans (sub_add_cancel _ _)
    intro r hr
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hr
    have hd := hp _ (Finset.mem_image.mpr ⟨y,hy,rfl⟩)
    have heq : (2 : ℝ) • x+(p-(2 : ℝ) • x) = p := by abel
    rw [← heq] at hd
    simpa only [he,sub_self,smul_zero,dist_zero_right] using hd

theorem translatedOriginalCell_eq_voronoi (hclass : PublishedNativeShellClassification)
    (hpub : PublishedHalesWeightedBound) (X : Finset Pt) (hX : UnitSeparated X)
    (x : Pt) (hx : x ∈ originalProtected X) :
    translatedOriginalCell X x = voronoiCell (twicePacking X) ((2 : ℝ) • x) := by
  rw [translatedOriginalCell,(original_protected_native_cell hclass hpub X hX x hx).1]
  exact translated_origin_cell X x

theorem translatedOriginalCell_volume (hclass : PublishedNativeShellClassification)
    (hpub : PublishedHalesWeightedBound) (X : Finset Pt) (hX : UnitSeparated X)
    (x : Pt) (hx : x ∈ originalProtected X) :
    volume (translatedOriginalCell X x) = ENNReal.ofReal (4*Real.sqrt 2) := by
  rw [translatedOriginalCell,Set.image_add_left,measure_preimage_add]
  exact nativeShell_cell_volume _ (original_protected_shell_native hclass X hX
    (original_annular_bound_from_published hpub X hX) x hx)

theorem translatedOriginalCell_in_ball (hclass : PublishedNativeShellClassification)
    (hpub : PublishedHalesWeightedBound) (X : Finset Pt) (hX : UnitSeparated X)
    (x : Pt) (hx : x ∈ originalProtected X) :
    translatedOriginalCell X x ⊆ Metric.closedBall ((2 : ℝ) • x) (158731/100000) := by
  rintro _ ⟨p,hp,rfl⟩
  have hb := (original_protected_native_cell hclass hpub X hX x hx).2 hp
  simpa only [Metric.mem_closedBall,dist_self_add_left,dist_zero_right] using hb

theorem twicePacking_injective : Function.Injective (fun x : Pt => (2 : ℝ) • x) := by
  intro x y he
  have h := congrArg (fun p : Pt => (1/2 : ℝ) • p) he
  simpa only [smul_smul,show (1/2 : ℝ)*2 = 1 by norm_num,one_smul] using h

theorem retained_original_cell_union_volume (hclass : PublishedNativeShellClassification)
    (hpub : PublishedHalesWeightedBound) (X Y : Finset Pt) (hX : UnitSeparated X) :
    volume (⋃ x ∈ Y ∩ originalProtected X, translatedOriginalCell X x) =
      ENNReal.ofReal (4*Real.sqrt 2*((Y ∩ originalProtected X).card : ℝ)) := by
  have hm : volume (⋃ x ∈ Y ∩ originalProtected X, translatedOriginalCell X x) =
      ∑ x ∈ Y ∩ originalProtected X, volume (translatedOriginalCell X x) := by
    apply measure_biUnion_finset₀
    · intro x hx y hy hxy
      have hxp := (Finset.mem_inter.mp hx).2
      have hyp := (Finset.mem_inter.mp hy).2
      change AEDisjoint volume (translatedOriginalCell X x) (translatedOriginalCell X y)
      rw [translatedOriginalCell_eq_voronoi hclass hpub X hX x hxp,
        translatedOriginalCell_eq_voronoi hclass hpub X hX y hyp]
      exact voronoiCell_aedisjoint _ _ _
        (Finset.mem_image.mpr ⟨x,((mem_originalProtected X x).mp hxp).1,rfl⟩)
        (Finset.mem_image.mpr ⟨y,((mem_originalProtected X y).mp hyp).1,rfl⟩)
        (fun he => hxy (twicePacking_injective he))
    · intro x hx
      rw [translatedOriginalCell_eq_voronoi hclass hpub X hX x (Finset.mem_inter.mp hx).2]
      exact (voronoiCell_isClosed _ _).measurableSet.nullMeasurableSet
  rw [hm]
  have hs : (∑ x ∈ Y ∩ originalProtected X, volume (translatedOriginalCell X x)) =
      ∑ _x ∈ Y ∩ originalProtected X, ENNReal.ofReal (4*Real.sqrt 2) := by
    apply Finset.sum_congr rfl
    intro x hx
    exact translatedOriginalCell_volume hclass hpub X hX x (Finset.mem_inter.mp hx).2
  rw [hs,Finset.sum_const,nsmul_eq_mul,
    ENNReal.ofReal_mul (show 0 ≤ 4*Real.sqrt 2 by positivity),ENNReal.ofReal_natCast]
  ring

theorem retained_original_cells_in_ball_union (hclass : PublishedNativeShellClassification)
    (hpub : PublishedHalesWeightedBound) (X Y : Finset Pt) (hX : UnitSeparated X) :
    (⋃ x ∈ Y ∩ originalProtected X, translatedOriginalCell X x) ⊆ retainedBallUnion Y := by
  intro p hp
  obtain ⟨x,hx,hp⟩ := Set.mem_iUnion₂.mp hp
  have hball := translatedOriginalCell_in_ball hclass hpub X hX x (Finset.mem_inter.mp hx).2 hp
  exact Set.mem_iUnion₂.mpr ⟨x,(Finset.mem_inter.mp hx).1,hball⟩

theorem retained_ball_union_volume_lower (hclass : PublishedNativeShellClassification)
    (hpub : PublishedHalesWeightedBound) (X Y : Finset Pt) (hX : UnitSeparated X) :
    ENNReal.ofReal (4*Real.sqrt 2*((Y ∩ originalProtected X).card : ℝ)) ≤
      volume (retainedBallUnion Y) := by
  rw [← retained_original_cell_union_volume hclass hpub X Y hX]
  exact measure_mono (retained_original_cells_in_ball_union hclass hpub X Y hX)

theorem retainedBallUnion_isCompact (Y : Finset Pt) : IsCompact (retainedBallUnion Y) := by
  unfold retainedBallUnion
  exact Y.isCompact_biUnion (fun x _hx => isCompact_closedBall _ _)

theorem retained_ball_union_real_volume_lower (hclass : PublishedNativeShellClassification)
    (hpub : PublishedHalesWeightedBound) (X Y : Finset Pt) (hX : UnitSeparated X) :
    4*Real.sqrt 2*((Y ∩ originalProtected X).card : ℝ) ≤ volume.real (retainedBallUnion Y) := by
  have h := ENNReal.toReal_mono (retainedBallUnion_isCompact Y).measure_lt_top.ne
    (retained_ball_union_volume_lower hclass hpub X Y hX)
  simpa only [ENNReal.toReal_ofReal (by positivity : 0 ≤ 4*Real.sqrt 2*((Y ∩ originalProtected X).card : ℝ)),
    Measure.real] using h

/-- The original count, actual deletion and native cells give the complete
retained-volume inequality. No cell-volume or disjointness premise is supplied. -/
theorem exists_original_protected_volume_residual (hclass : PublishedNativeShellClassification)
    (hpub : PublishedHalesWeightedBound) (X : Finset Pt) (hX : UnitSeparated X) :
    ∃ Y : Finset Pt, Y ⊆ X ∧ UnitSeparated Y ∧ ProtectedPeelsTo (originalProtected X) X Y ∧
      deficit Y ≤ deficit X ∧
      (X.card : ℝ)-14*deficit X+deficit Y+originalProtectionReserve X ≤
        ((Y ∩ originalProtected X).card : ℝ) ∧
      4*Real.sqrt 2*max 0 ((X.card : ℝ)-14*deficit X+deficit Y+originalProtectionReserve X) ≤
        volume.real (retainedBallUnion Y) ∧
      ∀ x ∈ Y, 6 ≤ contactDeg Y x ∧ (contactDeg Y x = 6 → x ∈ originalProtected X) := by
  obtain ⟨Y,hYX,hY,hpeel,hD,hcount,_hcard,hterm⟩ :=
    original_protected_residual_from_published hpub X hX
  refine ⟨Y,hYX,hY,hpeel,hD,hcount,?_,hterm⟩
  have hc : max 0 ((X.card : ℝ)-14*deficit X+deficit Y+originalProtectionReserve X) ≤
      ((Y ∩ originalProtected X).card : ℝ) := max_le (Nat.cast_nonneg _) hcount
  exact (mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ 4*Real.sqrt 2)).trans
    (retained_ball_union_real_volume_lower hclass hpub X Y hX)

/-- The same union in the repository's original unit-separated coordinates. -/
noncomputable def unitRetainedBallUnion (Y : Finset Pt) : Set Pt :=
  ⋃ x ∈ Y, Metric.closedBall x (158731/200000)

theorem retainedBallUnion_scale (Y : Finset Pt) :
    retainedBallUnion Y = (2 : ℝ) • unitRetainedBallUnion Y := by
  unfold retainedBallUnion unitRetainedBallUnion
  rw [Set.smul_set_iUnion₂]
  apply Set.iUnion₂_congr
  intro x _hx
  rw [smul_closedBall' (by norm_num : (2 : ℝ) ≠ 0)]
  norm_num

theorem retainedBallUnion_volume_scale (Y : Finset Pt) :
    volume (retainedBallUnion Y) = 8*volume (unitRetainedBallUnion Y) := by
  rw [retainedBallUnion_scale,Measure.addHaar_smul_of_nonneg volume (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num [finrank_euclideanSpace_fin]

theorem retainedBallUnion_real_volume_scale (Y : Finset Pt) :
    volume.real (retainedBallUnion Y) = 8*volume.real (unitRetainedBallUnion Y) := by
  simp only [Measure.real,retainedBallUnion_volume_scale,ENNReal.toReal_mul,ENNReal.toReal_ofNat]

theorem unit_retained_ball_union_real_volume_lower (hclass : PublishedNativeShellClassification)
    (hpub : PublishedHalesWeightedBound) (X Y : Finset Pt) (hX : UnitSeparated X) :
    (Real.sqrt 2/2)*((Y ∩ originalProtected X).card : ℝ) ≤
      volume.real (unitRetainedBallUnion Y) := by
  have h := retained_ball_union_real_volume_lower hclass hpub X Y hX
  rw [retainedBallUnion_real_volume_scale] at h
  linarith

/-- End-to-end retained volume in both scales, with the actual residual and
original labels. The only external mathematical inputs are the two cited
published local theorems. -/
theorem exists_original_protected_volume_residual_both_scales
    (hclass : PublishedNativeShellClassification) (hpub : PublishedHalesWeightedBound)
    (X : Finset Pt) (hX : UnitSeparated X) :
    ∃ Y : Finset Pt, Y ⊆ X ∧ UnitSeparated Y ∧ ProtectedPeelsTo (originalProtected X) X Y ∧
      deficit Y ≤ deficit X ∧
      (X.card : ℝ)-14*deficit X+deficit Y+originalProtectionReserve X ≤
        ((Y ∩ originalProtected X).card : ℝ) ∧
      4*Real.sqrt 2*max 0 ((X.card : ℝ)-14*deficit X+deficit Y+originalProtectionReserve X) ≤
        volume.real (retainedBallUnion Y) ∧
      (Real.sqrt 2/2)*max 0 ((X.card : ℝ)-14*deficit X+deficit Y+originalProtectionReserve X) ≤
        volume.real (unitRetainedBallUnion Y) ∧
      ∀ x ∈ Y, 6 ≤ contactDeg Y x ∧ (contactDeg Y x = 6 → x ∈ originalProtected X) := by
  obtain ⟨Y,hYX,hY,hpeel,hD,hcount,hvol,hterm⟩ :=
    exists_original_protected_volume_residual hclass hpub X hX
  refine ⟨Y,hYX,hY,hpeel,hD,hcount,hvol,?_,hterm⟩
  rw [retainedBallUnion_real_volume_scale] at hvol
  linarith

#print axioms finite_voronoiCell_union_volume
#print axioms retained_ball_union_real_volume_lower
#print axioms exists_original_protected_volume_residual
#print axioms exists_original_protected_volume_residual_both_scales
end Erdos1084.Chain3D.PaperB
