import Chain3D.PaperBCellUnion

/-!
# Actual Voronoi pieces and continuous radial inequalities

These results start the perimeter calculation on an actual finite union of
balls. They do not replace the remaining surface-measure and spherical-face
arguments by an assumed perimeter certificate. `outsideDirections` means
outside every open ball; no pointwise equality with the union boundary is
asserted at multiple-sphere singularities.
-/

namespace Erdos1084.Chain3D.PaperB

open Set MeasureTheory Classical
open scoped RealInnerProductSpace

/- Mathlib 4.14 compatibility: express metric ball closedness directly. -/
theorem paperB_closedBall_isClosed (x : Pt) (r : ℝ) : IsClosed (Metric.closedBall x r) := by
  exact isClosed_le (continuous_id.dist continuous_const) continuous_const

noncomputable def ballUnion (X : Finset Pt) (r : ℝ) : Set Pt := ⋃ x ∈ X, Metric.closedBall x r

noncomputable def clippedVoronoiCell (X : Finset Pt) (x : Pt) (r : ℝ) : Set Pt :=
  voronoiCell X x ∩ Metric.closedBall x r

theorem ballUnion_eq_clipped_cells (X : Finset Pt) (r : ℝ) :
    ballUnion X r = ⋃ x ∈ X, clippedVoronoiCell X x r := by
  ext p
  constructor
  · intro hp
    obtain ⟨y,hy,hyp⟩ := Set.mem_iUnion₂.mp hp
    obtain ⟨x,hx,hmin⟩ := X.exists_min_image (fun x => dist p x) ⟨y,hy⟩
    exact Set.mem_iUnion₂.mpr ⟨x,hx,hmin,(hmin y hy).trans hyp⟩
  · intro hp
    obtain ⟨x,hx,hp⟩ := Set.mem_iUnion₂.mp hp
    exact Set.mem_iUnion₂.mpr ⟨x,hx,hp.2⟩

theorem clippedVoronoiCell_aedisjoint (X : Finset Pt) (x y : Pt) (r : ℝ)
    (hx : x ∈ X) (hy : y ∈ X) (hxy : x ≠ y) :
    AEDisjoint volume (clippedVoronoiCell X x r) (clippedVoronoiCell X y r) := by
  exact (voronoiCell_aedisjoint X x y hx hy hxy).mono inter_subset_left inter_subset_left

theorem ballUnion_volume_eq_sum_clipped_cells (X : Finset Pt) (r : ℝ) :
    volume (ballUnion X r) = ∑ x ∈ X, volume (clippedVoronoiCell X x r) := by
  rw [ballUnion_eq_clipped_cells]
  apply measure_biUnion_finset₀
  · intro x hx y hy hxy
    exact clippedVoronoiCell_aedisjoint X x y r hx hy hxy
  · intro x _hx
    exact ((voronoiCell_isClosed X x).inter (paperB_closedBall_isClosed _ _)).measurableSet.nullMeasurableSet

/-- Every radial position is tested against every actual original centre. -/
theorem radial_voronoi_iff (X : Finset Pt) (x u : Pt) (t : ℝ) :
    x+t • u ∈ voronoiCell X x ↔
      ∀ y ∈ X, 2*t*⟪u,y-x⟫ ≤ ‖y-x‖^2 := by
  have he (y : Pt) : dist (x+t • u) y = dist (t • u) (y-x) := by
    rw [dist_eq_norm,dist_eq_norm]
    congr 1
    abel
  constructor
  · intro hp y hy
    have hd : t • u ∈ centreHalfspace (y-x) :=
      (centreHalfspace_iff_distance _ _).mpr (by
        simpa only [he,sub_self,dist_zero_right] using hp y hy)
    simpa only [centreHalfspace,Set.mem_setOf_eq,real_inner_smul_left,mul_assoc] using hd
  · intro hp y hy
    have hd : t • u ∈ centreHalfspace (y-x) := by
      simpa only [centreHalfspace,Set.mem_setOf_eq,real_inner_smul_left,mul_assoc] using hp y hy
    have h := (centreHalfspace_iff_distance _ _).mp hd
    simpa only [he,sub_self,dist_zero_right] using h

def outsideDirections (X : Finset Pt) (x : Pt) (r : ℝ) : Set Pt :=
  {u | ‖u‖ = 1 ∧ ∀ y ∈ X, r ≤ dist (x+r • u) y}

theorem outsideDirections_iff_voronoi (X : Finset Pt) (x u : Pt) (r : ℝ) (hr : 0 ≤ r) :
    u ∈ outsideDirections X x r ↔ ‖u‖ = 1 ∧ x+r • u ∈ voronoiCell X x := by
  have he (hu : ‖u‖ = 1) : dist (x+r • u) x = r := by
    simp only [dist_self_add_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg hr,hu,mul_one]
  constructor
  · rintro ⟨hu,hp⟩
    exact ⟨hu,fun y hy => by simpa only [he hu] using hp y hy⟩
  · rintro ⟨hu,hp⟩
    exact ⟨hu,fun y hy => by simpa only [he hu] using hp y hy⟩

theorem outsideDirections_radial_iff (X : Finset Pt) (x u : Pt) (r : ℝ) (hr : 0 ≤ r) :
    u ∈ outsideDirections X x r ↔
      ‖u‖ = 1 ∧ ∀ y ∈ X, 2*r*⟪u,y-x⟫ ≤ ‖y-x‖^2 := by
  rw [outsideDirections_iff_voronoi X x u r hr,radial_voronoi_iff]

/-- Dropping all genuine noncontact occlusion only enlarges the direction set. -/
theorem outsideDirections_contact_cap_bound (X : Finset Pt) (x u : Pt) (r : ℝ) (hr : 0 ≤ r)
    (hu : u ∈ outsideDirections (twicePacking X) ((2 : ℝ) • x) r) :
    ‖u‖ = 1 ∧ ∀ y ∈ contactNeighbors X x, r*⟪u,y-x⟫ ≤ 1 := by
  obtain ⟨hun,hall⟩ := (outsideDirections_radial_iff _ _ _ _ hr).mp hu
  refine ⟨hun,?_⟩
  intro y hy
  have hd := (Finset.mem_filter.mp hy).2
  have h := hall _ (Finset.mem_image.mpr ⟨y,(Finset.mem_filter.mp hy).1,rfl⟩)
  have hn : ‖y-x‖ = 1 := by simpa only [dist_eq_norm,norm_sub_rev] using hd
  rw [← smul_sub,real_inner_smul_right,norm_smul,Real.norm_eq_abs,hn] at h
  norm_num only [abs_of_pos (show (0 : ℝ)<2 by norm_num),mul_one] at h
  nlinarith only [h]

/- Exact selected finite-union closedness proof from raw SurfaceTopology.
No Hausdorff/topological boundary stack is imported. -/
theorem ballUnion_isClosed (X : Finset Pt) (r : ℝ) : IsClosed (ballUnion X r) := by
  exact isClosed_biUnion_finset (fun _ _ => paperB_closedBall_isClosed _ _)

#print axioms ballUnion_eq_clipped_cells
#print axioms ballUnion_volume_eq_sum_clipped_cells
#print axioms radial_voronoi_iff
#print axioms outsideDirections_contact_cap_bound
end Erdos1084.Chain3D.PaperB
