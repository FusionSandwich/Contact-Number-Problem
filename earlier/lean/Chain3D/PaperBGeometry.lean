import Chain3D.Statement
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Abel

/-!
# Actual spherical-ray geometry for the Paper B short graph

All results use real Euclidean vectors. Positive-cone rays parametrize minor
great-circle arcs and minor triangular regions. No lattice, sampled direction,
or assumed exposure inequality is used. The weaker rational margins 5/8 and
2/3 suffice at the exact physical radius 158731/100000.
-/

namespace Erdos1084.Chain3D.PaperB

open scoped RealInnerProductSpace

noncomputable def rayPoint (q : Pt) : Pt := ‖q‖⁻¹ • q

def minorArc (v w : Pt) : Set Pt :=
  {p | ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 < a+b ∧ p = rayPoint (a • v+b • w)}

theorem separated_unit_inner_le_half (v w : Pt) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (hsep : 1 ≤ dist v w) : ⟪v,w⟫ ≤ 1/2 := by
  rw [dist_eq_norm] at hsep
  have h := norm_sub_sq_real v w
  rw [hv,hw] at h
  nlinarith

/-- The ray separation bound comes from actual original packing contacts. -/
theorem original_contact_directions_inner_le_half (X : Finset Pt) (hX : UnitSeparated X)
    (x u v : Pt) (huX : u ∈ X) (hvX : v ∈ X) (huv : u ≠ v)
    (hu : dist u x = 1) (hv : dist v x = 1) :
    ⟪u-x,v-x⟫ ≤ 1/2 := by
  apply separated_unit_inner_le_half (u-x) (v-x)
  · simpa only [dist_eq_norm] using hu
  · simpa only [dist_eq_norm] using hv
  · simpa only [dist_sub_right] using hX u huX v hvX huv

theorem rayPoint_inner (u q : Pt) : ⟪u,rayPoint q⟫ = ⟪u,q⟫/‖q‖ := by
  simp only [rayPoint, real_inner_smul_right, div_eq_mul_inv]
  ring

theorem rayPoint_self_inner (q : Pt) (hq : 0 < ‖q‖) :
    ⟪q,rayPoint q⟫ = ‖q‖ := by
  rw [rayPoint_inner,real_inner_self_eq_norm_sq]
  field_simp
  <;> ring

theorem short_arc_norm_sq_lower (v w : Pt) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (hvw : (1/3 : ℝ) ≤ ⟪v,w⟫) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (2/3 : ℝ)*(a+b)^2 ≤ ‖a • v+b • w‖^2 := by
  have hn := norm_add_sq_real (a • v) (b • w)
  simp only [norm_smul,Real.norm_eq_abs,abs_of_nonneg ha,abs_of_nonneg hb,
    hv,hw,mul_one,real_inner_smul_left,real_inner_smul_right] at hn
  have hp := mul_nonneg (mul_nonneg ha hb) (sub_nonneg.mpr hvw)
  nlinarith [sq_nonneg (a-b)]

theorem short_arc_norm_lower (v w : Pt) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (hvw : (1/3 : ℝ) ≤ ⟪v,w⟫) (a b : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 0 < a+b) :
    (4/5 : ℝ)*(a+b) < ‖a • v+b • w‖ := by
  have hn := short_arc_norm_sq_lower v w hv hw hvw a b ha hb
  by_contra hf
  have hle : ‖a • v+b • w‖ ≤ (4/5 : ℝ)*(a+b) := le_of_not_gt hf
  have hs := pow_le_pow_left₀ (norm_nonneg (a • v+b • w)) hle 2
  nlinarith [sq_pos_of_pos hab]

/-- Every point of a short arc avoids every nonincident physical alpha-cap. -/
theorem nonincident_arc_clearance (u v w : Pt)
    (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (hvw : (1/3 : ℝ) ≤ ⟪v,w⟫)
    (huv : ⟪u,v⟫ ≤ 1/2) (huw : ⟪u,w⟫ ≤ 1/2)
    (p : Pt) (hp : p ∈ minorArc v w) : ⟪u,p⟫ < 5/8 := by
  obtain ⟨a,b,ha,hb,hab,rfl⟩ := hp
  have hn := short_arc_norm_lower v w hv hw hvw a b ha hb hab
  have hn0 : 0 < ‖a • v+b • w‖ := by linarith
  rw [rayPoint_inner,div_lt_iff₀ hn0]
  simp only [inner_add_right,real_inner_smul_right]
  have h1 := mul_le_mul_of_nonneg_left huv ha
  have h2 := mul_le_mul_of_nonneg_left huw hb
  nlinarith

theorem nonincident_arc_physical_cap_exclusion (u v w : Pt)
    (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (hvw : (1/3 : ℝ) ≤ ⟪v,w⟫)
    (huv : ⟪u,v⟫ ≤ 1/2) (huw : ⟪u,w⟫ ≤ 1/2)
    (p : Pt) (hp : p ∈ minorArc v w) :
    (158731/100000 : ℝ)*⟪u,p⟫ < 1 := by
  have h := nonincident_arc_clearance u v w hv hw hvw huv huw p hp
  linarith

theorem minor_arc_excludes_separated_vertex (u v w : Pt) (hu : ‖u‖ = 1)
    (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (hvw : (1/3 : ℝ) ≤ ⟪v,w⟫)
    (huv : ⟪u,v⟫ ≤ 1/2) (huw : ⟪u,w⟫ ≤ 1/2) : u ∉ minorArc v w := by
  intro hm
  have h := nonincident_arc_clearance u v w hv hw hvw huv huw u hm
  rw [real_inner_self_eq_norm_sq,hu] at h
  norm_num at h

/-- A short arc is covered by its two endpoint caps, with a rational margin. -/
theorem short_arc_endpoint_coverage (v w : Pt) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (hvw : (1/3 : ℝ) ≤ ⟪v,w⟫) (p : Pt) (hp : p ∈ minorArc v w) :
    (4/5 : ℝ) < ⟪v,p⟫ ∨ (4/5 : ℝ) < ⟪w,p⟫ := by
  obtain ⟨a,b,ha,hb,hab,rfl⟩ := hp
  have hn := short_arc_norm_lower v w hv hw hvw a b ha hb hab
  have hn0 : 0 < ‖a • v+b • w‖ := by linarith
  have hi := rayPoint_self_inner (a • v+b • w) hn0
  simp only [inner_add_left,real_inner_smul_left] at hi
  by_contra hf
  push_neg at hf
  have h1 := mul_le_mul_of_nonneg_left hf.1 ha
  have h2 := mul_le_mul_of_nonneg_left hf.2 hb
  nlinarith

/-- Exact coverage at R=acos(sqrt(2/3)), including the threshold edge. -/
theorem short_arc_R_coverage (v w : Pt) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (hvw : (1/3 : ℝ) ≤ ⟪v,w⟫) (p : Pt) (hp : p ∈ minorArc v w) :
    Real.sqrt (2/3) ≤ ⟪v,p⟫ ∨ Real.sqrt (2/3) ≤ ⟪w,p⟫ := by
  obtain ⟨a,b,ha,hb,hab,rfl⟩ := hp
  have hl := short_arc_norm_sq_lower v w hv hw hvw a b ha hb
  have hn := short_arc_norm_lower v w hv hw hvw a b ha hb hab
  have hn0 : 0 < ‖a • v+b • w‖ := by linarith
  have hg := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2/3)
  have he : (Real.sqrt (2/3)*(a+b))^2 = (2/3 : ℝ)*(a+b)^2 := by
    rw [mul_pow,hg]
  have hbnd : Real.sqrt (2/3)*(a+b) ≤ ‖a • v+b • w‖ := by
    have hsquare : (Real.sqrt (2/3)*(a+b))^2 ≤ ‖a • v+b • w‖^2 := by
      rw [he]
      exact hl
    have habs := sq_le_sq.mp hsquare
    simpa only [abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (add_nonneg ha hb)),
      abs_of_nonneg (norm_nonneg _)] using habs
  have hi := rayPoint_self_inner (a • v+b • w) hn0
  simp only [inner_add_left,real_inner_smul_left] at hi
  by_contra hf
  push_neg at hf
  by_cases hap : 0 < a
  · have h1 := mul_lt_mul_of_pos_left hf.1 hap
    have h2 := mul_le_mul_of_nonneg_left (le_of_lt hf.2) hb
    nlinarith
  · have ha0 : a = 0 := by linarith
    have hbp : 0 < b := by linarith
    have h2 := mul_lt_mul_of_pos_left hf.2 hbp
    simp only [ha0,zero_smul,zero_add,zero_mul] at hi hbnd h2
    nlinarith

/-- Nonincident short arcs are disjoint, including endpoints and threshold edges. -/
theorem nonincident_short_arcs_disjoint (v w u z : Pt)
    (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (hu : ‖u‖ = 1) (hz : ‖z‖ = 1)
    (hvw : (1/3 : ℝ) ≤ ⟪v,w⟫) (huz : (1/3 : ℝ) ≤ ⟪u,z⟫)
    (hvu : ⟪v,u⟫ ≤ 1/2) (hvz : ⟪v,z⟫ ≤ 1/2)
    (hwu : ⟪w,u⟫ ≤ 1/2) (hwz : ⟪w,z⟫ ≤ 1/2) :
    Disjoint (minorArc v w) (minorArc u z) := by
  rw [Set.disjoint_left]
  intro p hp hq
  have h1 := nonincident_arc_clearance v u z hu hz huz hvu hvz p hq
  have h2 := nonincident_arc_clearance w u z hu hz huz hwu hwz p hq
  rcases short_arc_endpoint_coverage v w hv hw hvw p hp with h | h <;> linarith

theorem short_triangle_norm_sq_lower (u v w : Pt)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (huv : (1/3 : ℝ) ≤ ⟪u,v⟫) (huw : (1/3 : ℝ) ≤ ⟪u,w⟫)
    (hvw : (1/3 : ℝ) ≤ ⟪v,w⟫)
    (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    (5/9 : ℝ)*(a+b+c)^2 ≤ ‖a • u+b • v+c • w‖^2 := by
  have h1 := norm_add_sq_real (a • u) (b • v)
  have h2 := norm_add_sq_real (a • u+b • v) (c • w)
  simp only [norm_smul,Real.norm_eq_abs,abs_of_nonneg ha,abs_of_nonneg hb,
    abs_of_nonneg hc,hu,hv,hw,mul_one,real_inner_smul_left,real_inner_smul_right,
    inner_add_left] at h1 h2
  have hp1 := mul_nonneg (mul_nonneg ha hb) (sub_nonneg.mpr huv)
  have hp2 := mul_nonneg (mul_nonneg ha hc) (sub_nonneg.mpr huw)
  have hp3 := mul_nonneg (mul_nonneg hb hc) (sub_nonneg.mpr hvw)
  nlinarith [sq_nonneg (a-b),sq_nonneg (a-c),sq_nonneg (b-c)]

/-- Every direction of the minor short triangle lies in an original alpha-cap. -/
theorem short_triangle_coverage (u v w : Pt)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (huv : (1/3 : ℝ) ≤ ⟪u,v⟫) (huw : (1/3 : ℝ) ≤ ⟪u,w⟫)
    (hvw : (1/3 : ℝ) ≤ ⟪v,w⟫)
    (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hs : 0 < a+b+c) :
    let p := rayPoint (a • u+b • v+c • w)
    (2/3 : ℝ) < ⟪u,p⟫ ∨ (2/3 : ℝ) < ⟪v,p⟫ ∨ (2/3 : ℝ) < ⟪w,p⟫ := by
  have hn := short_triangle_norm_sq_lower u v w hu hv hw huv huw hvw a b c ha hb hc
  have hbnd : (2/3 : ℝ)*(a+b+c) < ‖a • u+b • v+c • w‖ := by
    by_contra hf
    have hle := le_of_not_gt hf
    have hsq := pow_le_pow_left₀ (norm_nonneg (a • u+b • v+c • w)) hle 2
    nlinarith [sq_pos_of_pos hs]
  have hn0 : 0 < ‖a • u+b • v+c • w‖ := by linarith
  have hi := rayPoint_self_inner (a • u+b • v+c • w) hn0
  simp only [inner_add_left,real_inner_smul_left] at hi
  dsimp only
  by_contra hf
  push_neg at hf
  have h1 := mul_le_mul_of_nonneg_left hf.1 ha
  have h2 := mul_le_mul_of_nonneg_left hf.2.1 hb
  have h3 := mul_le_mul_of_nonneg_left hf.2.2 hc
  nlinarith

theorem short_triangle_physical_cap_coverage (u v w : Pt)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (huv : (1/3 : ℝ) ≤ ⟪u,v⟫) (huw : (1/3 : ℝ) ≤ ⟪u,w⟫)
    (hvw : (1/3 : ℝ) ≤ ⟪v,w⟫)
    (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hs : 0 < a+b+c) :
    let p := rayPoint (a • u+b • v+c • w)
    1 < (158731/100000 : ℝ)*⟪u,p⟫ ∨
    1 < (158731/100000 : ℝ)*⟪v,p⟫ ∨
    1 < (158731/100000 : ℝ)*⟪w,p⟫ := by
  rcases short_triangle_coverage u v w hu hv hw huv huw hvw a b c ha hb hc hs with h | h | h
  · exact Or.inl (by linarith)
  · exact Or.inr (Or.inl (by linarith))
  · exact Or.inr (Or.inr (by linarith))

/-- A separate legal direction cannot occur anywhere in a minor short triangle. -/
theorem short_triangle_excludes_separated_ray (u v w z : Pt)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (huv : (1/3 : ℝ) ≤ ⟪u,v⟫) (huw : (1/3 : ℝ) ≤ ⟪u,w⟫)
    (hvw : (1/3 : ℝ) ≤ ⟪v,w⟫)
    (huz : ⟪u,z⟫ ≤ 1/2) (hvz : ⟪v,z⟫ ≤ 1/2) (hwz : ⟪w,z⟫ ≤ 1/2)
    (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hs : 0 < a+b+c) :
    rayPoint (a • u+b • v+c • w) ≠ z := by
  intro he
  have ht := short_triangle_coverage u v w hu hv hw huv huw hvw a b c ha hb hc hs
  dsimp only at ht
  rw [he] at ht
  rcases ht with h | h | h <;> linarith

/-- The triple intersection of the closed R-caps has at most one point.
This proves the geometric singleton assertion, not an imported measure formula. -/
theorem triple_R_cap_forces_point (u v w p : Pt)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (hp : ‖p‖ = 1)
    (huv : ⟪u,v⟫ ≤ 1/2) (huw : ⟪u,w⟫ ≤ 1/2) (hvw : ⟪v,w⟫ ≤ 1/2)
    (hpu : Real.sqrt (2/3) ≤ ⟪u,p⟫) (hpv : Real.sqrt (2/3) ≤ ⟪v,p⟫)
    (hpw : Real.sqrt (2/3) ≤ ⟪w,p⟫) :
    p = (3*Real.sqrt (2/3))⁻¹ • (u+v+w) := by
  let g : ℝ := Real.sqrt (2/3)
  have hg : g^2 = (2/3 : ℝ) := Real.sq_sqrt (by norm_num)
  have hgp : 0 < g := Real.sqrt_pos.mpr (by norm_num)
  have hnorm1 := norm_add_sq_real u v
  have hnorm2 := norm_add_sq_real (u+v) w
  simp only [hu,hv,hw,inner_add_left] at hnorm1 hnorm2
  have hsum : 3*g ≤ ⟪u+v+w,p⟫ := by
    simp only [inner_add_left]
    change 3*Real.sqrt (2/3) ≤ ⟪u,p⟫+⟪v,p⟫+⟪w,p⟫
    linarith
  have hns := norm_sub_sq_real (u+v+w) ((3*g) • p)
  simp only [norm_smul,Real.norm_eq_abs,abs_of_pos (show 0 < 3*g by positivity),
    hp,mul_one,real_inner_smul_right] at hns
  have hprod := mul_nonneg (show 0 ≤ 6*g by positivity) (sub_nonneg.mpr hsum)
  have hz : ‖u+v+w-(3*g) • p‖ = 0 := by
    nlinarith [norm_nonneg (u+v+w-(3*g) • p)]
  have he : u+v+w = (3*g) • p := sub_eq_zero.mp (norm_eq_zero.mp hz)
  have hi := congrArg (fun q : Pt => (3*g)⁻¹ • q) he
  have hne : 3*g ≠ 0 := ne_of_gt (by positivity)
  simpa only [smul_smul,inv_mul_cancel₀ hne,one_smul] using hi.symm

theorem triple_R_cap_subsingleton (u v w : Pt)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (huv : ⟪u,v⟫ ≤ 1/2) (huw : ⟪u,w⟫ ≤ 1/2) (hvw : ⟪v,w⟫ ≤ 1/2) :
    Set.Subsingleton {p : Pt | ‖p‖ = 1 ∧ Real.sqrt (2/3) ≤ ⟪u,p⟫ ∧
      Real.sqrt (2/3) ≤ ⟪v,p⟫ ∧ Real.sqrt (2/3) ≤ ⟪w,p⟫} := by
  intro p hp q hq
  have h1 := triple_R_cap_forces_point u v w p hu hv hw hp.1 huv huw hvw hp.2.1 hp.2.2.1 hp.2.2.2
  have h2 := triple_R_cap_forces_point u v w q hu hv hw hq.1 huv huw hvw hq.2.1 hq.2.2.1 hq.2.2.2
  exact h1.trans h2.symm

/-- Strict geodesic cap convexity, derived from actual separation and vectors.
This rules out an upper triangle degeneracy when the opposite diagonal is long. -/
theorem strict_cap_minor_arc (w u v : Pt)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u,v⟫ ≤ 1/2)
    (hwu : (1/3 : ℝ) ≤ ⟪w,u⟫) (hwv : (1/3 : ℝ) ≤ ⟪w,v⟫)
    (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (1/3 : ℝ) < ⟪w,rayPoint (a • u+b • v)⟫ := by
  have hnorm := norm_add_sq_real (a • u) (b • v)
  simp only [norm_smul,Real.norm_eq_abs,abs_of_pos ha,abs_of_pos hb,
    hu,hv,mul_one,real_inner_smul_left,real_inner_smul_right] at hnorm
  have hmul := mul_nonneg (mul_nonneg (le_of_lt ha) (le_of_lt hb)) (sub_nonneg.mpr huv)
  have hn : ‖a • u+b • v‖ < a+b := by
    nlinarith [norm_nonneg (a • u+b • v),mul_pos ha hb]
  have hinner : (a+b)/3 ≤ ⟪w,a • u+b • v⟫ := by
    simp only [inner_add_right,real_inner_smul_right]
    have h1 := mul_le_mul_of_nonneg_left hwu (le_of_lt ha)
    have h2 := mul_le_mul_of_nonneg_left hwv (le_of_lt hb)
    linarith
  have hq : a • u+b • v ≠ 0 := by
    intro hz
    rw [hz,inner_zero_right] at hinner
    linarith
  have hn0 : 0 < ‖a • u+b • v‖ := norm_pos_iff.mpr hq
  rw [rayPoint_inner,lt_div_iff₀ hn0]
  linarith

theorem long_diagonal_excludes_arc_interior (w u v z : Pt)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u,v⟫ ≤ 1/2)
    (hwu : (1/3 : ℝ) ≤ ⟪w,u⟫) (hwv : (1/3 : ℝ) ≤ ⟪w,v⟫)
    (hwz : ⟪w,z⟫ ≤ 1/3) (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    rayPoint (a • u+b • v) ≠ z := by
  intro he
  have h := strict_cap_minor_arc w u v hu hv huv hwu hwv a b ha hb
  rw [he] at h
  linarith

theorem quadrilateral_vertex_hemisphere (u v w z : Pt)
    (hu : ‖u‖ = 1) (hw : ‖w‖ = 1)
    (huv : (1/3 : ℝ) ≤ ⟪u,v⟫) (huz : (1/3 : ℝ) ≤ ⟪u,z⟫) :
    (2/3 : ℝ) ≤ ⟪u,u+v+w+z⟫ := by
  have hn := norm_add_sq_real u w
  rw [hu,hw] at hn
  simp only [inner_add_right,real_inner_self_eq_norm_sq,hu]
  nlinarith [sq_nonneg ‖u+w‖]

/-- One actual centroid works for all four vertices; no frame is chosen. -/
theorem quadrilateral_open_hemisphere (u v w z : Pt)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (hz : ‖z‖ = 1)
    (huv : (1/3 : ℝ) ≤ ⟪u,v⟫) (hvw : (1/3 : ℝ) ≤ ⟪v,w⟫)
    (hwz : (1/3 : ℝ) ≤ ⟪w,z⟫) (hzu : (1/3 : ℝ) ≤ ⟪z,u⟫) :
    0 < ⟪u,u+v+w+z⟫ ∧ 0 < ⟪v,u+v+w+z⟫ ∧
    0 < ⟪w,u+v+w+z⟫ ∧ 0 < ⟪z,u+v+w+z⟫ := by
  have h1 := quadrilateral_vertex_hemisphere u v w z hu hw huv (by rw [real_inner_comm]; exact hzu)
  have h2 := quadrilateral_vertex_hemisphere v w z u hv hz hvw (by rw [real_inner_comm]; exact huv)
  have h3 := quadrilateral_vertex_hemisphere w z u v hw hu hwz (by rw [real_inner_comm]; exact hvw)
  have h4 := quadrilateral_vertex_hemisphere z u v w hz hv hzu (by rw [real_inner_comm]; exact hwz)
  have he2 : v+w+z+u = u+v+w+z := by abel
  have he3 : w+z+u+v = u+v+w+z := by abel
  have he4 : z+u+v+w = u+v+w+z := by abel
  rw [he2] at h2
  rw [he3] at h3
  rw [he4] at h4
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩


#print axioms original_contact_directions_inner_le_half
#print axioms nonincident_short_arcs_disjoint
#print axioms short_arc_R_coverage
#print axioms short_triangle_physical_cap_coverage
#print axioms triple_R_cap_subsingleton
#print axioms long_diagonal_excludes_arc_interior
#print axioms quadrilateral_open_hemisphere

end Erdos1084.Chain3D.PaperB
