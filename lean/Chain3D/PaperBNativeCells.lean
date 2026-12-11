import Chain3D.PaperBGeometry
import PaperBCompletion.PairAxisIsometry

/-!
# Concrete native cells and the original-cell persistence argument

The halfspaces here are those of contacts at distance two. They are not the
Voronoi cells of a pruned contact graph. The coordinate inequalities are exact;
no enumeration of sampled directions or floating point vertices is used.
-/

namespace Erdos1084.Chain3D.PaperB

open scoped RealInnerProductSpace
open Classical
local notation "!₂[" a "," b "," c "]" =>
  (Equiv.symm (WithLp.equiv 2 (Fin 3 → ℝ)) ![a,b,c])

/-- A shell of radius-two centres defines these original bisector halfspaces. -/
def shellCell (S : Finset Pt) : Set Pt := {p | ∀ s ∈ S, ⟪p,s⟫ ≤ 2}

/-- Coordinates adapted to the HCP star; the Euclidean Jacobian is `3*sqrt 2`. -/
noncomputable def hcpPoint (a b c : ℝ) : Pt := !₂[a, b * Real.sqrt 3, c * Real.sqrt 6]

def fccRegion : Set Pt := {p |
  |p 0| + |p 1| ≤ Real.sqrt 2 ∧
  |p 0| + |p 2| ≤ Real.sqrt 2 ∧
  |p 1| + |p 2| ≤ Real.sqrt 2}

def hcpCoordinateRegion : Set (ℝ × ℝ × ℝ) := {q |
  |q.1| ≤ 1 ∧ |q.1| + 3*|q.2.1| ≤ 2 ∧
  |q.1| + q.2.1 + 4*|q.2.2| ≤ 2 ∧ -q.2.1 + 2*|q.2.2| ≤ 1}

theorem three_pair_square_bound (a b c r : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hab : a+b ≤ r) (hac : a+c ≤ r) (hbc : b+c ≤ r) :
    a^2+b^2+c^2 ≤ r^2 := by
  have hr : 0 ≤ r := by linarith
  rcases le_total a b with hab' | hba'
  · rcases le_total a c with hac' | hca'
    · have h := mul_le_mul hac' hab' ha hc
      have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ b+c) hbc 2
      nlinarith
    · have h := mul_le_mul (le_trans hca' hab') hca' hc hb
      have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ a+b) hab 2
      nlinarith
  · rcases le_total b c with hbc' | hcb'
    · have h := mul_le_mul hba' hbc' hb ha
      have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ a+c) hac 2
      nlinarith
    · have h := mul_le_mul hcb' (le_trans hcb' hba') hc hb
      have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ a+b) hab 2
      nlinarith

theorem fccRegion_norm_sq_le_two (p : Pt) (hp : p ∈ fccRegion) : ‖p‖^2 ≤ 2 := by
  have h := three_pair_square_bound |p 0| |p 1| |p 2| (Real.sqrt 2)
    (abs_nonneg _) (abs_nonneg _) (abs_nonneg _) hp.1 hp.2.1 hp.2.2
  rw [sq_abs, sq_abs, sq_abs, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)] at h
  simpa [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ, add_assoc] using h

/-- The HCP bound is a polynomial proof on the entire coordinate body. -/
theorem hcp_coordinate_square_bound (a b c : ℝ)
    (ha : |a| ≤ 1) (hab : |a|+3*|b| ≤ 2)
    (hac : |a|+b+4*|c| ≤ 2) (hbc : -b+2*|c| ≤ 1) :
    a^2+3*b^2+6*c^2 ≤ 2 := by
  let A := |a|
  let C := |c|
  have hA : 0 ≤ A := abs_nonneg _
  have hC : 0 ≤ C := abs_nonneg _
  have hA1 : A ≤ 1 := ha
  have hA2 : A^2 = a^2 := sq_abs _
  have hC2 : C^2 = c^2 := sq_abs _
  have hb1 := le_abs_self b
  have hb2 := neg_abs_le b
  change A + 3*|b| ≤ 2 at hab
  change A + b + 4*C ≤ 2 at hac
  change -b + 2*C ≤ 1 at hbc
  by_cases hcase : -A/3 ≤ b
  · let t := (A+3*b)/2
    have ht0 : 0 ≤ t := by dsimp [t]; linarith
    have ht1 : t ≤ 1 := by dsimp [t]; linarith
    have hct : C ≤ (3-A-t)/6 := by dsimp [t]; linarith
    have hs := pow_le_pow_left₀ hC hct 2
    have h1 := mul_nonneg hA (sub_nonneg.mpr hA1)
    have h2 := mul_nonneg ht0 (sub_nonneg.mpr ht1)
    have h3 := mul_nonneg (sub_nonneg.mpr hA1) (sub_nonneg.mpr ht1)
    have h4 := mul_nonneg hA ht0
    dsimp [t] at hs h2 h3 h4
    nlinarith
  · have hcase' : b ≤ -A/3 := le_of_lt (lt_of_not_ge hcase)
    let t := -3*b
    have htlo : A ≤ t := by dsimp [t]; linarith
    have hthi : t ≤ 2-A := by dsimp [t]; linarith
    have hct : C ≤ (3-t)/6 := by dsimp [t]; linarith
    have hs := pow_le_pow_left₀ hC hct 2
    have h1 := mul_nonneg (sub_nonneg.mpr htlo) (sub_nonneg.mpr hthi)
    have h2 := mul_nonneg (sub_nonneg.mpr hA1) (by linarith : 0 ≤ 3*A+1)
    dsimp [t] at hs h1
    nlinarith

theorem hcpPoint_norm_sq (a b c : ℝ) :
    ‖hcpPoint a b c‖^2 = a^2+3*b^2+6*c^2 := by
  have h3 := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have h6 := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 6)
  simp only [hcpPoint, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ]
  simp
  nlinarith

theorem hcpRegion_norm_sq_le_two (q : ℝ × ℝ × ℝ) (hq : q ∈ hcpCoordinateRegion) :
    ‖hcpPoint q.1 q.2.1 q.2.2‖^2 ≤ 2 := by
  rw [hcpPoint_norm_sq]
  exact hcp_coordinate_square_bound _ _ _ hq.1 hq.2.1 hq.2.2.1 hq.2.2.2

noncomputable def fccCentre (a b c : ℝ) : Pt :=
  Real.sqrt 2 • !₂[a,b,c]

noncomputable def fccShell : Finset Pt := {
  fccCentre 1 1 0, fccCentre 1 (-1) 0, fccCentre (-1) 1 0, fccCentre (-1) (-1) 0,
  fccCentre 1 0 1, fccCentre 1 0 (-1), fccCentre (-1) 0 1, fccCentre (-1) 0 (-1),
  fccCentre 0 1 1, fccCentre 0 1 (-1), fccCentre 0 (-1) 1, fccCentre 0 (-1) (-1)}

noncomputable def hcpShell : Finset Pt := {
  hcpPoint 2 0 0, hcpPoint (-2) 0 0,
  hcpPoint 1 1 0, hcpPoint 1 (-1) 0, hcpPoint (-1) 1 0, hcpPoint (-1) (-1) 0,
  hcpPoint 1 (1/3) (2/3), hcpPoint (-1) (1/3) (2/3), hcpPoint 0 (-2/3) (2/3),
  hcpPoint 1 (1/3) (-2/3), hcpPoint (-1) (1/3) (-2/3), hcpPoint 0 (-2/3) (-2/3)}

theorem inner_fccCentre (p : Pt) (a b c : ℝ) :
    ⟪p,fccCentre a b c⟫ = Real.sqrt 2 * (a*p 0+b*p 1+c*p 2) := by
  simp [fccCentre, PiLp.inner_apply, Fin.sum_univ_succ, mul_add]
  ring

theorem inner_hcpPoint (A B C a b c : ℝ) :
    ⟪hcpPoint A B C,hcpPoint a b c⟫ = A*a+3*B*b+6*C*c := by
  have h3 := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have h6 := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 6)
  simp only [hcpPoint, PiLp.inner_apply, Fin.sum_univ_succ]
  simp
  ring_nf
  rw [h3,h6]
  ring

theorem abs_pair_le_iff (a b r : ℝ) :
    |a|+|b| ≤ r ↔ a+b ≤ r ∧ a-b ≤ r ∧ -a+b ≤ r ∧ -a-b ≤ r := by
  constructor
  · intro h
    have ha := le_abs_self a
    have ha' := neg_le_abs a
    have hb := le_abs_self b
    have hb' := neg_le_abs b
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  · intro h
    rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb <;>
      simp_all only [abs_of_nonneg, abs_of_nonpos] <;>
      linarith [h.1,h.2.1,h.2.2.1,h.2.2.2]

theorem sqrt_two_mul_le_two_iff (z : ℝ) :
    Real.sqrt 2*z ≤ 2 ↔ z ≤ Real.sqrt 2 := by
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have hp := Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 2)
  constructor <;> intro hz <;> nlinarith

theorem fccShell_cell_eq : shellCell fccShell = fccRegion := by
  ext p
  simp only [shellCell, fccShell, Set.mem_setOf_eq,
    Finset.forall_mem_insert, Finset.mem_singleton, forall_eq, inner_fccCentre,
    sqrt_two_mul_le_two_iff, fccRegion, abs_pair_le_iff]
  constructor <;> intro h <;>
    simp_all only [zero_mul, one_mul, neg_mul, zero_add, add_zero, sub_eq_add_neg] <;>
    tauto

theorem hcpShell_cell_iff (a b c : ℝ) :
    hcpPoint a b c ∈ shellCell hcpShell ↔ (a,b,c) ∈ hcpCoordinateRegion := by
  simp only [shellCell, hcpShell, Set.mem_setOf_eq,
    Finset.forall_mem_insert, Finset.mem_singleton, forall_eq, inner_hcpPoint,
    hcpCoordinateRegion]
  constructor
  · intro h
    rcases h with ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12⟩
    have ha : |a| ≤ 1 := abs_le.mpr ⟨by linarith,by linarith⟩
    have hab : |a|+3*|b| ≤ 2 := by
      rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb <;>
        simp_all only [abs_of_nonneg,abs_of_nonpos] <;>
        linarith
    have hac : |a|+b+4*|c| ≤ 2 := by
      rcases le_total 0 a with ha | ha <;> rcases le_total 0 c with hc | hc <;>
        simp_all only [abs_of_nonneg,abs_of_nonpos] <;>
        linarith
    have hbc : -b+2*|c| ≤ 1 := by
      rcases le_total 0 c with hc | hc <;>
        simp_all only [abs_of_nonneg,abs_of_nonpos] <;> linarith
    exact ⟨ha,hab,hac,hbc⟩
  · rintro ⟨ha,hab,hac,hbc⟩
    have ha1 := le_abs_self a
    have ha2 := neg_le_abs a
    have hb1 := le_abs_self b
    have hb2 := neg_le_abs b
    have hc1 := le_abs_self c
    have hc2 := neg_le_abs c
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> norm_num <;> linarith

theorem fccShell_norm_sq (s : Pt) (hs : s ∈ fccShell) : ‖s‖^2 = 4 := by
  have h2 := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  simp only [fccShell, Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with h|h|h|h|h|h|h|h|h|h|h|h <;> rw [h] <;>
    simp only [fccCentre, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ] <;> norm_num [h2]

theorem hcpShell_norm_sq (s : Pt) (hs : s ∈ hcpShell) : ‖s‖^2 = 4 := by
  simp only [hcpShell, Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with h|h|h|h|h|h|h|h|h|h|h|h <;> rw [h,hcpPoint_norm_sq] <;> norm_num

theorem fccShell_cell_norm_sq (p : Pt) (hp : p ∈ shellCell fccShell) : ‖p‖^2 ≤ 2 := by
  exact fccRegion_norm_sq_le_two p (fccShell_cell_eq ▸ hp)

theorem hcpPoint_coordinates (p : Pt) :
    hcpPoint (p 0) (p 1/Real.sqrt 3) (p 2/Real.sqrt 6) = p := by
  have h3 : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have h6 : Real.sqrt 6 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  ext i
  fin_cases i <;> simp [hcpPoint,h3,h6]

theorem hcpShell_cell_norm_sq (p : Pt) (hp : p ∈ shellCell hcpShell) : ‖p‖^2 ≤ 2 := by
  let a := p 0
  let b := p 1/Real.sqrt 3
  let c := p 2/Real.sqrt 6
  have he : hcpPoint a b c = p := hcpPoint_coordinates p
  rw [← he] at hp ⊢
  have hq := (hcpShell_cell_iff a b c).mp hp
  exact hcpRegion_norm_sq_le_two (a,b,c) hq

/-- This actual Voronoi halfspace uses the centre's squared distance. -/
def centreHalfspace (r : Pt) : Set Pt := {p | 2*⟪p,r⟫ ≤ ‖r‖^2}

theorem centreHalfspace_iff_distance (p r : Pt) :
    p ∈ centreHalfspace r ↔ dist p 0 ≤ dist p r := by
  have h := norm_sub_sq_real p r
  simp only [centreHalfspace, Set.mem_setOf_eq, dist_eq_norm, sub_zero]
  constructor
  · intro hp
    nlinarith [norm_nonneg p, norm_nonneg (p-r)]
  · intro hp
    have hs := pow_le_pow_left₀ (norm_nonneg p) hp 2
    nlinarith

/-- A non-shell centre cannot cut a radius-bounded shell cell. -/
theorem shellCell_persists (S : Finset Pt)
    (hS : ∀ s ∈ S, ‖s‖^2 = 4)
    (hbound : ∀ p ∈ shellCell S, ‖p‖^2 ≤ 2)
    (r : Pt) (hr : r ≠ 0) (hsep : ∀ s ∈ S, 2 ≤ dist r s) :
    8 ≤ ‖r‖^2 ∧ shellCell S ⊆ centreHalfspace r := by
  have hrn : 0 < ‖r‖ := norm_pos_iff.mpr hr
  have hr2 : 0 < ‖r‖^2 := sq_pos_of_pos hrn
  have hinner : ∀ s ∈ S, ⟪r,s⟫ ≤ ‖r‖^2/2 := by
    intro s hs
    have hd := hsep s hs
    rw [dist_eq_norm] at hd
    have hn := norm_sub_sq_real r s
    rw [hS s hs] at hn
    have hd2 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hd 2
    nlinarith [hd2]
  have hq : (4/‖r‖^2) • r ∈ shellCell S := by
    intro s hs
    simp only [real_inner_smul_left]
    apply (mul_le_mul_of_nonneg_left (hinner s hs) (by positivity : 0 ≤ 4/‖r‖^2)).trans
    field_simp
    norm_num
  have hqbound := hbound _ hq
  simp only [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 4/‖r‖^2)] at hqbound
  have hqcalc : (4/‖r‖^2 * ‖r‖)^2 = 16/‖r‖^2 := by field_simp; ring
  rw [hqcalc, div_le_iff₀ hr2] at hqbound
  have hfar : 8 ≤ ‖r‖^2 := by linarith
  refine ⟨hfar, ?_⟩
  intro p hp
  have hb := hbound p hp
  have hc := real_inner_le_norm p r
  have hs : (2*‖p‖*‖r‖)^2 ≤ (‖r‖^2)^2 := by
    have hmul := mul_nonneg (sq_nonneg ‖r‖) (sub_nonneg.mpr hb)
    have hmul2 := mul_nonneg (sq_nonneg ‖r‖) (sub_nonneg.mpr hfar)
    nlinarith
  change 2*⟪p,r⟫ ≤ ‖r‖^2
  have hprod : 0 ≤ 2*‖p‖*‖r‖ := by positivity
  have hle : 2*‖p‖*‖r‖ ≤ ‖r‖^2 := by nlinarith [sq_nonneg ‖r‖]
  nlinarith

/-- Deleting neighbours cannot invalidate a cell fixed in the original packing. -/
theorem original_shell_cell_subset_surviving_ball (S : Finset Pt)
    (hbound : ∀ p ∈ shellCell S, ‖p‖^2 ≤ 2) (x : Pt) :
    (fun p => x+p) '' shellCell S ⊆ Metric.closedBall x (158731/100000) := by
  rintro _ ⟨p,hp,rfl⟩
  have h := hbound p hp
  rw [Metric.mem_closedBall, dist_self_add_left]
  nlinarith [norm_nonneg p]

/-- The cell of the origin in an actual finite packing. -/
def originVoronoiCell (X : Finset Pt) : Set Pt :=
  {p | ∀ r ∈ X, dist p 0 ≤ dist p r}

/-- Equality with the full original Voronoi cell, not only an inner-cell bound. -/
theorem shellCell_eq_originVoronoiCell (X S : Finset Pt) (hSX : S ⊆ X)
    (hS : ∀ s ∈ S, ‖s‖^2 = 4)
    (hbound : ∀ p ∈ shellCell S, ‖p‖^2 ≤ 2)
    (hX : ∀ r ∈ X, ∀ s ∈ X, r ≠ s → 2 ≤ dist r s) :
    shellCell S = originVoronoiCell X := by
  ext p
  constructor
  · intro hp r hr
    apply (centreHalfspace_iff_distance p r).mp
    by_cases hr0 : r = 0
    · simp [hr0,centreHalfspace]
    by_cases hrS : r ∈ S
    · have hi := hp r hrS
      change 2*⟪p,r⟫ ≤ ‖r‖^2
      rw [hS r hrS]
      linarith
    · exact (shellCell_persists S hS hbound r hr0
        (fun s hs => hX r hr s (hSX hs) (fun he => hrS (he ▸ hs)))).2 hp
  · intro hp s hs
    have hi := (centreHalfspace_iff_distance p s).mpr (hp s (hSX hs))
    change 2*⟪p,s⟫ ≤ ‖s‖^2 at hi
    rw [hS s hs] at hi
    linarith

/-- Arbitrary orientation, including reflection, is allowed for native recognition. -/
def NativeShell (S : Finset Pt) : Prop :=
  ∃ e : Pt ≃ₗᵢ[ℝ] Pt, S = fccShell.image e ∨ S = hcpShell.image e

theorem shellCell_isometry_iff (S : Finset Pt) (e : Pt ≃ₗᵢ[ℝ] Pt) (p : Pt) :
    e p ∈ shellCell (S.image e) ↔ p ∈ shellCell S := by
  constructor
  · intro h s hs
    have H := h (e s) (Finset.mem_image.mpr ⟨s,hs,rfl⟩)
    simpa only [e.inner_map_map] using H
  · intro h s hs
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hs
    simpa only [e.inner_map_map] using h t ht

theorem nativeShell_norm_sq (S : Finset Pt) (hS : NativeShell S) :
    ∀ s ∈ S, ‖s‖^2 = 4 := by
  obtain ⟨e,he|he⟩ := hS <;> rw [he] <;> intro s hs <;>
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hs <;> rw [e.norm_map]
  · exact fccShell_norm_sq t ht
  · exact hcpShell_norm_sq t ht

theorem nativeShell_cell_norm_sq (S : Finset Pt) (hS : NativeShell S) :
    ∀ p ∈ shellCell S, ‖p‖^2 ≤ 2 := by
  obtain ⟨e,he|he⟩ := hS <;> rw [he] <;> intro p hp
  · have h := (shellCell_isometry_iff fccShell e (e.symm p)).mp (by simpa using hp)
    have hb := fccShell_cell_norm_sq _ h
    simpa using hb
  · have h := (shellCell_isometry_iff hcpShell e (e.symm p)).mp (by simpa using hp)
    have hb := hcpShell_cell_norm_sq _ h
    simpa using hb

theorem native_original_cell (X S : Finset Pt) (hSX : S ⊆ X)
    (hS : NativeShell S) (hX : ∀ r ∈ X, ∀ s ∈ X, r ≠ s → 2 ≤ dist r s) :
    shellCell S = originVoronoiCell X ∧
      shellCell S ⊆ Metric.closedBall 0 (158731/100000) := by
  constructor
  · exact shellCell_eq_originVoronoiCell X S hSX
      (nativeShell_norm_sq S hS) (nativeShell_cell_norm_sq S hS) hX
  · intro p hp
    have hb := nativeShell_cell_norm_sq S hS p hp
    rw [Metric.mem_closedBall,dist_zero_right]
    nlinarith [norm_nonneg p]

#print axioms fccShell_cell_norm_sq
#print axioms hcpShell_cell_norm_sq
#print axioms shellCell_persists
#print axioms native_original_cell
end Erdos1084.Chain3D.PaperB
