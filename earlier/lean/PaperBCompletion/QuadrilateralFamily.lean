import PaperBCompletion.StrictCap
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.LocalExtr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Actual cosine-coordinate quadrilateral families

These are constructions in Euclidean three-space, not abstract Gram matrices.
The signed tips glue triangles on opposite sides of their common diagonal.
The Gram-zero boundary is treated by actual positive-cone geometry.
The full spherical area/derivative/minimum theorem is not asserted here.
-/

namespace Erdos1084.PaperBCompletion

open scoped RealInnerProductSpace
open Set

abbrev QuadPt := EuclideanSpace ℝ (Fin 3)

noncomputable def quadCoord (x y z : ℝ) : QuadPt :=
  x • EuclideanSpace.single 0 1 + y • EuclideanSpace.single 1 1 +
    z • EuclideanSpace.single 2 1

theorem quadCoord_inner (x y z a b c : ℝ) :
    ⟪quadCoord x y z, quadCoord a b c⟫ = x*a+y*b+z*c := by
  simp [quadCoord, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right,
    EuclideanSpace.inner_single_left, PiLp.single_apply, mul_comm]

noncomputable def quadGram (x y z : ℝ) : ℝ :=
  1+2*x*y*z-x^2-y^2-z^2

noncomputable def quadDen (z : ℝ) : ℝ := Real.sqrt (1-z^2)

noncomputable def quadDiagonal (z : ℝ) : QuadPt :=
  quadCoord z (quadDen z) 0

noncomputable def quadTip (x y ε z : ℝ) : QuadPt :=
  quadCoord x ((y-x*z)/quadDen z) (ε*Real.sqrt (quadGram x y z)/quadDen z)

theorem quadDen_pos (z : ℝ) (hz0 : -1 < z) (hz1 : z < 1) : 0 < quadDen z := by
  apply Real.sqrt_pos.2
  have hp : 0 < (1-z)*(1+z) := mul_pos (by linarith) (by linarith)
  nlinarith

theorem quadDen_sq (z : ℝ) (hz0 : -1 < z) (hz1 : z < 1) :
    (quadDen z)^2 = 1-z^2 := by
  apply Real.sq_sqrt
  have hp : 0 < (1-z)*(1+z) := mul_pos (by linarith) (by linarith)
  nlinarith

theorem quadDiagonal_norm (z : ℝ) (hz0 : -1 < z) (hz1 : z < 1) :
    ‖quadDiagonal z‖ = 1 := by
  have hs := quadDen_sq z hz0 hz1
  have hi : ‖quadDiagonal z‖^2 = 1 := by
    rw [← real_inner_self_eq_norm_sq]
    unfold quadDiagonal
    rw [quadCoord_inner]
    nlinarith
  nlinarith [norm_nonneg (quadDiagonal z)]

theorem quadTip_base_inner (x y ε z : ℝ) :
    ⟪quadCoord 1 0 0, quadTip x y ε z⟫ = x := by
  unfold quadTip
  rw [quadCoord_inner]
  ring

theorem quadTip_diagonal_inner (x y ε z : ℝ) (hz0 : -1 < z) (hz1 : z < 1) :
    ⟪quadDiagonal z, quadTip x y ε z⟫ = y := by
  have hn : quadDen z ≠ 0 := ne_of_gt (quadDen_pos z hz0 hz1)
  unfold quadDiagonal quadTip
  rw [quadCoord_inner]
  field_simp
  ring

theorem quadTip_norm (x y ε z : ℝ) (hz0 : -1 < z) (hz1 : z < 1)
    (hG : 0 ≤ quadGram x y z) (hε : ε^2 = 1) :
    ‖quadTip x y ε z‖ = 1 := by
  have hn : quadDen z ≠ 0 := ne_of_gt (quadDen_pos z hz0 hz1)
  have hd := quadDen_sq z hz0 hz1
  have hroot := Real.sq_sqrt hG
  have he : x^2*(quadDen z)^2+(y-x*z)^2+
      (ε*Real.sqrt (quadGram x y z))^2 = (quadDen z)^2 := by
    rw [mul_pow, hε, hroot, hd]
    unfold quadGram
    ring
  have hs : ‖quadTip x y ε z‖^2 = 1 := by
    rw [← real_inner_self_eq_norm_sq]
    unfold quadTip
    rw [quadCoord_inner]
    field_simp
    nlinarith [he]
  nlinarith [norm_nonneg (quadTip x y ε z)]

theorem quad_base_norm : ‖quadCoord 1 0 0‖ = 1 := by
  have hs : ‖quadCoord 1 0 0‖^2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, quadCoord_inner]
    norm_num
  nlinarith [norm_nonneg (quadCoord 1 0 0)]

theorem quad_base_diagonal_distinct (z : ℝ) (_hz0 : -1 < z) (hz1 : z < 1) :
    quadCoord 1 0 0 ≠ quadDiagonal z := by
  intro he
  have hi := congrArg (fun v : QuadPt => ⟪quadCoord 1 0 0,v⟫) he
  unfold quadDiagonal at hi
  simp only [quadCoord_inner] at hi
  nlinarith

theorem continuous_quadGram (x y : ℝ) : Continuous (fun z => quadGram x y z) := by
  unfold quadGram
  exact (((continuous_const.add
    (((continuous_const.mul continuous_const).mul continuous_const).mul continuous_id)).sub
    continuous_const).sub continuous_const).sub (continuous_id.pow 2)

theorem continuous_quadDen : Continuous quadDen := by
  exact (continuous_const.sub (continuous_id.pow 2)).sqrt

theorem continuousOn_quadCoord (S : Set ℝ) (f g h : ℝ → ℝ)
    (hf : ContinuousOn f S) (hg : ContinuousOn g S) (hh : ContinuousOn h S) :
    ContinuousOn (fun z => quadCoord (f z) (g z) (h z)) S := by
  exact ((hf.smul continuousOn_const).add (hg.smul continuousOn_const)).add
    (hh.smul continuousOn_const)

theorem continuousOn_quadTip (S : Set ℝ) (x y ε : ℝ)
    (hS : ∀ z ∈ S, -1 < z ∧ z < 1) :
    ContinuousOn (quadTip x y ε) S := by
  have hn : ∀ z ∈ S, quadDen z ≠ 0 :=
    fun z hz => ne_of_gt (quadDen_pos z (hS z hz).1 (hS z hz).2)
  apply continuousOn_quadCoord S
  · exact continuousOn_const
  · exact (continuousOn_const.sub (continuousOn_const.mul continuousOn_id)).div
      continuous_quadDen.continuousOn hn
  · exact (continuousOn_const.mul (continuous_quadGram x y).continuousOn.sqrt).div
      continuous_quadDen.continuousOn hn

theorem quadCoord_linear (A B x y z a b c : ℝ) :
    A • quadCoord x y z + B • quadCoord a b c =
      quadCoord (A*x+B*a) (A*y+B*b) (A*z+B*c) := by
  simp only [quadCoord, smul_add, add_smul, smul_smul]
  abel

/-- Gram-zero is actual degeneracy: the constructed tip is in the span
of the diagonal endpoints, with explicit coefficients. -/
theorem quadTip_zero_gram_representation (x y ε z : ℝ)
    (hz0 : -1 < z) (hz1 : z < 1) (hG : quadGram x y z = 0) :
    quadTip x y ε z =
      ((x-y*z)/(quadDen z)^2) • quadCoord 1 0 0 +
      ((y-x*z)/(quadDen z)^2) • quadDiagonal z := by
  have hn : quadDen z ≠ 0 := ne_of_gt (quadDen_pos z hz0 hz1)
  have hd := quadDen_sq z hz0 hz1
  have hX : x = (x-y*z)/(quadDen z)^2 + ((y-x*z)/(quadDen z)^2)*z := by
    field_simp [hn]
    rw [hd]
    ring
  have hY : (y-x*z)/quadDen z = ((y-x*z)/(quadDen z)^2)*quadDen z := by
    field_simp [hn] <;> ring
  unfold quadTip quadDiagonal
  rw [quadCoord_linear]
  simp only [mul_one, mul_zero, zero_add, add_zero, hG, Real.sqrt_zero, zero_div]
  rw [← hX, ← hY]

/-- The strict-cap conclusion for a unit point in a genuine positive cone.
The norm-square deficit is derived from actual distinct unit endpoints. -/
theorem unit_positive_pair_strict_cap (a b c u : QuadPt) (A B : ℝ)
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : a ≠ b)
    (hu : ‖u‖ = 1) (hA : 0 < A) (hB : 0 < B)
    (hrep : u = A • a+B • b)
    (hca : (1/3 : ℝ) ≤ ⟪c,a⟫) (hcb : (1/3 : ℝ) ≤ ⟪c,b⟫) :
    (1/3 : ℝ) < ⟪c,u⟫ := by
  have haa : ⟪a,a⟫ = 1 := by rw [real_inner_self_eq_norm_sq, ha]; norm_num
  have hbb : ⟪b,b⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hb]; norm_num
  have hid : ‖A • a+B • b‖^2 = (A+B)^2-A*B*‖a-b‖^2 := by
    simp only [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right,
      inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      haa, hbb]
    rw [real_inner_comm b a]
    ring
  rw [← hrep, hu] at hid
  have hp : 0 < A*B*‖a-b‖^2 :=
    mul_pos (mul_pos hA hB) (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hab)))
  have hsum : 1 < A+B := by nlinarith
  rw [hrep, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  have hma := mul_le_mul_of_nonneg_left hca (le_of_lt hA)
  have hmb := mul_le_mul_of_nonneg_left hcb (le_of_lt hB)
  nlinarith

/-- At Gram-zero, the legal side-cosine box and long diagonal force
positive cone coefficients; the constructed actual tip enters the strict
opposite cap. No favourable endpoint/cap conclusion is assumed. -/
theorem quadTip_zero_gram_strict_cap (x y z : ℝ) (c : QuadPt)
    (hx0 : (1/3 : ℝ) ≤ x) (hx1 : x ≤ 1/2)
    (hy0 : (1/3 : ℝ) ≤ y) (hy1 : y ≤ 1/2)
    (hz0 : -1 < z) (hz1 : z ≤ 1/3) (hG : quadGram x y z = 0)
    (hca : (1/3 : ℝ) ≤ ⟪c,quadCoord 1 0 0⟫)
    (hcb : (1/3 : ℝ) ≤ ⟪c,quadDiagonal z⟫) :
    (1/3 : ℝ) < ⟪c,quadTip x y 1 z⟫ := by
  have hzlt : z < 1 := by linarith
  have hp : 0 < (quadDen z)^2 := sq_pos_of_pos (quadDen_pos z hz0 hzlt)
  have hA : 0 < (x-y*z)/(quadDen z)^2 := by
    apply div_pos _ hp
    have hm := mul_le_mul_of_nonneg_left hz1 (show 0 ≤ y by linarith)
    nlinarith
  have hB : 0 < (y-x*z)/(quadDen z)^2 := by
    apply div_pos _ hp
    have hm := mul_le_mul_of_nonneg_left hz1 (show 0 ≤ x by linarith)
    nlinarith
  exact unit_positive_pair_strict_cap _ _ _ _ _ _ quad_base_norm
    (quadDiagonal_norm z hz0 hzlt) (quad_base_diagonal_distinct z hz0 hzlt)
    (quadTip_norm x y 1 z hz0 hzlt (by rw [hG]) (by norm_num)) hA hB
    (quadTip_zero_gram_representation x y 1 z hz0 hzlt hG) hca hcb

/-- A genuine feasible glued quadrilateral cannot meet either Gram-zero
degeneracy. This derives exclusion from actual side contacts and the other
diagonal, rather than assuming the desired exclusion as a family premise. -/
theorem feasible_quad_grams_pos (x y u v z : ℝ)
    (hx0 : (1/3 : ℝ) ≤ x) (hx1 : x ≤ 1/2)
    (hy0 : (1/3 : ℝ) ≤ y) (hy1 : y ≤ 1/2)
    (hu0 : (1/3 : ℝ) ≤ u) (hu1 : u ≤ 1/2)
    (hv0 : (1/3 : ℝ) ≤ v) (hv1 : v ≤ 1/2)
    (hz0 : -1 < z) (hz1 : z ≤ 1/3)
    (hG : 0 ≤ quadGram x y z) (hH : 0 ≤ quadGram u v z)
    (hop : ⟪quadTip x y 1 z, quadTip u v (-1) z⟫ ≤ (1/3 : ℝ)) :
    0 < quadGram x y z ∧ 0 < quadGram u v z := by
  have hzlt : z < 1 := by linarith
  constructor
  · by_contra hn
    have hzero : quadGram x y z = 0 := le_antisymm (le_of_not_gt hn) hG
    have hca : (1/3 : ℝ) ≤ ⟪quadTip u v (-1) z,quadCoord 1 0 0⟫ := by
      rw [real_inner_comm, quadTip_base_inner]
      exact hu0
    have hcb : (1/3 : ℝ) ≤ ⟪quadTip u v (-1) z,quadDiagonal z⟫ := by
      rw [real_inner_comm, quadTip_diagonal_inner u v (-1) z hz0 hzlt]
      exact hv0
    have hs := quadTip_zero_gram_strict_cap x y z (quadTip u v (-1) z)
      hx0 hx1 hy0 hy1 hz0 hz1 hzero hca hcb
    rw [real_inner_comm] at hs
    exact (not_lt_of_ge hop) hs
  · by_contra hn
    have hzero : quadGram u v z = 0 := le_antisymm (le_of_not_gt hn) hH
    have hca : (1/3 : ℝ) ≤ ⟪quadTip x y 1 z,quadCoord 1 0 0⟫ := by
      rw [real_inner_comm, quadTip_base_inner]
      exact hx0
    have hcb : (1/3 : ℝ) ≤ ⟪quadTip x y 1 z,quadDiagonal z⟫ := by
      rw [real_inner_comm, quadTip_diagonal_inner x y 1 z hz0 hzlt]
      exact hy0
    have hs := quadTip_zero_gram_strict_cap u v z (quadTip x y 1 z)
      hu0 hu1 hv0 hv1 hz0 hz1 hzero hca hcb
    have he : quadTip u v (-1) z = quadTip u v 1 z := by
      unfold quadTip
      rw [hzero]
      simp
    rw [he] at hop
    exact (not_lt_of_ge hop) hs

/-- The actual signed-coordinate feasible family: both triangular Gram
determinants are nonnegative and the other actual diagonal is long. -/
def quadFeasible (x y u v lo hi : ℝ) : Set ℝ :=
  Icc lo hi ∩ {z | 0 ≤ quadGram x y z ∧ 0 ≤ quadGram u v z ∧
    ⟪quadTip x y 1 z, quadTip u v (-1) z⟫ ≤ (1/3 : ℝ)}

theorem quadFeasible_isCompact (x y u v lo hi : ℝ)
    (hlo : -1 < lo) (hhi : hi < 1) :
    IsCompact (quadFeasible x y u v lo hi) := by
  have hS : ∀ z ∈ Icc lo hi, -1 < z ∧ z < 1 := by
    intro z hz
    exact ⟨lt_of_lt_of_le hlo hz.1, lt_of_le_of_lt hz.2 hhi⟩
  have hdot : ContinuousOn (fun z => ⟪quadTip x y 1 z,quadTip u v (-1) z⟫)
      (Icc lo hi) :=
    (continuousOn_quadTip _ x y 1 hS).inner (continuousOn_quadTip _ u v (-1) hS)
  have hclosedDot : IsClosed (Icc lo hi ∩
      {z | ⟪quadTip x y 1 z,quadTip u v (-1) z⟫ ≤ (1/3 : ℝ)}) :=
    hdot.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hclosedG : IsClosed {z | 0 ≤ quadGram x y z} :=
    isClosed_le continuous_const (continuous_quadGram x y)
  have hclosedH : IsClosed {z | 0 ≤ quadGram u v z} :=
    isClosed_le continuous_const (continuous_quadGram u v)
  have hclosed : IsClosed (quadFeasible x y u v lo hi) := by
    convert (hclosedG.inter hclosedH).inter hclosedDot using 1
    ext z
    simp [quadFeasible, and_assoc, and_left_comm, and_comm]
  exact isCompact_Icc.of_isClosed_subset hclosed (fun _ hz => hz.1)

/-- The explicit half-area formula on the canonical cosine family.
Identifying it with geometric spherical area is a separate theorem. -/
noncomputable def quadTriangleArea (x y z : ℝ) : ℝ :=
  2*Real.arctan (Real.sqrt (quadGram x y z)/(1+x+y+z))

noncomputable def quadFamilyArea (x y u v z : ℝ) : ℝ :=
  quadTriangleArea x y z + quadTriangleArea u v z

theorem continuousOn_quadTriangleArea (S : Set ℝ) (x y : ℝ)
    (hx : (1/3 : ℝ) ≤ x) (hy : (1/3 : ℝ) ≤ y)
    (hS : ∀ z ∈ S, -1 < z) :
    ContinuousOn (quadTriangleArea x y) S := by
  have hden : ContinuousOn (fun z => 1+x+y+z) S :=
    continuousOn_const.add continuousOn_id
  have hn : ∀ z ∈ S, 1+x+y+z ≠ 0 := by
    intro z hz
    have hlow := hS z hz
    have hp : 0 < 1+x+y+z := by linarith
    exact ne_of_gt hp
  have hratio := (continuous_quadGram x y).continuousOn.sqrt.div hden hn
  exact continuousOn_const.mul (Real.continuous_arctan.comp_continuousOn hratio)

/-- Extreme value existence on the actual coordinate family. Neither
compactness nor existence of an area minimizer is an assumed premise. -/
theorem quadFamily_minimum_exists (x y u v lo hi : ℝ)
    (hx : (1/3 : ℝ) ≤ x) (hy : (1/3 : ℝ) ≤ y)
    (hu : (1/3 : ℝ) ≤ u) (hv : (1/3 : ℝ) ≤ v)
    (hlo : -1 < lo) (hhi : hi < 1)
    (hne : (quadFeasible x y u v lo hi).Nonempty) :
    ∃ z ∈ quadFeasible x y u v lo hi,
      IsMinOn (quadFamilyArea x y u v) (quadFeasible x y u v lo hi) z := by
  have hS : ∀ z ∈ quadFeasible x y u v lo hi, -1 < z := by
    intro z hz
    exact lt_of_lt_of_le hlo hz.1.1
  have hc : ContinuousOn (quadFamilyArea x y u v) (quadFeasible x y u v lo hi) :=
    (continuousOn_quadTriangleArea _ x y hx hy hS).add
      (continuousOn_quadTriangleArea _ u v hu hv hS)
  exact (quadFeasible_isCompact x y u v lo hi hlo hhi).exists_isMinOn hne hc

/-- The actual feasible family has an attained area-formula minimum with
both glued triangles nondegenerate. Nondegeneracy at the minimizer is a
conclusion derived from the actual opposite-diagonal cap geometry. -/
theorem quadFamily_nondegenerate_minimum_exists (x y u v lo hi : ℝ)
    (hx0 : (1/3 : ℝ) ≤ x) (hx1 : x ≤ 1/2)
    (hy0 : (1/3 : ℝ) ≤ y) (hy1 : y ≤ 1/2)
    (hu0 : (1/3 : ℝ) ≤ u) (hu1 : u ≤ 1/2)
    (hv0 : (1/3 : ℝ) ≤ v) (hv1 : v ≤ 1/2)
    (hlo : -1 < lo) (hhi : hi ≤ 1/3)
    (hne : (quadFeasible x y u v lo hi).Nonempty) :
    ∃ z ∈ quadFeasible x y u v lo hi,
      IsMinOn (quadFamilyArea x y u v) (quadFeasible x y u v lo hi) z ∧
      0 < quadGram x y z ∧ 0 < quadGram u v z := by
  obtain ⟨z,hz,hmin⟩ := quadFamily_minimum_exists x y u v lo hi
    hx0 hy0 hu0 hv0 hlo (by linarith) hne
  have hp := feasible_quad_grams_pos x y u v z hx0 hx1 hy0 hy1 hu0 hu1 hv0 hv1
    (lt_of_lt_of_le hlo hz.1.1) (le_trans hz.1.2 hhi) hz.2.1 hz.2.2.1 hz.2.2.2
  exact ⟨z,hz,hmin,hp.1,hp.2⟩

#print axioms quadTip_norm
#print axioms quadTip_zero_gram_representation
#print axioms unit_positive_pair_strict_cap
#print axioms quadTip_zero_gram_strict_cap
#print axioms feasible_quad_grams_pos
#print axioms quadFeasible_isCompact
#print axioms quadFamily_minimum_exists
#print axioms quadFamily_nondegenerate_minimum_exists

end Erdos1084.PaperBCompletion
