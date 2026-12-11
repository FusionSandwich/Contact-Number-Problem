import PaperBCompletion.ActualShortGraph
import Chain3D.PaperBLensEvaluation
import Mathlib.Data.Finset.Card

/-! Actual contact-star R-cap nullities. No facial, exposure or area premise. -/
namespace Erdos1084.PaperBCompletion
open Erdos1084.Chain3D Erdos1084.Chain3D.PaperB Set MeasureTheory Classical
open scoped RealInnerProductSpace
noncomputable section

def actualRCap {X : Finset Pt} {o : Pt} (u : ContactStarVertex X o) : Set UnitDirections :=
  unitCap (contactStarRay u) (Real.sqrt (2/3))

theorem direction_norm (p : UnitDirections) : ‖(p : Pt)‖ = 1 := by
  simpa only [Metric.mem_sphere,dist_zero_right] using p.property

theorem solidAngle_direction_singleton_zero (p : UnitDirections) :
    solidAngle ({p} : Set UnitDirections) = 0 := by
  apply measure_mono_null (t := unitCap (p : Pt) 1)
  · intro q hq
    have he : q = p := Set.mem_singleton_iff.mp hq
    subst q
    change (1 : ℝ) ≤ ⟪(p : Pt),(p : Pt)⟫
    rw [real_inner_self_eq_norm_sq,direction_norm]
    norm_num
  · rw [unitCap_solidAngle _ (direction_norm p) 1 (by norm_num) (by norm_num)]
    norm_num

theorem solidAngle_subsingleton_zero (S : Set UnitDirections) (hS : S.Subsingleton) :
    solidAngle S = 0 := by
  by_cases he : S.Nonempty
  · obtain ⟨p,hp⟩ := he
    exact measure_mono_null (fun q hq => Set.mem_singleton_iff.mpr (hS hq hp))
      (solidAngle_direction_singleton_zero p)
  · rw [Set.not_nonempty_iff_eq_empty.mp he,measure_empty]

theorem actual_R_triple_subsingleton {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (u v w : ContactStarVertex X o)
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    (actualRCap u ∩ actualRCap v ∩ actualRCap w).Subsingleton := by
  intro p hp q hq
  apply Subtype.ext
  have point (p : UnitDirections) (hp : p ∈ actualRCap u ∩ actualRCap v ∩ actualRCap w) :
      (p : Pt) = (3*Real.sqrt (2/3))⁻¹ •
        (contactStarRay u+contactStarRay v+contactStarRay w) := by
    apply triple_R_cap_forces_point _ _ _ _
      (contactStarRay_norm u) (contactStarRay_norm v) (contactStarRay_norm w) (direction_norm p)
      (contactStarRay_inner_le_half hX u v huv)
      (contactStarRay_inner_le_half hX u w huw)
      (contactStarRay_inner_le_half hX v w hvw)
    · rw [real_inner_comm]; exact hp.1.1
    · rw [real_inner_comm]; exact hp.1.2
    · rw [real_inner_comm]; exact hp.2
  exact (point p hp).trans (point q hq).symm

theorem actual_R_triple_null {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (u v w : ContactStarVertex X o)
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    solidAngle (actualRCap u ∩ actualRCap v ∩ actualRCap w) = 0 :=
  solidAngle_subsingleton_zero _ (actual_R_triple_subsingleton hX u v w huv huw hvw)

theorem unit_R_lens_forces_point (u v : Pt) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (huv : ⟪u,v⟫ ≤ (1/3 : ℝ)) (p : UnitDirections)
    (hp : p ∈ unitLens u v (Real.sqrt (2/3))) :
    (p : Pt) = (2*Real.sqrt (2/3))⁻¹ • (u+v) := by
  let g : ℝ := Real.sqrt (2/3)
  have hg : g^2 = (2/3 : ℝ) := Real.sq_sqrt (by norm_num)
  have hg0 : 0 < g := Real.sqrt_pos.2 (by norm_num)
  have hnp := direction_norm p
  have hn := norm_add_sq_real u v
  rw [hu,hv] at hn
  have hi : 2*g ≤ ⟪u+v,(p : Pt)⟫ := by
    rw [inner_add_left]
    have h1 : g ≤ ⟪u,(p : Pt)⟫ := by simpa only [g,unitCap,Set.mem_setOf_eq,real_inner_comm] using hp.1
    have h2 : g ≤ ⟪v,(p : Pt)⟫ := by simpa only [g,unitCap,Set.mem_setOf_eq,real_inner_comm] using hp.2
    linarith
  have hs := norm_sub_sq_real (u+v) ((2*g) • (p : Pt))
  simp only [norm_smul,Real.norm_eq_abs,abs_of_pos (show 0 < 2*g by positivity),
    hnp,mul_one,real_inner_smul_right] at hs
  have hprod := mul_nonneg (show 0 ≤ 4*g by positivity) (sub_nonneg.mpr hi)
  have hz : ‖u+v-(2*g) • (p : Pt)‖ = 0 := by
    nlinarith [norm_nonneg (u+v-(2*g) • (p : Pt))]
  have he := sub_eq_zero.mp (norm_eq_zero.mp hz)
  have h := congrArg (fun q : Pt => (2*g)⁻¹ • q) he
  simpa only [smul_smul,inv_mul_cancel₀ (show 2*g ≠ 0 by positivity),one_smul] using h.symm

theorem unit_R_lens_null_of_inner_le (u v : Pt) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (huv : ⟪u,v⟫ ≤ (1/3 : ℝ)) : solidAngle (unitLens u v (Real.sqrt (2/3))) = 0 := by
  apply solidAngle_subsingleton_zero
  intro p hp q hq
  apply Subtype.ext
  exact (unit_R_lens_forces_point u v hu hv huv p hp).trans
    (unit_R_lens_forces_point u v hu hv huv q hq).symm

theorem actual_R_pair_null_of_not_short {X : Finset Pt} {o : Pt}
    (u v : ContactStarVertex X o) (huv : ¬(contactShortGraph X o).Adj u v) (hne : u ≠ v) :
    solidAngle (actualRCap u ∩ actualRCap v) = 0 := by
  apply unit_R_lens_null_of_inner_le _ _ (contactStarRay_norm u) (contactStarRay_norm v)
  by_contra hh
  exact huv ⟨hne,lt_of_not_ge hh⟩

theorem actual_R_cap_occupancy_ae {X : Finset Pt} {o : Pt} (hX : UnitSeparated X) :
    ∀ᵐ p ∂solidAngle,
      ((Finset.univ : Finset (ContactStarVertex X o)).filter (fun u => p ∈ actualRCap u)).card ≤ 2 := by
  have hall : ∀ᵐ p ∂solidAngle, ∀ u v w : ContactStarVertex X o,
      u ≠ v → u ≠ w → v ≠ w → p ∉ actualRCap u ∩ actualRCap v ∩ actualRCap w := by
    simp only [ae_all_iff]
    intro u v w huv huw hvw
    rw [ae_iff]
    have h0 := actual_R_triple_null hX u v w huv huw hvw
    convert h0 using 2
    ext p
    simp only [not_not,Set.mem_setOf_eq]
  filter_upwards [hall] with p hp
  by_contra hn
  obtain ⟨u,v,w,hu,hv,hw,huv,huw,hvw⟩ := Finset.two_lt_card_iff.mp (lt_of_not_ge hn)
  exact hp u v w huv huw hvw ⟨⟨(Finset.mem_filter.mp hu).2,(Finset.mem_filter.mp hv).2⟩,
    (Finset.mem_filter.mp hw).2⟩

#print axioms solidAngle_direction_singleton_zero
#print axioms actual_R_triple_null
#print axioms unit_R_lens_null_of_inner_le
#print axioms actual_R_cap_occupancy_ae
end
end Erdos1084.PaperBCompletion
