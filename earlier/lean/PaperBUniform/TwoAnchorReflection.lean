import PaperBCompletion.PairAxisIsometry
import PaperBCompletion.ActualDartRegionInjectiveVertexPlanes

/-! Two exact contacts with given, distinct unit anchors have at most two
solutions on the sphere. The second solution is the reflection in the span
of the anchors. This is used for the seventh ray of an almost regular wheel. -/
namespace Erdos1084.PaperBUniform

open Chain3D Chain3D.PaperB PaperBCompletion
open scoped RealInnerProductSpace

local notation "!₂[" a "," b "," c "]" =>
  (Equiv.symm (WithLp.equiv 2 (Fin 3 → ℝ)) ![a,b,c])

theorem exact_two_anchor_reflection (v w h z : Pt)
    (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (hh : ‖h‖ = 1) (hz : ‖z‖ = 1)
    (hp0 : -1 < ⟪v,w⟫) (hp1 : ⟪v,w⟫ < 1)
    (hhv : ⟪h,v⟫ = 1/2) (hhw : ⟪h,w⟫ = 1/2)
    (hzv : ⟪z,v⟫ = 1/2) (hzw : ⟪z,w⟫ = 1/2) :
    z = h ∨ z = (1 + ⟪v,w⟫)⁻¹ • (v+w) - h := by
  let p := ⟪v,w⟫
  let s := Real.sqrt (1-p^2)
  have hs0 : 0 < 1-p^2 := by
    have H := mul_pos (show 0 < 1-p by linarith [hp1]) (show 0 < 1+p by linarith [hp0])
    nlinarith only [H]
  have hs : 0 < s := Real.sqrt_pos.mpr hs0
  have hs2 : s^2 = 1-p^2 := Real.sq_sqrt hs0.le
  obtain ⟨e, ev, ew⟩ := exists_pair_axis_isometry v w hv hw p hp0.le hp1.le rfl
  let v₁ : Pt := EuclideanSpace.single 0 1
  let w₁ : Pt := !₂[p,s,0]
  have ev' : e.symm v = v₁ := by rw [← ev, e.symm_apply_apply]
  have ew' : e.symm w = w₁ := by rw [← ew, e.symm_apply_apply]
  have hc (a : Pt) (hva : ⟪a,v⟫ = 1/2) (hwa : ⟪a,w⟫ = 1/2) :
      e.symm a 0 = 1/2 ∧ s * e.symm a 1 = (1-p)/2 := by
    have H := e.symm.inner_map_map a v
    rw [ev', hva, EuclideanSpace.inner_single_right] at H
    have h0 : e.symm a 0 = 1/2 := by simpa using H
    have J := e.symm.inner_map_map a w
    rw [ew', hwa, rightTransport_inner_coords] at J
    change e.symm a 0 * p + e.symm a 1 * s + e.symm a 2 * 0 = 1/2 at J
    rw [h0] at J
    exact ⟨h0, by linarith only [J]⟩
  have hH := hc h hhv hhw
  have hZ := hc z hzv hzw
  have h1 : e.symm z 1 = e.symm h 1 := by
    apply (mul_left_cancel₀ hs.ne')
    rw [hH.2, hZ.2]
  have hnorm (a : Pt) (ha : ‖a‖ = 1) :
      (e.symm a 0)^2 + (e.symm a 1)^2 + (e.symm a 2)^2 = 1 := by
    have H := EuclideanSpace.real_norm_sq_eq (e.symm a)
    rw [LinearIsometryEquiv.norm_map, ha, one_pow] at H
    simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero] at H
    change 1 = (e.symm a 0)^2 + ((e.symm a 1)^2 + (e.symm a 2)^2) at H
    linarith only [H]
  have hsq : (e.symm z 2)^2 = (e.symm h 2)^2 := by
    have H := hnorm h hh
    have J := hnorm z hz
    rw [hH.1] at H
    rw [hZ.1, h1] at J
    linarith only [H,J]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hsame | hopp
  · left
    apply e.symm.injective
    ext i
    fin_cases i
    · exact hZ.1.trans hH.1.symm
    · exact h1
    · exact hsame
  · right
    have hp : 0 < 1+p := by linarith [hp0]
    have hsum : 2 * e.symm h 1 = (1+p)⁻¹ * s := by
      apply (mul_left_cancel₀ hs.ne')
      calc
        _ = 1-p := by nlinarith only [hH.2]
        _ = _ := by
          field_simp [hp.ne']
          nlinarith only [hs2]
    apply eq_sub_iff_add_eq.mpr
    apply e.symm.injective
    rw [map_add, map_smul, map_add, ev', ew']
    change e.symm z + e.symm h = (1+p)⁻¹ • (v₁+w₁)
    ext i
    fin_cases i
    · change e.symm z 0 + e.symm h 0 = (1+p)⁻¹ * (1+p)
      rw [hZ.1, hH.1, inv_mul_cancel₀ hp.ne']
      norm_num
    · change e.symm z 1 + e.symm h 1 = (1+p)⁻¹ * (0+s)
      rw [h1, zero_add, ← hsum]
      ring
    · change e.symm z 2 + e.symm h 2 = (1+p)⁻¹ * (0+0)
      rw [hopp]
      ring

#print axioms exact_two_anchor_reflection
end Erdos1084.PaperBUniform
