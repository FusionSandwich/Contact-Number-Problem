import PaperBUniform.ShortClique
import PaperBUniform.TwoAnchorReflection

/-! A Gram-matrix exclusion for the eight-edge exact-contact graph with one
triangle. The two common-contact reflections bound the noncontact diagonals.
The resulting Gram matrix is positive definite, so its four rays cannot
lie in three dimensions. -/
namespace Erdos1084.PaperBUniform

open Classical BigOperators Chain3D
open scoped RealInnerProductSpace

noncomputable section

private theorem exact_four_ray_quadratic {x y a b c d : ℝ}
    (hx : -(1/4 : ℝ) ≤ x ∧ x ≤ 1/3) (hy : -(1/4 : ℝ) ≤ y ∧ y ≤ 1/3)
    (h : a^2 + b^2 + c^2 + d^2 + a*b + a*c + a*d + 2*x*b*c + 2*y*b*d + c*d = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  let s := x + 1/4
  let t := y + 1/4
  have hs : 0 ≤ s ∧ s ≤ 7/12 := ⟨by dsimp [s]; linarith [hx.1], by dsimp [s]; linarith [hx.2]⟩
  have ht : 0 ≤ t ∧ t ≤ 7/12 := ⟨by dsimp [t]; linarith [hy.1], by dsimp [t]; linarith [hy.2]⟩
  have Hs := mul_le_mul_of_nonneg_right hs.2 hs.1
  have Ht := mul_le_mul_of_nonneg_right ht.2 ht.1
  let p := x - 1/4
  let q := y - 1/4
  have hcost : (p+q)^2/2 + (p-q)^2 ≤ 1/2 := by
    have hst := mul_nonneg hs.1 ht.1
    dsimp [s,t] at hs ht Hs Ht hst
    dsimp [p,q]
    nlinarith only [hs.1,ht.1,Hs,Ht,hst]
  have hres : (1/4 : ℝ) ≤ 3/4 - (p+q)^2/2 - (p-q)^2 := by linarith only [hcost]
  have hform :
      (a+(b+c+d)/2)^2 + (c+d+(p+q)*b)^2/2 + (c-d+2*(p-q)*b)^2/4 +
        (3/4-(p+q)^2/2-(p-q)^2)*b^2 = 0 := by
    calc
      _ = a^2 + b^2 + c^2 + d^2 + a*b + a*c + a*d + 2*x*b*c + 2*y*b*d + c*d := by
        dsimp [p,q]
        ring
      _ = 0 := h
  have hpos := mul_le_mul_of_nonneg_right hres (sq_nonneg b)
  have hb : b = 0 := by
    by_contra hb
    nlinarith only [hform,hpos,sq_pos_of_ne_zero hb,sq_nonneg (a+(b+c+d)/2),
      sq_nonneg (c+d+(p+q)*b),sq_nonneg (c-d+2*(p-q)*b)]
  rw [hb] at hform
  simp only [mul_zero, add_zero, zero_add, zero_pow two_ne_zero] at hform
  have hp0 : c+d=0 := by
    by_contra H
    nlinarith only [hform,sq_pos_of_ne_zero H,sq_nonneg (c-d),sq_nonneg (a+(c+d)/2)]
  have hm0 : c-d=0 := by
    by_contra H
    nlinarith only [hform,sq_pos_of_ne_zero H,sq_nonneg (c+d),sq_nonneg (a+(c+d)/2)]
  have hc : c=0 := by linarith only [hp0,hm0]
  have hd : d=0 := by linarith only [hp0,hm0]
  rw [hc,hd] at h
  have ha : a=0 := by
    have ha2 : a^2=0 := by simpa [hb] using h
    by_contra ha
    exact (sq_pos_of_ne_zero ha).ne' ha2
  exact ⟨ha,hb,hc,hd⟩

/-- An exact contact triangle and a fourth ray contacting its first vertex
cannot have both remaining dots in the stated diagonal interval. -/
theorem no_exact_triangle_with_two_bounded_diagonals (u v w z : Pt)
    (hu : ‖u‖=1) (hv : ‖v‖=1) (hw : ‖w‖=1) (hz : ‖z‖=1)
    (huv : ⟪u,v⟫=1/2) (huw : ⟪u,w⟫=1/2) (huz : ⟪u,z⟫=1/2)
    (hwz : ⟪w,z⟫=1/2)
    (hvw : -(1/4:ℝ) ≤ ⟪v,w⟫ ∧ ⟪v,w⟫ ≤ 1/3)
    (hvz : -(1/4:ℝ) ≤ ⟪v,z⟫ ∧ ⟪v,z⟫ ≤ 1/3) : False := by
  let V : Fin 4 → Pt := ![u,v,w,z]
  have hdiag (x : Pt) (hx : ‖x‖=1) : ⟪x,x⟫ = (1:ℝ) := by
    rw [real_inner_self_eq_norm_sq,hx,one_pow]
  have hvu := (real_inner_comm u v).trans huv
  have hwu := (real_inner_comm u w).trans huw
  have hzu := (real_inner_comm u z).trans huz
  have hzw := (real_inner_comm w z).trans hwz
  have hwv := real_inner_comm v w
  have hzv := real_inner_comm v z
  have hi : LinearIndependent ℝ V := by
    apply Fintype.linearIndependent_iff.mpr
    intro A hA i
    change barycenter A V = 0 at hA
    have H : (∑ j : Fin 4, ∑ k : Fin 4, A j * A k * ⟪V j,V k⟫) = 0 := by
      calc
        _ = ⟪barycenter A V,barycenter A V⟫ := by
          simp_rw [barycenter,sum_inner,inner_sum,real_inner_smul_left,real_inner_smul_right,mul_assoc]
        _ = 0 := by rw [hA,inner_zero_right]
    simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero] at H
    change (A 0*A 0*⟪u,u⟫ + (A 0*A 1*⟪u,v⟫ + (A 0*A 2*⟪u,w⟫ + A 0*A 3*⟪u,z⟫))) +
      ((A 1*A 0*⟪v,u⟫ + (A 1*A 1*⟪v,v⟫ + (A 1*A 2*⟪v,w⟫ + A 1*A 3*⟪v,z⟫))) +
      ((A 2*A 0*⟪w,u⟫ + (A 2*A 1*⟪w,v⟫ + (A 2*A 2*⟪w,w⟫ + A 2*A 3*⟪w,z⟫))) +
       (A 3*A 0*⟪z,u⟫ + (A 3*A 1*⟪z,v⟫ + (A 3*A 2*⟪z,w⟫ + A 3*A 3*⟪z,z⟫))))) = 0 at H
    rw [hdiag u hu,hdiag v hv,hdiag w hw,hdiag z hz,huv,huw,huz,hwz,hvu,hwu,hzu,hzw,hwv,hzv] at H
    obtain ⟨h0,h1,h2,h3⟩ := exact_four_ray_quadratic (a := A 0) (b := A 1) (c := A 2) (d := A 3) hvw hvz (by
      linear_combination H)
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact h3
  have hdim := hi.fintype_card_le_finrank
  norm_num [Pt] at hdim

private theorem exact_common_contact_anchor_nonantipodal (v w h : Pt)
    (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (hhv : ⟪h,v⟫ = 1/2) (hhw : ⟪h,w⟫ = 1/2) : -1 < ⟪v,w⟫ := by
  by_contra! H
  have J := norm_add_sq_real v w
  rw [hv,hw] at J
  have hn : ‖v+w‖ = 0 := by
    by_contra hn
    nlinarith only [H,J,sq_pos_of_ne_zero hn]
  have hk : ⟪h,v+w⟫ = 1 := by rw [inner_add_right,hhv,hhw]; norm_num
  rw [norm_eq_zero.mp hn,inner_zero_right] at hk
  norm_num at hk

/-- Two distinct unit anchors with dot strictly less than one have at most
two common exact contacts on the unit sphere. -/
theorem exact_common_contacts_repeat (v w h z k : Pt)
    (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (hh : ‖h‖ = 1) (hz : ‖z‖ = 1) (hk : ‖k‖ = 1)
    (hvw : ⟪v,w⟫ < 1)
    (hhv : ⟪h,v⟫ = 1/2) (hhw : ⟪h,w⟫ = 1/2)
    (hzv : ⟪z,v⟫ = 1/2) (hzw : ⟪z,w⟫ = 1/2)
    (hkv : ⟪k,v⟫ = 1/2) (hkw : ⟪k,w⟫ = 1/2) :
    z = h ∨ k = h ∨ z = k := by
  have hp := exact_common_contact_anchor_nonantipodal v w h hv hw hhv hhw
  rcases exact_two_anchor_reflection v w h z hv hw hh hz hp hvw hhv hhw hzv hzw with he | he
  · exact Or.inl he
  rcases exact_two_anchor_reflection v w h k hv hw hh hk hp hvw hhv hhw hkv hkw with he' | he'
  · exact Or.inr (Or.inl he')
  · exact Or.inr (Or.inr (he.trans he'.symm))

/-- If both diagonals of an exact-contact quadrilateral are nonshort, its
two anchor directions have dot at least `-1/4`. -/
theorem exact_anchor_diagonal_lower (v w h z : Pt)
    (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (hh : ‖h‖ = 1) (hz : ‖z‖ = 1)
    (hvw : ⟪v,w⟫ ≤ 1/3) (hhz : ⟪h,z⟫ ≤ 1/3) (hne : z ≠ h)
    (hhv : ⟪h,v⟫ = 1/2) (hhw : ⟪h,w⟫ = 1/2)
    (hzv : ⟪z,v⟫ = 1/2) (hzw : ⟪z,w⟫ = 1/2) :
    -(1/4 : ℝ) ≤ ⟪v,w⟫ := by
  have hp := exact_common_contact_anchor_nonantipodal v w h hv hw hhv hhw
  have hpos : 0 < 1 + ⟪v,w⟫ := by linarith only [hp]
  have he := (exact_two_anchor_reflection v w h z hv hw hh hz hp
    (hvw.trans_lt (by norm_num)) hhv hhw hzv hzw).resolve_left hne
  have H : (1 + ⟪v,w⟫)⁻¹ - 1 ≤ 1/3 := by
    calc
      _ = ⟪h,z⟫ := by
        rw [he,inner_sub_right,real_inner_smul_right,inner_add_right,hhv,hhw,
          real_inner_self_eq_norm_sq,hh]
        ring
      _ ≤ _ := hhz
  have K : (1 + ⟪v,w⟫)⁻¹ ≤ 4/3 := by linarith only [H]
  have J := mul_le_mul_of_nonneg_right K hpos.le
  rw [inv_mul_cancel₀ hpos.ne'] at J
  linarith only [J]

/-- The surviving labelled eight-edge graph cannot be realized with
exact contacts on its edges and nonshort dots on its nonedges. -/
theorem no_exact_eight_one_triangle_graph (v : Fin 6 → Pt)
    (hunit : ∀ i, ‖v i‖ = 1) (hinj : Function.Injective v)
    (h03 : ⟪v 0,v 3⟫ = 1/2) (h04 : ⟪v 0,v 4⟫ = 1/2)
    (h05 : ⟪v 0,v 5⟫ = 1/2) (h12 : ⟪v 1,v 2⟫ = 1/2)
    (h13 : ⟪v 1,v 3⟫ = 1/2) (h15 : ⟪v 1,v 5⟫ = 1/2)
    (h23 : ⟪v 2,v 3⟫ = 1/2) (h24 : ⟪v 2,v 4⟫ = 1/2)
    (h01 : ⟪v 0,v 1⟫ ≤ 1/3) (h02 : ⟪v 0,v 2⟫ ≤ 1/3)
    (h34 : ⟪v 3,v 4⟫ ≤ 1/3) (h35 : ⟪v 3,v 5⟫ ≤ 1/3) : False := by
  have h30 := (real_inner_comm (v 0) (v 3)).trans h03
  have h31 := (real_inner_comm (v 1) (v 3)).trans h13
  have h32 := (real_inner_comm (v 2) (v 3)).trans h23
  have h01' := exact_anchor_diagonal_lower (v 0) (v 1) (v 3) (v 5)
    (hunit 0) (hunit 1) (hunit 3) (hunit 5) h01 h35
    (hinj.ne (by decide : (5:Fin 6) ≠ 3)) h30 h31
    ((real_inner_comm (v 0) (v 5)).trans h05) ((real_inner_comm (v 1) (v 5)).trans h15)
  have h02' := exact_anchor_diagonal_lower (v 0) (v 2) (v 3) (v 4)
    (hunit 0) (hunit 2) (hunit 3) (hunit 4) h02 h34
    (hinj.ne (by decide : (4:Fin 6) ≠ 3)) h30 h32
    ((real_inner_comm (v 0) (v 4)).trans h04) ((real_inner_comm (v 2) (v 4)).trans h24)
  exact no_exact_triangle_with_two_bounded_diagonals (v 3) (v 0) (v 1) (v 2)
    (hunit 3) (hunit 0) (hunit 1) (hunit 2) h30 h31 h32 h12 ⟨h01',h01⟩ ⟨h02',h02⟩

#print axioms no_exact_triangle_with_two_bounded_diagonals
#print axioms exact_common_contacts_repeat
#print axioms exact_anchor_diagonal_lower
#print axioms no_exact_eight_one_triangle_graph

end
end Erdos1084.PaperBUniform
