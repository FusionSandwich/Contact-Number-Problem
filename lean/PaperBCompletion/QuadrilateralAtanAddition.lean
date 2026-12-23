import PaperBCompletion.QuadrilateralAreaAdditivity

/-!
# Branch-correct arctangent addition for actual triangle phases
-/

namespace Erdos1084.PaperBCompletion

theorem phase_imag_lt_real (Q s : ℝ) (hQ : 0<Q) (hbound : 3*s^2≤Q^2) : s<Q := by
  by_contra hn
  have hs : Q≤s := le_of_not_gt hn
  have hh := mul_nonneg (show 0≤s-Q by linarith) (show 0≤s+Q by linarith)
  nlinarith [sq_pos_of_pos hQ]

theorem phase_real_product_pos (Q1 Q2 s t : ℝ)
    (hQ1 : 0<Q1) (hQ2 : 0<Q2) (ht : 0<t)
    (hsbound : 3*s^2≤Q1^2) (htbound : 3*t^2≤Q2^2) :
    0<Q1*Q2-s*t := by
  have hslt := phase_imag_lt_real Q1 s hQ1 hsbound
  have htlt := phase_imag_lt_real Q2 t hQ2 htbound
  have hp : s*t<Q1*Q2 := lt_trans (mul_lt_mul_of_pos_right hslt ht)
    (mul_lt_mul_of_pos_left htlt hQ1)
  linarith

theorem arctan_phase_pair_add (Q1 Q2 s t : ℝ)
    (hQ1 : 0<Q1) (hQ2 : 0<Q2) (hM : 0<Q1*Q2-s*t) :
    Real.arctan (s/Q1)+Real.arctan (t/Q2) =
      Real.arctan ((s*Q2+t*Q1)/(Q1*Q2-s*t)) := by
  have hb : (s/Q1)*(t/Q2)<1 := by
    rw [div_mul_div_comm]
    exact (div_lt_one (mul_pos hQ1 hQ2)).2 (by linarith)
  rw [Real.arctan_add hb]
  congr 1
  have hd : 1-(s/Q1)*(t/Q2)≠0 := ne_of_gt (sub_pos.mpr hb)
  field_simp [ne_of_gt hQ1,ne_of_gt hQ2,ne_of_gt hM,hd]

/-- Equality of both product phases implies equality of their arctangent
sums on the derived positive-real branch. This is used with the actual
unit-coordinate identities, not as a final area-invariance assumption. -/
theorem product_phases_arctan_sums (Q1 Q2 R1 R2 s t A B p q : ℝ)
    (hQ1 : 0<Q1) (hQ2 : 0<Q2) (hR1 : 0<R1) (hR2 : 0<R2)
    (hM : 0<Q1*Q2-s*t) (hN : 0<R1*R2-A*B) (hp : p≠0)
    (hreal : p*(R1*R2-A*B)=q*(Q1*Q2-s*t))
    (himag : p*(A*R2+B*R1)=q*(s*Q2+t*Q1)) :
    Real.arctan (s/Q1)+Real.arctan (t/Q2) =
      Real.arctan (A/R1)+Real.arctan (B/R2) := by
  rw [arctan_phase_pair_add _ _ _ _ hQ1 hQ2 hM,
    arctan_phase_pair_add _ _ _ _ hR1 hR2 hN]
  congr 1
  apply (div_eq_div_iff (ne_of_gt hM) (ne_of_gt hN)).2
  apply (mul_left_cancel₀ hp)
  calc
    p*((s*Q2+t*Q1)*(R1*R2-A*B)) =
        (s*Q2+t*Q1)*(p*(R1*R2-A*B)) := by ring
    _ = (s*Q2+t*Q1)*(q*(Q1*Q2-s*t)) := by rw [hreal]
    _ = (q*(s*Q2+t*Q1))*(Q1*Q2-s*t) := by ring
    _ = (p*(A*R2+B*R1))*(Q1*Q2-s*t) := by rw [himag]
    _ = p*((A*R2+B*R1)*(Q1*Q2-s*t)) := by ring

#print axioms arctan_phase_pair_add
#print axioms product_phases_arctan_sums

end Erdos1084.PaperBCompletion
