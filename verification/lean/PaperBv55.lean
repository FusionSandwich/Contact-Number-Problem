import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Order.LiminfLimsup
import Mathlib.Tactic

/-!
# Contact deficits in finite sphere packings: companion to version 5.5

What is proved here, with no extra axioms:

* `cubic_average`        Lemma 2.6 of the article, for finite weighted samples.
* `K_div_beta_bounds`    6.241165179 < (144π)^(1/3)/1.23 < 6.241165180.
* `flow_constant_bounds` 6.374668297575 < ϱK/1.23 < 6.374668297576, the constant of Theorem 1.3.
* `C_bounds`             5.324442162930 < C < 5.324442162931.
* `ceiling_eq`, `ceiling_bounds`   the value in Proposition 5.1.
* `Gtail_tendsto`, `Gtail_start`   the limit of G, and G > 6.2159 from 11^9 on.
* `start_deficit`        Section 4.4.1: D > 6.240 N^(2/3) for 2 ≤ N ≤ 18.
* `tail_transfer`        Section 4.3.4: from inequality (21) to D ≥ G(N) N^(2/3).
* `assisted_uniform`, `assisted_limit`, `analytical_limit`, `flow_limit`
     Theorem 1.2(i) and the three limits, FROM the stated bounds.

What is NOT proved here: these bounds themselves. They appear as the explicit
hypotheses `AssistedProfile`, `AnalyticalProfile` and `FlowInequality`. Their proofs are
the geometric part of the paper and are not formalized.
-/

open Filter Topology Real

namespace PaperBv55

noncomputable section

/-! ## Packings, contacts, deficit -/

abbrev Pt := EuclideanSpace ℝ (Fin 3)

def UnitSep (X : Finset Pt) : Prop := ∀ x ∈ X, ∀ y ∈ X, x ≠ y → 1 ≤ dist x y

/-- Unordered pairs at distance exactly one. -/
def contacts (X : Finset Pt) : ℕ :=
  by classical exact (X.sym2.filter fun e => ¬ e.IsDiag ∧
    Sym2.lift ⟨fun x y => dist x y = 1, fun x y => by simp [dist_comm]⟩ e).card

def deficit (X : Finset Pt) : ℝ := 6 * (X.card : ℝ) - contacts X

def scale (N : ℕ) : ℝ := (N : ℝ) ^ (2 / 3 : ℝ)

/-- The minimum normalized deficit at order `N`. -/
def d3 (N : ℕ) : EReal :=
  ⨅ X : Finset Pt, ⨅ _ : UnitSep X ∧ X.card = N, ((deficit X / scale N : ℝ) : EReal)

/-- The constant κ₃ of the paper. -/
def kappa3 : EReal := liminf d3 atTop

lemma scale_pos {N : ℕ} (h : 1 ≤ N) : 0 < scale N :=
  rpow_pos_of_pos (by exact_mod_cast h) _

lemma scale_cube (N : ℕ) : scale N ^ 3 = (N : ℝ) ^ 2 := by
  unfold scale
  rw [← rpow_natCast, ← rpow_mul (Nat.cast_nonneg N), ← rpow_natCast]
  norm_num

/-! ## The constants -/

def K : ℝ := (144 * π) ^ (1 / 3 : ℝ)

lemma cube_root_cube {x : ℝ} (h : 0 ≤ x) : (x ^ (1 / 3 : ℝ)) ^ 3 = x := by
  rw [← rpow_natCast, ← rpow_mul h]; norm_num

lemma K_pos : 0 < K := rpow_pos_of_pos (by positivity) _
lemma K_cube : K ^ 3 = 144 * π := cube_root_cube (by positivity)

lemma lt_of_cube {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 3 < b ^ 3) : a < b :=
  lt_of_pow_lt_pow_left₀ 3 hb h

theorem K_div_beta_bounds :
    (6.241165179 : ℝ) < K / 1.23 ∧ K / 1.23 < 6.241165180 := by
  have h1 := pi_gt_d20
  have h2 := pi_lt_d20
  constructor
  · rw [lt_div_iff₀ (by norm_num)]
    refine lt_of_cube K_pos.le ?_
    rw [K_cube]; norm_num at *; linarith
  · rw [div_lt_iff₀ (by norm_num)]
    refine lt_of_cube (by norm_num) ?_
    rw [K_cube]; norm_num at *; linarith

/-- `W v = (9π v²/2)^(1/3)`. -/
def W (v : ℝ) : ℝ := (9 * π * v ^ 2 / 2) ^ (1 / 3 : ℝ)

lemma W_cube (v : ℝ) : W v ^ 3 = 9 * π * v ^ 2 / 2 := cube_root_cube (by positivity)
lemma W_nonneg (v : ℝ) : 0 ≤ W v := rpow_nonneg (by positivity) _

theorem W_fcc : W (4 * √2) = K := by
  unfold W K
  congr 1
  rw [mul_pow, sq_sqrt (by norm_num)]; ring

def Bstar : ℝ := 1.62 - 3 * 1.62 ^ 2 / 39.716
def C : ℝ := W 5.5395 / Bstar

theorem C_bounds : (5.324442162930 : ℝ) < C ∧ C < 5.324442162931 := by
  have h1 := pi_gt_d20
  have h2 := pi_lt_d20
  have hB : 0 < Bstar := by unfold Bstar; norm_num
  constructor
  · unfold C; rw [lt_div_iff₀ hB]
    refine lt_of_cube (W_nonneg _) ?_
    rw [W_cube]; unfold Bstar; norm_num at *; linarith
  · unfold C; rw [div_lt_iff₀ hB]
    refine lt_of_cube (by unfold Bstar; norm_num) ?_
    rw [W_cube]; unfold Bstar; norm_num at *; linarith

/-- The radius `r = 16/9` satisfies `4πr² < 39.716 = S`. -/
theorem S_bound : 4 * π * (16 / 9) ^ 2 < (39.716 : ℝ) := by
  have := pi_lt_d20; norm_num at *; linarith

theorem ceiling_eq : √3 / 2 * K = (54 * √3 * π) ^ (1 / 3 : ℝ) := by
  have h3 : √3 ^ 2 = 3 := sq_sqrt (by norm_num)
  have hK := K_pos
  refine (pow_left_inj₀ (by positivity) (rpow_nonneg (by positivity) _)
    (by norm_num : (3 : ℕ) ≠ 0)).1 ?_
  rw [cube_root_cube (by positivity), mul_pow, K_cube, div_pow,
    show √3 ^ 3 = 3 * √3 by rw [pow_succ, h3]]
  ring

theorem ceiling_bounds : (6.648159 : ℝ) < √3 / 2 * K ∧ √3 / 2 * K < 6.648160 := by
  have hs : (1.7320508 : ℝ) < √3 := lt_sqrt_of_sq_lt (by norm_num)
  have ht : √3 < (1.7320509 : ℝ) := by
    rw [sqrt_lt' (by norm_num)]; norm_num
  have hk : (7.6766331 : ℝ) < K := by
    refine lt_of_cube K_pos.le ?_
    rw [K_cube]; have := pi_gt_d20; norm_num at *; linarith
  have hk' : K < 7.6766332 := by
    refine lt_of_cube (by norm_num) ?_
    rw [K_cube]; have := pi_lt_d20; norm_num at *; linarith
  constructor
  · have : (1.7320508 : ℝ) * 7.6766331 < √3 * K :=
      mul_lt_mul'' hs hk (by norm_num) (by norm_num)
    norm_num at *; linarith
  · have : √3 * K < (1.7320509 : ℝ) * 7.6766332 :=
      mul_lt_mul'' ht hk' (sqrt_nonneg 3) K_pos.le
    norm_num at *; linarith

/-! ## The tail of the assisted profile -/

/-- `t² = N^(-2/9)`. -/
def tsq (N : ℕ) : ℝ := (N : ℝ) ^ (-(2 / 9) : ℝ)

/-- The formula for `G(N)` when `N ≥ 11^9`, with β = 1.23, r = 1.588, d₀ = 1.89. -/
def Gtail (N : ℕ) : ℝ :=
  (K - π * 1.89 ^ 2 * tsq N / 9) / (1.23 + 0.27 * (16 * 1.588 * tsq N / (9 * 1.89)))

lemma tsq_nonneg (N : ℕ) : 0 ≤ tsq N := rpow_nonneg (Nat.cast_nonneg N) _

lemma tsq_tendsto : Tendsto tsq atTop (𝓝 0) :=
  (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2 / 9)).comp tendsto_natCast_atTop_atTop

theorem Gtail_tendsto : Tendsto Gtail atTop (𝓝 (K / 1.23)) := by
  have h := tsq_tendsto
  have hn : Tendsto (fun N => K - π * 1.89 ^ 2 * tsq N / 9) atTop (𝓝 (K - π * 1.89 ^ 2 * 0 / 9)) :=
    tendsto_const_nhds.sub ((h.const_mul _).div_const _)
  have hd : Tendsto (fun N => (1.23 : ℝ) + 0.27 * (16 * 1.588 * tsq N / (9 * 1.89))) atTop
      (𝓝 (1.23 + 0.27 * (16 * 1.588 * 0 / (9 * 1.89)))) :=
    tendsto_const_nhds.add (((h.const_mul _).div_const _).const_mul _)
  have := hn.div hd (by norm_num)
  simp only [mul_zero, zero_div, sub_zero, add_zero] at this
  exact this

lemma tsq_le {N : ℕ} (h : 11 ^ 9 ≤ N) : tsq N ≤ 1 / 121 := by
  have h0 : (0 : ℝ) < 11 ^ 9 := by norm_num
  have hN : ((11 : ℝ) ^ 9) ≤ N := by exact_mod_cast h
  calc tsq N ≤ ((11 : ℝ) ^ 9) ^ (-(2 / 9) : ℝ) :=
        rpow_le_rpow_of_nonpos h0 hN (by norm_num)
    _ = 1 / 121 := by
        rw [← rpow_natCast, ← rpow_mul (by norm_num)]
        norm_num [rpow_neg]

/-- `G` exceeds 6.2159 from `N = 11^9` on. -/
theorem Gtail_start {N : ℕ} (h : 11 ^ 9 ≤ N) : (6.2159 : ℝ) < Gtail N := by
  have ht := tsq_le h
  have h0 := tsq_nonneg N
  have hp := pi_lt_d20
  have hp0 := pi_gt_d20
  have hK : (7.676633 : ℝ) < K := by
    refine lt_of_cube K_pos.le ?_
    rw [K_cube]; norm_num at *; linarith
  unfold Gtail
  rw [lt_div_iff₀ (by positivity)]
  have hprod : π * tsq N ≤ 3.1416 * (1 / 121) :=
    mul_le_mul (by norm_num at *; linarith) ht h0 (by norm_num)
  norm_num at *
  nlinarith

/-! ## The step values of `G` below `11^9` (Table 3), in thousandths -/

def Gstep (n : ℕ) : ℕ :=
  if n < 45 then 6240 else if n < 57 then 6230 else if n < 64 then 6225 else
  if n < 69 then 6223 else if n < 75 then 6220 else if n < 98 then 6224 else
  if n < 104 then 6222 else if n < 111 then 6219 else if n < 122 then 6214 else
  if n < 133 then 6209 else if n < 141 then 6207 else if n < 167 then 6201 else
  if n < 216 then 6195 else if n < 343 then 6185 else if n < 512 then 6180 else
  if n < 1000 then 6165 else if n < 1728 then 6153 else if n < 2744 then 6144 else
  if n < 4096 then 6139 else if n < 13824 then 6137 else
  if n < 21952 then 6138 else if n < 32768 then 6141 else if n < 64000 then 6145 else
  if n < 166375 then 6153 else if n < 1000000 then 6163 else if n < 3375000 then 6167 else
  if n < 15625000 then 6172 else if n < 64000000 then 6179 else if n < 274625000 then 6186 else
  if n < 1000000000 then 6192 else 6196

private lemma le_ite {p : Prop} [Decidable p] {a b : ℕ} (ha : 6137 ≤ a) (hb : 6137 ≤ b) :
    6137 ≤ (if p then a else b) := by split <;> assumption

theorem Gstep_ge (n : ℕ) : 6137 ≤ Gstep n := by
  unfold Gstep
  repeat (apply le_ite; · norm_num)
  norm_num

/-- The assisted profile of Theorem 1.2(ii). -/
def G (N : ℕ) : ℝ := if N < 11 ^ 9 then (Gstep N : ℝ) / 1000 else Gtail N

theorem G_ge (N : ℕ) : (6.137 : ℝ) ≤ G N := by
  unfold G
  split_ifs with h
  · have : (6137 : ℝ) ≤ (Gstep N : ℝ) := by exact_mod_cast Gstep_ge N
    rw [le_div_iff₀ (by norm_num)]
    calc (6.137 : ℝ) * 1000 = 6137 := by norm_num
      _ ≤ _ := this
  · have := Gtail_start (not_lt.1 h); norm_num at *; linarith

theorem G_tendsto : Tendsto G atTop (𝓝 (K / 1.23)) := by
  refine Gtail_tendsto.congr' ?_
  filter_upwards [eventually_ge_atTop (11 ^ 9)] with N h
  exact (ite_eq_right (not_lt.2 h)).symm

/-! ## From the profiles to the theorems -/

/-- HYPOTHESIS. The geometric content of Theorem 1.2(ii). -/
def AssistedProfile : Prop :=
  ∀ X : Finset Pt, UnitSep X → 2 ≤ X.card → G X.card < deficit X / scale X.card

/-- HYPOTHESIS. The part of Theorem 1.1(ii) that gives its limit. -/
def AnalyticalProfile : Prop :=
  ∀ X : Finset Pt, UnitSep X → 1000 ^ 3 ≤ X.card →
    C - 2.10 * tsq X.card + 6.8 * (X.card : ℝ) ^ (-(1 / 3) : ℝ) < deficit X / scale X.card

/-- Theorem 1.2(i) from Theorem 1.2(ii). -/
theorem assisted_uniform (h : AssistedProfile) (X : Finset Pt) (hX : UnitSep X)
    (hN : 2 ≤ X.card) : 6.137 * scale X.card < deficit X := by
  have := (G_ge X.card).trans_lt (h X hX hN)
  exact (lt_div_iff₀ (scale_pos (by omega))).1 this

lemma kappa3_ge {g : ℕ → ℝ} {c : ℝ} (hg : Tendsto g atTop (𝓝 c)) (N0 : ℕ)
    (h : ∀ X : Finset Pt, UnitSep X → N0 ≤ X.card → g X.card < deficit X / scale X.card) :
    (c : EReal) ≤ kappa3 := by
  have hg' : Tendsto (fun N => ((g N : ℝ) : EReal)) atTop (𝓝 (c : EReal)) :=
    (continuous_coe_real_ereal.tendsto c).comp hg
  rw [← hg'.liminf_eq]
  refine liminf_le_liminf ?_
  filter_upwards [eventually_ge_atTop N0] with N hN
  refine le_iInf fun X => le_iInf fun hX => ?_
  obtain ⟨hs, rfl⟩ := hX
  exact_mod_cast (h X hs hN).le

/-- κ₃ ≥ (144π)^(1/3)/1.23, the limit in Theorem 1.2(ii). -/
theorem assisted_limit (h : AssistedProfile) : ((K / 1.23 : ℝ) : EReal) ≤ kappa3 :=
  kappa3_ge G_tendsto 2 h

/-- κ₃ ≥ C, the limit in Theorem 1.1(ii). -/
theorem analytical_limit (h : AnalyticalProfile) : ((C : ℝ) : EReal) ≤ kappa3 := by
  refine kappa3_ge (g := fun N => C - 2.10 * tsq N + 6.8 * (N : ℝ) ^ (-(1 / 3) : ℝ)) ?_ _ h
  have h2 : Tendsto (fun N : ℕ => (N : ℝ) ^ (-(1 / 3) : ℝ)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp tendsto_natCast_atTop_atTop
  have := (tendsto_const_nhds (x := C)).sub (tsq_tendsto.const_mul (2.10 : ℝ))
    |>.add (h2.const_mul (6.8 : ℝ))
  simpa using this

/-! ## Theorem 1.3 -/

/-- The search uses an exact rational coefficient 0.06082 on rectangle contacts. -/
def flowEps : ℝ := 0.06082 / √2

lemma flowEps_bounds : (0.0430062344317658 : ℝ) < flowEps ∧
    flowEps < 0.0430062344317659 := by
  have hs : 0 < √(2 : ℝ) := by positivity
  have he := sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  unfold flowEps
  constructor
  · rw [lt_div_iff₀ hs]
    apply lt_of_pow_lt_pow_left₀ 2 (by norm_num)
    rw [mul_pow, he]
    norm_num
  · rw [div_lt_iff₀ hs]
    apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
    rw [mul_pow, he]
    norm_num

def rho : ℝ := ((1 + flowEps / 4) ^ 2 * (1 + flowEps)) ^ (1 / 3 : ℝ)
lemma rho_pos : 0 < rho := by
  unfold rho flowEps
  positivity
lemma rho_cube : rho ^ 3 = (1 + flowEps / 4) ^ 2 * (1 + flowEps) := by
  apply cube_root_cube
  unfold flowEps
  positivity

theorem flow_constant_bounds :
    (6.374668297575 : ℝ) < rho * K / 1.23 ∧ rho * K / 1.23 < 6.374668297576 := by
  have h1 := pi_gt_d20
  have h2 := pi_lt_d20
  obtain ⟨hl,hu⟩ := flowEps_bounds
  have he : 0 < flowEps := by linarith
  constructor
  · rw [lt_div_iff₀ (by norm_num)]
    refine lt_of_cube (mul_pos rho_pos K_pos).le ?_
    rw [mul_pow rho K, rho_cube, K_cube]
    apply lt_of_lt_of_le _ (show (1 + 0.0430062344317658 / 4) ^ 2 *
        (1 + 0.0430062344317658) * (144 * π) ≤ _ by gcongr)
    norm_num at h1 ⊢
    linarith only [h1]
  · rw [div_lt_iff₀ (by norm_num)]
    refine lt_of_cube (by norm_num) ?_
    rw [mul_pow rho K, rho_cube, K_cube]
    apply lt_of_le_of_lt (show _ ≤ (1 + 0.0430062344317659 / 4) ^ 2 *
        (1 + 0.0430062344317659) * (144 * π) by gcongr)
    norm_num at h2 ⊢
    linarith only [h2]

/-- HYPOTHESIS. The last inequality in the proof of Theorem 1.3. It holds the flow, the transport
map and Lemmas 4.7 and 4.8. The largest of the three error terms is of order `N^(7/12)`. -/
def FlowInequality : Prop :=
  ∃ c : ℝ, ∀ X : Finset Pt, UnitSep X → 1 ≤ X.card → deficit X ≤ 8 * scale X.card →
    2 * rho * K * scale X.card - c * (X.card : ℝ) ^ (7 / 12 : ℝ) ≤ 2 * 1.23 * deficit X

/-- κ₃ ≥ ϱK/1.23, Theorem 1.3. -/
theorem flow_limit (h : FlowInequality) : ((rho * K / 1.23 : ℝ) : EReal) ≤ kappa3 := by
  obtain ⟨c, hc⟩ := h
  have lim : Tendsto (fun N : ℕ => (N : ℝ) ^ (-(1 / 12) : ℝ)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 12)).comp tendsto_natCast_atTop_atTop
  refine kappa3_ge (g := fun N => rho * K / 1.23 - (|c| + 1) / 2.46 * (N : ℝ) ^ (-(1 / 12) : ℝ))
    ?_ 1 ?_
  · simpa using (tendsto_const_nhds (x := rho * K / 1.23)).sub (lim.const_mul ((|c| + 1) / 2.46))
  intro X hX hN
  have hN' : (0 : ℝ) < X.card := by exact_mod_cast hN
  have hs := scale_pos hN
  have ht : (0 : ℝ) < (X.card : ℝ) ^ (-(1 / 12) : ℝ) := rpow_pos_of_pos hN' _
  have e : (X.card : ℝ) ^ (7 / 12 : ℝ) = (X.card : ℝ) ^ (-(1 / 12) : ℝ) * scale X.card := by
    unfold scale; rw [← rpow_add hN']; norm_num
  rw [lt_div_iff₀ hs]
  by_cases hD : deficit X ≤ 8 * scale X.card
  · have := hc X hX hN hD
    rw [e] at this
    have p := mul_pos ht hs
    have q := mul_le_mul_of_nonneg_right (le_abs_self c) p.le
    set t := (X.card : ℝ) ^ (-(1 / 12) : ℝ) * scale X.card with htdef
    have : (rho * K / 1.23 - (|c| + 1) / 2.46 * (X.card : ℝ) ^ (-(1 / 12) : ℝ)) * scale X.card
        = (2 * rho * K * scale X.card - (|c| + 1) * t) / 2.46 := by
      rw [htdef]; ring
    rw [this, div_lt_iff₀ (by norm_num)]
    linarith
  · have b := flow_constant_bounds.2
    have : 0 ≤ (|c| + 1) / 2.46 * (X.card : ℝ) ^ (-(1 / 12) : ℝ) := by positivity
    nlinarith [not_le.1 hD]

/-! ## Section 4.3.4: the last step for `N ≥ 11^9` -/

/-- `v^(2/3) ≥ 1 - 0.675 (1 - v)` on `[5.55/(4√2), 1]`, in the form used in the text. -/
lemma concave_step {v : ℝ} (h1 : 0.9811 ≤ v) (h2 : v ≤ 1) :
    1 - 0.675 * (1 - v) ≤ v ^ (2 / 3 : ℝ) := by
  have hv : 0 ≤ v := by linarith
  have e : (v ^ (2 / 3 : ℝ)) ^ 3 = v ^ 2 := by
    rw [← rpow_natCast, ← rpow_mul hv, ← rpow_natCast]; norm_num
  refine le_of_pow_le_pow_left₀ (by norm_num : (3 : ℕ) ≠ 0) (rpow_nonneg hv _) ?_
  rw [e]
  nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2),
    mul_nonneg (mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)) (sub_nonneg.2 h2)]

/-- Inequality (21) implies the bound `G(N)`. Here `v = V/(NA)`, `c = D/N^(2/3)`,
    `Λ = ∑ Lᵢ`, and `hvol` is the volume inequality (16) divided by `NA`. -/
theorem tail_transfer {N : ℕ} {v c Λ A : ℝ} (hN : 11 ^ 9 ≤ N) (hA : 5.6 ≤ A) (hΛ : 0 ≤ Λ)
    (hv : 0.9811 ≤ v) (hvol : 1 - v ≤ Λ / (A * N))
    (h20 : K * v ^ (2 / 3 : ℝ) ≤ π * 1.89 ^ 2 * tsq N / 9
      + c * (1.23 + 0.27 * (16 * 1.588 * tsq N / (9 * 1.89))) - 0.010 / (2 * scale N) * Λ) :
    Gtail N ≤ c := by
  have hN1 : (11 : ℝ) ^ 9 ≤ N := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := lt_of_lt_of_le (by norm_num) hN1
  have hs := scale_pos (N := N) (by omega)
  have h0 := tsq_nonneg N
  have hK : K < 7.68 := by
    refine lt_of_cube (by norm_num) ?_
    rw [K_cube]; have := pi_lt_d20; norm_num at *; linarith
  -- the loss of volume is covered by the last sum
  have hsN : 216 * scale N ≤ N := by
    refine le_of_pow_le_pow_left₀ (by norm_num : (3 : ℕ) ≠ 0) hNpos.le ?_
    rw [mul_pow, scale_cube]
    have : (216 : ℝ) ^ 3 ≤ N := le_trans (by norm_num) hN1
    nlinarith [sq_nonneg (N : ℝ)]
  have hloss : 0.675 * K * (Λ / (A * N)) ≤ 0.010 / (2 * scale N) * Λ := by
    have hAN : 0 < A * N := mul_pos (by linarith) hNpos
    have key : 0.675 * K / (A * N) ≤ 0.010 / (2 * scale N) := by
      rw [div_le_div_iff₀ hAN (by positivity)]
      have a1 : 0.675 * K * (2 * scale N) ≤ 0.675 * 7.68 * (2 * scale N) := by
        have := hs.le; gcongr
      have a2 : 5.6 * (216 * scale N) ≤ A * N :=
        mul_le_mul hA hsN (by positivity) (by linarith)
      norm_num at *; nlinarith
    calc 0.675 * K * (Λ / (A * N)) = 0.675 * K / (A * N) * Λ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right key hΛ
  have hmain : K - 0.675 * K * (Λ / (A * N)) ≤ K * v ^ (2 / 3 : ℝ) := by
    have hKp := K_pos
    rcases le_total v 1 with h | h
    · have := mul_le_mul_of_nonneg_left (concave_step hv h) hKp.le
      have b := mul_le_mul_of_nonneg_left hvol (by positivity : 0 ≤ 0.675 * K)
      nlinarith
    · have : 1 ≤ v ^ (2 / 3 : ℝ) := one_le_rpow h (by norm_num)
      have hz : 0 ≤ 0.675 * K * (Λ / (A * N)) := by
        have : 0 ≤ A := by linarith
        positivity
      nlinarith
  unfold Gtail
  rw [div_le_iff₀ (by positivity)]
  linarith

/-! ## Section 4.4.1: the starting orders -/

private lemma start_aux {N E m : ℕ} (hm : m + E ≤ 6 * N)
    (hc : 6240 ^ 3 * N ^ 2 < (1000 * m) ^ 3) (_ : 0 < N) :
    6.240 * scale N < 6 * (N : ℝ) - E := by
  have h1 : 6.240 * scale N < (m : ℝ) := by
    refine lt_of_cube (Nat.cast_nonneg m) ?_
    rw [mul_pow, scale_cube]
    have h : ((6240 ^ 3 * N ^ 2 : ℕ) : ℝ) < (((1000 * m) ^ 3 : ℕ) : ℝ) := by exact_mod_cast hc
    push_cast at h
    norm_num at h ⊢
    linarith
  have h2 : (m : ℝ) + E ≤ 6 * N := by exact_mod_cast hm
  linarith

/-- The four edge bounds of Section 4.4.1 give `D > 6.240 N^(2/3)` for `2 ≤ N ≤ 18`. -/
theorem start_deficit {N E : ℕ} (h2 : 2 ≤ N) (h18 : N ≤ 18)
    (hk : 16688 * E ≤ N * (1000 * N + 42700)) (hs : 2 * E ≤ N * (N - 1))
    (h7 : N = 7 → E ≤ 19) (h8 : N = 8 → E ≤ 21) :
    6.240 * scale N < 6 * (N : ℝ) - E := by
  interval_cases N <;> norm_num at hk hs h7 h8
  · exact start_aux (m := 11) (by omega) (by norm_num) (by omega)
  · exact start_aux (m := 15) (by omega) (by norm_num) (by omega)
  · exact start_aux (m := 18) (by omega) (by norm_num) (by omega)
  · exact start_aux (m := 20) (by omega) (by norm_num) (by omega)
  · exact start_aux (m := 21) (by omega) (by norm_num) (by omega)
  · exact start_aux (m := 23) (by omega) (by norm_num) (by omega)
  · exact start_aux (m := 27) (by omega) (by norm_num) (by omega)
  · exact start_aux (m := 27) (by omega) (by norm_num) (by omega)
  · exact start_aux (m := 29) (by omega) (by norm_num) (by omega)
  · exact start_aux (m := 31) (by omega) (by norm_num) (by omega)
  · exact start_aux (m := 33) (by omega) (by norm_num) (by omega)
  · exact start_aux (m := 35) (by omega) (by norm_num) (by omega)
  · exact start_aux (m := 37) (by omega) (by norm_num) (by omega)
  · exact start_aux (m := 39) (by omega) (by norm_num) (by omega)
  · exact start_aux (m := 40) (by omega) (by norm_num) (by omega)
  · exact start_aux (m := 42) (by omega) (by norm_num) (by omega)
  · exact start_aux (m := 43) (by omega) (by norm_num) (by omega)

/-! ## Lemma 2.6 (cubic average), for finite weighted samples -/

/-- For unit vectors `x i` in space and any real weights,
    `∑∑ wᵢ wⱼ P₃(xᵢ·xⱼ) ≥ 0`, where `P₃(s) = (5s³ - 3s)/2`. -/
theorem cubic_average {ι : Type*} (s : Finset ι) (w : ι → ℝ) (x : ι → Fin 3 → ℝ)
    (hx : ∀ i ∈ s, x i 0 ^ 2 + x i 1 ^ 2 + x i 2 ^ 2 = 1) :
    0 ≤ ∑ i ∈ s, ∑ j ∈ s, w i * w j *
      ((5 * (x i 0 * x j 0 + x i 1 * x j 1 + x i 2 * x j 2) ^ 3
        - 3 * (x i 0 * x j 0 + x i 1 * x j 1 + x i 2 * x j 2)) / 2) := by
  -- third moments
  let m (f : ι → ℝ) : ℝ := ∑ i ∈ s, w i * f i
  have two (f : ι → ℝ) : m f ^ 2 = ∑ i ∈ s, ∑ j ∈ s, w i * w j * (f i * f j) := by
    simp only [m, sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have tr (a : Fin 3) : m (fun i => x i a) = m (fun i => x i a * x i 0 ^ 2)
      + m (fun i => x i a * x i 1 ^ 2) + m (fun i => x i a * x i 2 ^ 2) := by
    simp only [m, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    linear_combination -(w i * x i a) * hx i hi
  have expand : ∑ i ∈ s, ∑ j ∈ s, w i * w j *
      ((5 * (x i 0 * x j 0 + x i 1 * x j 1 + x i 2 * x j 2) ^ 3
        - 3 * (x i 0 * x j 0 + x i 1 * x j 1 + x i 2 * x j 2)) / 2)
      = 5 / 2 * (m (fun i => x i 0 * x i 0 ^ 2) ^ 2 + m (fun i => x i 1 * x i 1 ^ 2) ^ 2
          + m (fun i => x i 2 * x i 2 ^ 2) ^ 2
          + 3 * m (fun i => x i 0 * x i 1 ^ 2) ^ 2 + 3 * m (fun i => x i 0 * x i 2 ^ 2) ^ 2
          + 3 * m (fun i => x i 1 * x i 0 ^ 2) ^ 2 + 3 * m (fun i => x i 1 * x i 2 ^ 2) ^ 2
          + 3 * m (fun i => x i 2 * x i 0 ^ 2) ^ 2 + 3 * m (fun i => x i 2 * x i 1 ^ 2) ^ 2
          + 6 * m (fun i => x i 0 * x i 1 * x i 2) ^ 2)
        - 3 / 2 * (m (fun i => x i 0) ^ 2 + m (fun i => x i 1) ^ 2 + m (fun i => x i 2) ^ 2) := by
    simp only [two, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [expand, tr 0, tr 1, tr 2]
  -- (a+b+c)² ≤ (5/3)(a² + 3b² + 3c²), once for each trace
  have cs (a b c : ℝ) : 3 * (a + b + c) ^ 2 ≤ 5 * (a ^ 2 + 3 * b ^ 2 + 3 * c ^ 2) := by
    nlinarith [sq_nonneg (a - 3 * b), sq_nonneg (a - 3 * c), sq_nonneg (b - c)]
  have c0 := cs (m fun i => x i 0 * x i 0 ^ 2) (m fun i => x i 0 * x i 1 ^ 2) (m fun i => x i 0 * x i 2 ^ 2)
  have c1 := cs (m fun i => x i 1 * x i 1 ^ 2) (m fun i => x i 1 * x i 0 ^ 2) (m fun i => x i 1 * x i 2 ^ 2)
  have c2 := cs (m fun i => x i 2 * x i 2 ^ 2) (m fun i => x i 2 * x i 0 ^ 2) (m fun i => x i 2 * x i 1 ^ 2)
  have c3 := sq_nonneg (m fun i => x i 0 * x i 1 * x i 2)
  nlinarith

end

end PaperBv55

#print axioms PaperBv55.K_div_beta_bounds
#print axioms PaperBv55.C_bounds
#print axioms PaperBv55.S_bound
#print axioms PaperBv55.W_fcc
#print axioms PaperBv55.ceiling_eq
#print axioms PaperBv55.ceiling_bounds
#print axioms PaperBv55.Gtail_tendsto
#print axioms PaperBv55.Gtail_start
#print axioms PaperBv55.G_ge
#print axioms PaperBv55.tail_transfer
#print axioms PaperBv55.start_deficit
#print axioms PaperBv55.assisted_uniform
#print axioms PaperBv55.assisted_limit
#print axioms PaperBv55.analytical_limit
#print axioms PaperBv55.cubic_average
#print axioms PaperBv55.flow_constant_bounds
#print axioms PaperBv55.flow_limit
