import Std

/- Integer consequences only. E is supplied, never inferred from a packing.
   The variable floors below carry no implicit geometric or analytic proof. -/
namespace PaperBTransfers

/-- D > b N^(2/3) with b = a/q and q positive. -/
def Strict (N E a q : Nat) : Prop :=
  a^3 * N^2 < (q * (6*N - E))^3

def Cap (N E floorValue : Nat) : Prop := E + floorValue + 1 ≤ 6*N

theorem rounding (N E a q k : Nat) (_hq : 0 < q)
    (lo : (q*k)^3 ≤ a^3*N^2) (hi : a^3*N^2 < (q*(k+1))^3) :
    Strict N E a q ↔ Cap N E k := by
  unfold Strict Cap
  constructor
  · intro h
    have hlt := Nat.lt_of_le_of_lt lo h
    have : k < 6*N-E := by
      apply Nat.lt_of_not_ge
      intro he
      exact Nat.not_le_of_lt hlt (Nat.pow_le_pow_left (Nat.mul_le_mul_left q he) 3)
    omega
  · intro h
    exact Nat.lt_of_lt_of_le hi
      (Nat.pow_le_pow_left (Nat.mul_le_mul_left q (by omega)) 3)

def analyticalBase (n : Nat) : Nat :=
  if n < 64 then 532200 else if n < 1045 then 532156 else
  if n < 1573 then 530125 else 526100

def polygonBase (n : Nat) : Nat :=
  if n < 45 then 6240 else
  if n < 57 then 6230 else
  if n < 64 then 6225 else
  if n < 69 then 6223 else
  if n < 75 then 6220 else
  if n < 98 then 6224 else
  if n < 104 then 6222 else
  if n < 111 then 6219 else
  if n < 122 then 6214 else
  if n < 133 then 6209 else
  if n < 141 then 6207 else
  if n < 167 then 6201 else
  if n < 216 then 6195 else
  if n < 343 then 6185 else
  if n < 512 then 6180 else
  if n < 1000 then 6165 else
  if n < 1728 then 6153 else
  if n < 2744 then 6144 else
  if n < 4096 then 6139 else
  if n < 5832 then 6137 else
  if n < 13824 then 6136 else
  if n < 21952 then 6138 else
  if n < 32768 then 6141 else
  if n < 64000 then 6145 else
  if n < 166375 then 6153 else
  if n < 1000000 then 6163 else
  if n < 3375000 then 6167 else
  if n < 15625000 then 6172 else
  if n < 64000000 then 6179 else
  if n < 274625000 then 6186 else
  if n < 1000000000 then 6192 else
  if n < 8000000000 then 6196 else
  if n < 125000000000 then 6202 else
  6207

theorem analytical_min (n : Nat) : 526100 ≤ analyticalBase n := by
  unfold analyticalBase
  repeat (first | decide | split)

private theorem lowerIf {p : Prop} [Decidable p] {a b : Nat} (ha : 6136 ≤ a) (hb : 6136 ≤ b) : 6136 ≤ (if p then a else b) := by split <;> assumption

theorem polygon_min (n : Nat) : 6136 ≤ polygonBase n := by
  unfold polygonBase
  repeat (apply lowerIf; · decide)
  decide

theorem weaken {n e a b q : Nat} (hle : a ≤ b) (h : Strict n e b q) :
    Strict n e a q :=
  Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hle 3)) h

/-- a1,a2 are the floors for the two closed estimates, old for Cₒ.
    Rational permanent rows are exact. Each conjunct is one term of the maximum. -/
def F (n e a1 a2 old : Nat) : Prop :=
  Strict n e (analyticalBase n) 100000 ∧
  (64^3 ≤ n → Cap n e a1) ∧ (1000^3 ≤ n → Cap n e a2) ∧
  (109843827 ≤ n → Cap n e old) ∧
  (109855606 ≤ n → Strict n e 530125 100000) ∧
  (2835869789 ≤ n → Strict n e 531 100) ∧
  (74492271222634 ≤ n → Strict n e 532 100) ∧
  (9204571265743019 ≤ n → Strict n e 5321 1000)

theorem analytical_profile {n e a1 a2 old : Nat} (hn : 2 ≤ n)
    (s : n < 64 → Strict n e 532200 100000)
    (m : 64 ≤ n → n < 1045 → Strict n e 532156 100000)
    (l : 1045 ≤ n → n < 1573 → Strict n e 530125 100000)
    (u : 1573 ≤ n → Strict n e 526100 100000)
    (p : 64^3 ≤ n → Cap n e a1) (r : 1000^3 ≤ n → Cap n e a2)
    (c : 109843827 ≤ n → Cap n e old)
    (d : 109855606 ≤ n → Strict n e 530125 100000)
    (f : 2835869789 ≤ n → Strict n e 531 100)
    (g : 74492271222634 ≤ n → Strict n e 532 100)
    (h : 9204571265743019 ≤ n → Strict n e 5321 1000) :
    2 ≤ n ∧ F n e a1 a2 old := by
  refine ⟨hn, ?_, p, r, c, d, f, g, h⟩
  unfold analyticalBase
  split
  · exact s (by omega)
  split
  · exact m (by omega) (by omega)
  split
  · exact l (by omega) (by omega)
  · exact u (by omega)

theorem analytical_uniform {n e a1 a2 old : Nat} (h : 2 ≤ n ∧ F n e a1 a2 old) :
    Strict n e 526100 100000 := weaken (analytical_min n) h.2.1

def price (n : Nat) : Nat := if n < 13^9 then 285 else 268

def G5 (n e : Nat) (tail : Nat → Nat) : Prop :=
  Strict n e (polygonBase n) 1000 ∧ (7^9 ≤ n → Cap n e (tail (price n)))

theorem polygon_profile {n e : Nat} {tail : Nat → Nat} (hn : 2 ≤ n)
    (small : n < 75 → Strict n e (polygonBase n) 1000)
    (panels : 75 ≤ n → n < 10^12 → Strict n e (polygonBase n) 1000)
    (p : 7^9 ≤ n → Cap n e (tail (price n)))
    (bridge : 10^12 ≤ n → Cap n e (tail 268) → Strict n e 6207 1000) :
    2 ≤ n ∧ G5 n e tail := by
  refine ⟨hn, ?_, p⟩
  by_cases h : n < 75
  · exact small h
  by_cases k : n < 10^12
  · exact panels (by omega) k
  have last : polygonBase n = 6207 := by
    unfold polygonBase
    repeat rw [ite_eq_right (by omega)]
  rw [last]
  have hp := p (by omega)
  rw [show price n = 268 by unfold price; split <;> omega] at hp
  exact bridge (by omega) hp

theorem polygon_uniform {n e : Nat} {tail : Nat → Nat} (h : 2 ≤ n ∧ G5 n e tail) :
    Strict n e 6136 1000 := weaken (polygon_min n) h.2.1

/-- A lower limit in rational cuts. The threshold may depend on the cut.
    Valid ranges over all permitted contact counts, including disconnected sets. -/
def EventuallyBelow (lower : Nat → Nat → Prop) (profile : Nat → Nat → Prop) :=
  ∀ a q, 0 < q → lower a q → ∃ N, ∀ n, N ≤ n → ∀ e, profile n e → Strict n e a q

theorem liminf_transfer {lower profile valid : Nat → Nat → Prop}
    (tail : EventuallyBelow lower profile)
    (geometry : ∀ n e, 2 ≤ n → valid n e → profile n e) :
    EventuallyBelow lower valid := by
  intro a q hq cut
  obtain ⟨N,h⟩ := tail a q hq cut
  exact ⟨max 2 N, fun n hn e he => h n (by omega) e (geometry n e (by omega) he)⟩

example : polygonBase 2 = 6240 ∧ polygonBase 115 = 6214 ∧
    price (13^9-1) = 285 ∧ price (13^9) = 268 := by decide
example : Strict 2 1 6240 1000 := by unfold Strict; decide
example : ¬ Strict 1 0 6136 1000 := by unfold Strict; decide
example : Strict 115 543 6214 1000 ∧ ¬ Strict 115 543 6220645142 1000000000 := by
  unfold Strict
  decide
end PaperBTransfers
