import Mathlib

/-!
Q(B) pairing martingale-difference core (lean-663e7e91fd35, thinking-e
n-b0090e3b51). Counting form only: parity pairs are unchanged for
`s < r` and both flip at `s = r` under `B -> B + 2^r` (proved for any
odd multiple `m * 2^r`, which the counting pairing needs); hence `inc`
is invariant for `s < r` and negated at `r`. Over one period
`u in range (2^(r-5))`, `B = 82 + 576 * u`, `r >= 6`: history counts
with `inc_r = 1` and `inc_r = -1` agree, exactly half the `x_r` and
half the `y_r` are odd, `sum inc_r = 0`, and
`sum inc_s * inc_r = 0` for `6 <= s < r`. No probabilistic
interpretation and no `Var(inc_r)` claim is made here.
Consumer: Q(B) hazard/local-limit programme n-9aece77f50/n-2c477cd43f.
-/

namespace QBPairingMartingale

open Finset

/-- Shortcut Collatz step. -/
def shortcutStep (n : ℕ) : ℕ := if Odd n then (3 * n + 1) / 2 else n / 2

/-- Orbit under the shortcut step. -/
def orbit (a s : ℕ) : ℕ := shortcutStep^[s] a

/-- Number of odd orbit points strictly before time `s`. -/
def oddCount : ℕ → ℕ → ℕ
  | _, 0 => 0
  | a, s + 1 => oddCount a s + if Odd (orbit a s) then 1 else 0

/-- Paired increment for `x_s` from `B` and `y_s` from `9 * B - 1`. -/
def inc (B s : ℕ) : ℤ :=
  (if Odd (orbit B s) then 1 else 0) -
    (if Odd (orbit (9 * B - 1) s) then 1 else 0)

/-- The base point in the counting period. -/
def base (u : ℕ) : ℕ := 82 + 576 * u

theorem orbit_succ (a s : ℕ) :
    orbit a (s + 1) = shortcutStep (orbit a s) :=
  Function.iterate_succ_apply' shortcutStep s a

theorem odd_add_two_mul (x e : ℕ) : Odd (x + 2 * e) ↔ Odd x := by
  rw [Nat.odd_iff, Nat.odd_iff]
  omega

theorem not_odd_add_odd {x d : ℕ} (hd : Odd d) :
    Odd (x + d) ↔ ¬ Odd x := by
  rw [Nat.odd_iff, Nat.odd_iff]
  obtain ⟨k, hk⟩ := hd
  omega

theorem step_add_two_mul (x e : ℕ) :
    shortcutStep (x + 2 * e) =
      shortcutStep x + (if Odd x then 3 * e else e) := by
  unfold shortcutStep
  by_cases hx : Odd x
  · have hpar : Odd (x + 2 * e) := (odd_add_two_mul x e).mpr hx
    obtain ⟨k, hk⟩ := hx
    rw [if_pos hpar, if_pos ⟨k, hk⟩, if_pos ⟨k, hk⟩]
    omega
  · have hpar : ¬ Odd (x + 2 * e) := by
      intro h
      exact hx ((odd_add_two_mul x e).mp h)
    have hx2 : x % 2 = 0 := by
      have h1 : x % 2 ≠ 1 := by
        intro hmod
        exact hx (Nat.odd_iff.mpr hmod)
      omega
    rw [if_neg hpar, if_neg hx, if_neg hx]
    omega

/-- Exact shift formula: shifting the start by `m * 2^r` shifts the
time-`s` orbit point by `m * 3^(oddCount a s) * 2^(r-s)` for `s <= r`. -/
theorem orbit_shift (a m r s : ℕ) (hs : s ≤ r) :
    orbit (a + m * 2 ^ r) s =
      orbit a s + m * 3 ^ (oddCount a s) * 2 ^ (r - s) := by
  induction s with
  | zero => simp [orbit, oddCount]
  | succ s ih =>
    have hsr : s < r := hs
    have ih := ih (le_of_lt hsr)
    have hexp : r - s = (r - (s + 1)) + 1 := by omega
    set e := m * 3 ^ (oddCount a s) * 2 ^ (r - (s + 1)) with he
    have hd : m * 3 ^ (oddCount a s) * 2 ^ (r - s) = 2 * e := by
      rw [hexp, pow_succ', he]
      ring
    rw [orbit_succ, orbit_succ, ih, hd, step_add_two_mul]
    by_cases hx : Odd (orbit a s)
    · have hcount : oddCount a (s + 1) = oddCount a s + 1 := by
        simp [oddCount, hx]
      rw [if_pos hx, hcount, pow_succ, he]
      ring
    · have hcount : oddCount a (s + 1) = oddCount a s := by
        simp [oddCount, hx]
      rw [if_neg hx, hcount, he]

/-- Parity before time `r` is unchanged by an `m * 2^r` shift. -/
theorem odd_orbit_shift_of_lt {a m r s : ℕ} (hs : s < r) :
    Odd (orbit (a + m * 2 ^ r) s) ↔ Odd (orbit a s) := by
  rw [orbit_shift a m r s (le_of_lt hs)]
  have hexp : r - s = (r - s - 1) + 1 := by omega
  have hpow : (2 : ℕ) ^ (r - s) = 2 * 2 ^ (r - s - 1) := by
    conv_lhs => rw [hexp, pow_succ']
  have hd : m * 3 ^ (oddCount a s) * 2 ^ (r - s) =
      2 * (m * 3 ^ (oddCount a s) * 2 ^ (r - s - 1)) := by
    rw [hpow]
    ring
  rw [hd]
  exact odd_add_two_mul _ _

/-- Parity at time `r` flips under an odd multiple of `2^r` shift. -/
theorem odd_orbit_shift_at {a m r : ℕ} (hm : Odd m) :
    Odd (orbit (a + m * 2 ^ r) r) ↔ ¬ Odd (orbit a r) := by
  rw [orbit_shift a m r r le_rfl]
  simp only [Nat.sub_self, pow_zero, mul_one]
  apply not_odd_add_odd
  exact hm.mul (Odd.pow ⟨1, rfl⟩)

theorem nine_shift {B m r : ℕ} (hB : 1 ≤ B) :
    9 * (B + m * 2 ^ r) - 1 = (9 * B - 1) + (9 * m) * 2 ^ r := by
  have h : (9 * m) * 2 ^ r = 9 * (m * 2 ^ r) := by ring
  rw [h]
  omega

/-- `inc` before time `r` is invariant under an `m * 2^r` shift. -/
theorem inc_shift_of_lt {B m r s : ℕ} (hB : 1 ≤ B) (hs : s < r) :
    inc (B + m * 2 ^ r) s = inc B s := by
  unfold inc
  rw [nine_shift hB]
  have hx := odd_orbit_shift_of_lt (a := B) (m := m) hs
  have hy := odd_orbit_shift_of_lt (a := 9 * B - 1) (m := 9 * m) hs
  simp only [hx, hy]

/-- `inc` at time `r` is negated under an odd multiple of `2^r` shift:
both parities flip. -/
theorem inc_shift_at {B m r : ℕ} (hB : 1 ≤ B) (hm : Odd m) :
    inc (B + m * 2 ^ r) r = - inc B r := by
  unfold inc
  rw [nine_shift hB]
  have hx := odd_orbit_shift_at (a := B) (m := m) (r := r) hm
  have hy := odd_orbit_shift_at (a := 9 * B - 1) (m := 9 * m) (r := r)
    ((show Odd 9 from ⟨4, rfl⟩).mul hm)
  simp only [hx, hy]
  by_cases hx' : Odd (orbit B r) <;>
    by_cases hy' : Odd (orbit (9 * B - 1) r) <;> simp [hx', hy']

/-- Delegate form: parity pair unchanged for `s < r` under `B + 2^r`. -/
theorem parity_pair_lt {B r s : ℕ} (hB : 1 ≤ B) (hs : s < r) :
    (Odd (orbit (B + 2 ^ r) s) ↔ Odd (orbit B s)) ∧
      (Odd (orbit (9 * (B + 2 ^ r) - 1) s) ↔
        Odd (orbit (9 * B - 1) s)) := by
  constructor
  · have h := odd_orbit_shift_of_lt (a := B) (m := 1) hs
    simpa using h
  · have h9 := nine_shift (m := 1) (r := r) hB
    simp only [one_mul] at h9
    rw [h9]
    exact odd_orbit_shift_of_lt hs

/-- Delegate form: both parities flip at `s = r` under `B + 2^r`. -/
theorem parity_pair_at {B r : ℕ} (hB : 1 ≤ B) :
    (Odd (orbit (B + 2 ^ r) r) ↔ ¬ Odd (orbit B r)) ∧
      (Odd (orbit (9 * (B + 2 ^ r) - 1) r) ↔
        ¬ Odd (orbit (9 * B - 1) r)) := by
  constructor
  · have h := odd_orbit_shift_at (a := B) (m := 1) (r := r) ⟨0, rfl⟩
    simpa using h
  · have h9 := nine_shift (m := 1) (r := r) hB
    simp only [one_mul] at h9
    rw [h9]
    exact odd_orbit_shift_at ⟨4, rfl⟩

/-- Delegate form: `inc` invariant for `s < r`, negated at `r`,
under `B -> B + 2^r`. -/
theorem inc_pair {B r s : ℕ} (hB : 1 ≤ B) (hs : s < r) :
    inc (B + 2 ^ r) s = inc B s ∧ inc (B + 2 ^ r) r = - inc B r := by
  constructor
  · have h := inc_shift_of_lt (B := B) (m := 1) hB hs
    simpa using h
  · have h := inc_shift_at (B := B) (m := 1) (r := r) hB ⟨0, rfl⟩
    simpa using h

theorem base_add_half {r u : ℕ} (hr : 6 ≤ r) :
    base (u + 2 ^ (r - 6)) = base u + 9 * 2 ^ r := by
  have hpow : (2 : ℕ) ^ r = 2 ^ 6 * 2 ^ (r - 6) := by
    rw [← pow_add]
    congr 1
    omega
  have h576 : 576 * 2 ^ (r - 6) = 9 * 2 ^ r := by
    rw [hpow]
    ring
  unfold base
  omega

theorem period_eq {r : ℕ} (hr : 6 ≤ r) :
    2 ^ (r - 5) = 2 ^ (r - 6) + 2 ^ (r - 6) := by
  have h : r - 5 = (r - 6) + 1 := by omega
  rw [h, pow_succ']
  ring

theorem sum_range_period {α : Type*} [AddCommMonoid α] {r : ℕ}
    (hr : 6 ≤ r) (f : ℕ → α) :
    ∑ u ∈ range (2 ^ (r - 5)), f u =
      ∑ u ∈ range (2 ^ (r - 6)), (f u + f (u + 2 ^ (r - 6))) := by
  rw [period_eq hr, Finset.sum_range_add, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro u _
  rw [add_comm (2 ^ (r - 6)) u]

/-- Counting form: `sum over one period of inc_r = 0`. -/
theorem sum_inc_r_eq_zero {r : ℕ} (hr : 6 ≤ r) :
    ∑ u ∈ range (2 ^ (r - 5)), inc (base u) r = 0 := by
  rw [sum_range_period hr]
  apply Finset.sum_eq_zero
  intro u _
  have h := inc_shift_at (B := base u) (m := 9) (r := r)
    (by unfold base; omega) ⟨4, rfl⟩
  rw [base_add_half hr, h]
  exact add_neg_cancel _

/-- Counting form: `sum over one period of inc_s * inc_r = 0`
for `6 <= s < r`. -/
theorem sum_inc_mul_eq_zero {r s : ℕ} (hr : 6 ≤ r) (_hs : 6 ≤ s)
    (hsr : s < r) :
    ∑ u ∈ range (2 ^ (r - 5)), inc (base u) s * inc (base u) r = 0 := by
  rw [sum_range_period hr]
  apply Finset.sum_eq_zero
  intro u _
  have hB : 1 ≤ base u := by unfold base; omega
  have hs' := inc_shift_of_lt (B := base u) (m := 9) hB hsr
  have hr' := inc_shift_at (B := base u) (m := 9) (r := r) hB ⟨4, rfl⟩
  rw [base_add_half hr, hs', hr']
  ring

/-- Counting form: for every history `h` of `inc_s`, `s < r`, the
number of `u` in one period with that history and `inc_r = 1` equals
the number with that history and `inc_r = -1`. -/
theorem card_history_eq {r : ℕ} (hr : 6 ≤ r) (h : ℕ → ℤ) :
    ((range (2 ^ (r - 5))).filter
        (fun u => (∀ s, s < r → inc (base u) s = h s) ∧
          inc (base u) r = 1)).card =
      ((range (2 ^ (r - 5))).filter
        (fun u => (∀ s, s < r → inc (base u) s = h s) ∧
          inc (base u) r = -1)).card := by
  rw [Finset.card_filter, Finset.card_filter,
    sum_range_period hr, sum_range_period hr]
  apply Finset.sum_congr rfl
  intro u _
  have hB : 1 ≤ base u := by unfold base; omega
  have hhist :
      (∀ s, s < r → inc (base (u + 2 ^ (r - 6))) s = h s) ↔
        (∀ s, s < r → inc (base u) s = h s) := by
    constructor <;> intro hh s hs
    · have h1 := hh s hs
      rw [base_add_half hr, inc_shift_of_lt hB hs] at h1
      exact h1
    · rw [base_add_half hr, inc_shift_of_lt hB hs]
      exact hh s hs
  have hflip : inc (base (u + 2 ^ (r - 6))) r = - inc (base u) r := by
    rw [base_add_half hr]
    exact inc_shift_at hB ⟨4, rfl⟩
  have key1 :
      (if (∀ s, s < r → inc (base (u + 2 ^ (r - 6))) s = h s) ∧
          inc (base (u + 2 ^ (r - 6))) r = 1 then 1 else 0) =
        (if (∀ s, s < r → inc (base u) s = h s) ∧
          inc (base u) r = -1 then 1 else 0) := by
    apply if_congr _ rfl rfl
    constructor
    · rintro ⟨hh, hv⟩
      exact ⟨hhist.mp hh, by omega⟩
    · rintro ⟨hh, hv⟩
      exact ⟨hhist.mpr hh, by omega⟩
  have key2 :
      (if (∀ s, s < r → inc (base u) s = h s) ∧
          inc (base u) r = 1 then 1 else 0) =
        (if (∀ s, s < r → inc (base (u + 2 ^ (r - 6))) s = h s) ∧
          inc (base (u + 2 ^ (r - 6))) r = -1 then 1 else 0) := by
    apply if_congr _ rfl rfl
    constructor
    · rintro ⟨hh, hv⟩
      exact ⟨hhist.mpr hh, by omega⟩
    · rintro ⟨hh, hv⟩
      exact ⟨hhist.mp hh, by omega⟩
  rw [key1, key2, add_comm]

/-- Counting form: exactly half of one period has `x_r` odd. -/
theorem card_odd_orbit_r {r : ℕ} (hr : 6 ≤ r) :
    ((range (2 ^ (r - 5))).filter
        (fun u => Odd (orbit (base u) r))).card = 2 ^ (r - 6) := by
  rw [Finset.card_filter, sum_range_period hr]
  have hsum : ∀ u ∈ range (2 ^ (r - 6)),
      (if Odd (orbit (base u) r) then 1 else 0) +
          (if Odd (orbit (base (u + 2 ^ (r - 6))) r) then 1 else 0) = 1 := by
    intro u _
    have hflip : Odd (orbit (base (u + 2 ^ (r - 6))) r) ↔
        ¬ Odd (orbit (base u) r) := by
      rw [base_add_half hr]
      exact odd_orbit_shift_at ⟨4, rfl⟩
    by_cases hx : Odd (orbit (base u) r) <;> simp [hx, hflip]
  refine Eq.trans (Finset.sum_congr rfl hsum) ?_
  simp

/-- Counting form: exactly half of one period has `y_r` odd. -/
theorem card_odd_orbit_y_r {r : ℕ} (hr : 6 ≤ r) :
    ((range (2 ^ (r - 5))).filter
        (fun u => Odd (orbit (9 * base u - 1) r))).card = 2 ^ (r - 6) := by
  rw [Finset.card_filter, sum_range_period hr]
  have hsum : ∀ u ∈ range (2 ^ (r - 6)),
      (if Odd (orbit (9 * base u - 1) r) then 1 else 0) +
          (if Odd (orbit (9 * base (u + 2 ^ (r - 6)) - 1) r)
            then 1 else 0) = 1 := by
    intro u _
    have hB : 1 ≤ base u := by unfold base; omega
    have hflip : Odd (orbit (9 * base (u + 2 ^ (r - 6)) - 1) r) ↔
        ¬ Odd (orbit (9 * base u - 1) r) := by
      rw [base_add_half hr, nine_shift (m := 9) hB]
      have h := odd_orbit_shift_at (a := 9 * base u - 1) (m := 9 * 9)
        (r := r) ⟨40, rfl⟩
      exact h
    by_cases hx : Odd (orbit (9 * base u - 1) r) <;> simp [hx, hflip]
  refine Eq.trans (Finset.sum_congr rfl hsum) ?_
  simp

end QBPairingMartingale
