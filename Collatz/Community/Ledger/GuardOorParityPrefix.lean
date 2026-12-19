import Mathlib

/-!
# Guard forces an oor parity prefix

For `n(k) = 39 + 576k` and `t(k) = 17 + 243k` we have
`27 * n(k) + 35 = 64 * t(k)`.  Under the shortcut map
`T(2m) = m`, `T(2m+1) = 3m + 2`, the orbit of `n(k)` begins
odd, odd, odd, even, reaching `67 + 972k = 4 * t(k) - 1` after four
steps.  If `2 ^ L ∣ t(k)` then that value is `2 ^ (L+2) * s - 1`, and
the next `L + 2` inputs are all odd: each odd step sends
`2 ^ (a+1) * s - 1` to `2 ^ a * (3s) - 1`.  So the first `L + 6`
parities are `OOOE` followed by `L + 2` odds, with `L + 5` odd inputs
and one even input; the exact height multiplier over the prefix is
`3 ^ (L+5) / 2 ^ (L+6) > 1`.

Note: `oorWitness` and `size` do not occur in the current LEDGER.md,
so the oorWitness guarantee in the part goal is not stated here; this
file formalizes the identity, the forced prefix, and the exact
multiplier inequality that such a guarantee would consume.
-/

namespace GuardOorParityPrefix

/-- The shortcut Collatz map. -/
def T (x : ℕ) : ℕ := if Even x then x / 2 else (3 * x + 1) / 2

theorem guard_identity (k : ℕ) :
    27 * (39 + 576 * k) + 35 = 64 * (17 + 243 * k) := by ring

theorem T_odd {x : ℕ} (hx : Odd x) : T x = (3 * x + 1) / 2 := by
  unfold T
  rw [ite_eq_right (Nat.not_even_iff_odd.mpr hx)]

theorem T_even {x : ℕ} (hx : Even x) : T x = x / 2 := by
  unfold T
  rw [ite_eq_left hx]

/-- The first four shortcut steps on the guard family: OOOE. -/
theorem first_four (k : ℕ) :
    Odd (39 + 576 * k) ∧ Odd (T (39 + 576 * k)) ∧
    Odd (T^[2] (39 + 576 * k)) ∧ Even (T^[3] (39 + 576 * k)) ∧
    T^[4] (39 + 576 * k) = 67 + 972 * k := by
  have h1 : T (39 + 576 * k) = 59 + 864 * k := by
    rw [T_odd (Nat.odd_iff.mpr (by omega))]; omega
  have h2 : T (59 + 864 * k) = 89 + 1296 * k := by
    rw [T_odd (Nat.odd_iff.mpr (by omega))]; omega
  have h3 : T (89 + 1296 * k) = 134 + 1944 * k := by
    rw [T_odd (Nat.odd_iff.mpr (by omega))]; omega
  have h4 : T (134 + 1944 * k) = 67 + 972 * k := by
    rw [T_even (Nat.even_iff.mpr (by omega))]; omega
  refine ⟨Nat.odd_iff.mpr (by omega), ?_, ?_, ?_, ?_⟩
  · rw [h1]; exact Nat.odd_iff.mpr (by omega)
  · rw [Function.iterate_succ_apply', Function.iterate_one, h1, h2]
    exact Nat.odd_iff.mpr (by omega)
  · rw [show (3:ℕ) = 2 + 1 from rfl, Function.iterate_succ_apply',
      show (2:ℕ) = 1 + 1 from rfl, Function.iterate_succ_apply',
      Function.iterate_one, h1, h2, h3]
    exact Nat.even_iff.mpr (by omega)
  · rw [show (4:ℕ) = 3 + 1 from rfl, Function.iterate_succ_apply',
      show (3:ℕ) = 2 + 1 from rfl, Function.iterate_succ_apply',
      show (2:ℕ) = 1 + 1 from rfl, Function.iterate_succ_apply',
      Function.iterate_one, h1, h2, h3, h4]


theorem odd_pow_sub_one {a s : ℕ} (hs : 0 < s) : Odd (2 ^ (a + 1) * s - 1) := by
  have hu : 0 < 2 ^ a * s := by positivity
  have hform : 2 ^ (a + 1) * s = 2 * (2 ^ a * s) := by
    rw [pow_succ]; ring
  rw [hform]
  exact ⟨2 ^ a * s - 1, by omega⟩

/-- One odd step on `2 ^ (a+1) * s - 1` (with `s > 0`). -/
theorem T_pow_sub_one {a s : ℕ} (hs : 0 < s) :
    T (2 ^ (a + 1) * s - 1) = 2 ^ a * (3 * s) - 1 := by
  have hu : 0 < 2 ^ a * s := by positivity
  have hform : 2 ^ (a + 1) * s = 2 * (2 ^ a * s) := by
    rw [pow_succ]; ring
  have hodd : Odd (2 ^ (a + 1) * s - 1) := by
    rw [hform]; exact Nat.odd_iff.mpr (by omega)
  rw [T_odd hodd, hform]
  have h3 : 2 ^ a * (3 * s) = 3 * (2 ^ a * s) := by ring
  rw [h3]
  have hnum : 3 * (2 * (2 ^ a * s) - 1) + 1 = 2 * (3 * (2 ^ a * s) - 1) := by omega
  rw [hnum, Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]

/-- The forced odd run: starting from `2 ^ (L+2) * s - 1`, the first
`L + 2` inputs are odd, with the exact iterate formula. -/
theorem odd_run (L s : ℕ) (hs : 0 < s) :
    ∀ j ≤ L + 2, T^[j] (2 ^ (L + 2) * s - 1) = 2 ^ (L + 2 - j) * (3 ^ j * s) - 1 ∧
      (j < L + 2 → Odd (T^[j] (2 ^ (L + 2) * s - 1))) := by
  intro j
  induction j with
  | zero =>
      intro _
      constructor
      · simp
      · intro _
        simp only [Function.iterate_zero, id_eq]
        have : L + 2 = (L + 1) + 1 := by ring
        rw [this]
        exact odd_pow_sub_one hs
  | succ j ih =>
      intro hj
      have hj' : j ≤ L + 2 := by omega
      obtain ⟨hform, _⟩ := ih hj'
      have hstep : T^[j + 1] (2 ^ (L + 2) * s - 1)
          = T (2 ^ (L + 2 - j) * (3 ^ j * s) - 1) := by
        rw [Function.iterate_succ_apply', hform]
      have ha : L + 2 - j = (L + 1 - j) + 1 := by omega
      constructor
      · rw [hstep, ha, T_pow_sub_one (by positivity)]
        have hexp : L + 2 - (j + 1) = L + 1 - j := by omega
        rw [hexp, pow_succ]
        congr 1
        ring
      · intro hjj
        rw [hstep, ha, T_pow_sub_one (by positivity)]
        obtain ⟨a, ha2⟩ : ∃ a, L + 1 - j = a + 1 := ⟨L - j, by omega⟩
        rw [ha2]
        exact odd_pow_sub_one (by positivity)

/-- Main statement: if `2 ^ L ∣ 17 + 243k`, the orbit of `39 + 576k`
has parities OOOE followed by `L + 2` odds. -/
theorem guard_forces_prefix (k L : ℕ) (hL : 2 ^ L ∣ 17 + 243 * k) :
    Odd (39 + 576 * k) ∧ Odd (T (39 + 576 * k)) ∧
    Odd (T^[2] (39 + 576 * k)) ∧ Even (T^[3] (39 + 576 * k)) ∧
    ∀ j < L + 2, Odd (T^[4 + j] (39 + 576 * k)) := by
  obtain ⟨s, hs⟩ := hL
  have hspos : 0 < s := by
    rcases Nat.eq_zero_or_pos s with h | h
    · simp [h] at hs
    · exact h
  obtain ⟨h0, h1, h2, h3, h4⟩ := first_four k
  refine ⟨h0, h1, h2, h3, ?_⟩
  intro j hj
  have hval : T^[4] (39 + 576 * k) = 2 ^ (L + 2) * s - 1 := by
    rw [h4]
    have : 67 + 972 * k = 4 * (17 + 243 * k) - 1 := by omega
    rw [this, hs]
    congr 1
    rw [pow_add]
    ring
  have hsplit : T^[4 + j] (39 + 576 * k) = T^[j] (T^[4] (39 + 576 * k)) := by
    rw [add_comm 4 j, Function.iterate_add_apply]
  rw [hsplit, hval]
  exact (odd_run L s hspos j (by omega)).2 hj

/-- Exact height multiplier over the forced prefix exceeds 1:
`2 ^ (L + 6) < 3 ^ (L + 5)` for every `L`. -/
theorem prefix_multiplier_gt_one (L : ℕ) : 2 ^ (L + 6) < 3 ^ (L + 5) := by
  induction L with
  | zero => norm_num
  | succ L ih =>
      have h1 : 2 ^ (L + 1 + 6) = 2 * 2 ^ (L + 6) := by
        rw [show L + 1 + 6 = (L + 6) + 1 by ring, pow_succ]; ring
      have h2 : 3 ^ (L + 1 + 5) = 3 * 3 ^ (L + 5) := by
        rw [show L + 1 + 5 = (L + 5) + 1 by ring, pow_succ]; ring
      rw [h1, h2]
      omega

end GuardOorParityPrefix
