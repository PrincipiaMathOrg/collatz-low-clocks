import Collatz.Ledger.TriplingLowerPositiveAffine

/-! Three period-177147 clock-17 pure-grade reversals (findings note `n-0527499fdb`).

For each of the three classes below, with `B = B₀ + 102036672 * n` and
`C = C₀ + 75497472 * n`, both arms of the opposite-arm reversal hold at clock 17:
`T^[17] C = 9 * B - 1` and `T^[17] (9 * C - 1) = B`, with `0 < C < B`,
`C % 9 = 1`, `B % 576 = 244`, hence `81000 * C < 81000 * B` at the original
wallet `W₁(x) = 81000 * x` only (no successor-rank `81 * C` claim).
Both input slopes are multiples of `2^17`, so the parity words are uniform in `n`
and each arm is a `TriplingLowerAffineForm.Joins` checked by `decide +kernel`.

Physical membership: for `t = t₀ + 177147 * u`, the pure grade
`B = 2 ^ (812 + 66 * t) - 12` lies in the corresponding `B` progression.
Note the exact congruence: modulo `102036672 = 2^6 * 3^13`,
`2 ^ (66 * 177147) = 58989952` (which is `0` mod `64` and `1` mod `3^13`),
not `1`; the conclusion holds because `B₀ + 12` is divisible by `64` and is
fixed by that multiplier. -/

namespace CollatzConjecture.PureGradeClock17Reversals

open private iterate_value from Collatz.Ledger.TriplingLowerPositiveAffine

private theorem joinEq {a b : TriplingLowerAffineForm} {i j : ℕ} (join : a.Joins b i j)
    (t : ℕ) :
    shortcutStep^[i] (a.value t) = shortcutStep^[j] (b.value t) := by
  obtain ⟨left, right, head, rate⟩ := join
  rw [iterate_value a i t left, iterate_value b j t right, head, rate]

private theorem arm {x₀ xs y₀ ys : ℕ}
    (h : (⟨x₀, xs⟩ : TriplingLowerAffineForm).Joins ⟨y₀, ys⟩ 17 0) (n : ℕ) :
    shortcutStep^[17] (x₀ + xs * n) = y₀ + ys * n := by
  simpa [TriplingLowerAffineForm.value] using joinEq h n

/-- Class 1: `t = 162029 + 177147 * u`, words `11111011111101001` / `01101000111101010`. -/
theorem reversal_162029 (n : ℕ) :
    shortcutStep^[17] (9767071 + 75497472 * n) = 9 * (13200436 + 102036672 * n) - 1 ∧
    shortcutStep^[17] (9 * (9767071 + 75497472 * n) - 1) = 13200436 + 102036672 * n ∧
    0 < 9767071 + 75497472 * n ∧
    9767071 + 75497472 * n < 13200436 + 102036672 * n ∧
    (9767071 + 75497472 * n) % 9 = 1 ∧
    (13200436 + 102036672 * n) % 576 = 244 ∧
    81000 * (9767071 + 75497472 * n) < 81000 * (13200436 + 102036672 * n) := by
  have h₁ := arm (x₀ := 9767071) (xs := 75497472) (y₀ := 118803923) (ys := 918330048)
    (by decide +kernel) n
  have h₂ := arm (x₀ := 87903638) (xs := 679477248) (y₀ := 13200436) (ys := 102036672)
    (by decide +kernel) n
  refine ⟨by omega, ?_, by omega, by omega, by omega, by omega, by omega⟩
  have e : 9 * (9767071 + 75497472 * n) - 1 = 87903638 + 679477248 * n := by omega
  rw [e]
  exact h₂

/-- Class 2: `t = 42311 + 177147 * u`, words `11110111111101001` / `01100100111101010`. -/
theorem reversal_42311 (n : ℕ) :
    shortcutStep^[17] (65242351 + 75497472 * n) = 9 * (88176628 + 102036672 * n) - 1 ∧
    shortcutStep^[17] (9 * (65242351 + 75497472 * n) - 1) = 88176628 + 102036672 * n ∧
    0 < 65242351 + 75497472 * n ∧
    65242351 + 75497472 * n < 88176628 + 102036672 * n ∧
    (65242351 + 75497472 * n) % 9 = 1 ∧
    (88176628 + 102036672 * n) % 576 = 244 ∧
    81000 * (65242351 + 75497472 * n) < 81000 * (88176628 + 102036672 * n) := by
  have h₁ := arm (x₀ := 65242351) (xs := 75497472) (y₀ := 793589651) (ys := 918330048)
    (by decide +kernel) n
  have h₂ := arm (x₀ := 587181158) (xs := 679477248) (y₀ := 88176628) (ys := 102036672)
    (by decide +kernel) n
  refine ⟨by omega, ?_, by omega, by omega, by omega, by omega, by omega⟩
  have e : 9 * (65242351 + 75497472 * n) - 1 = 587181158 + 679477248 * n := by omega
  rw [e]
  exact h₂

/-- Class 3: `t = 119342 + 177147 * u`, words `10111111111101001` / `00001111111100010`. -/
theorem reversal_119342 (n : ℕ) :
    shortcutStep^[17] (35830441 + 75497472 * n) = 9 * (48425716 + 102036672 * n) - 1 ∧
    shortcutStep^[17] (9 * (35830441 + 75497472 * n) - 1) = 48425716 + 102036672 * n ∧
    0 < 35830441 + 75497472 * n ∧
    35830441 + 75497472 * n < 48425716 + 102036672 * n ∧
    (35830441 + 75497472 * n) % 9 = 1 ∧
    (48425716 + 102036672 * n) % 576 = 244 ∧
    81000 * (35830441 + 75497472 * n) < 81000 * (48425716 + 102036672 * n) := by
  have h₁ := arm (x₀ := 35830441) (xs := 75497472) (y₀ := 435831443) (ys := 918330048)
    (by decide +kernel) n
  have h₂ := arm (x₀ := 322473968) (xs := 679477248) (y₀ := 48425716) (ys := 102036672)
    (by decide +kernel) n
  refine ⟨by omega, ?_, by omega, by omega, by omega, by omega, by omega⟩
  have e : 9 * (35830441 + 75497472 * n) - 1 = 322473968 + 679477248 * n := by omega
  rw [e]
  exact h₂

/-- Physical membership, generic form. The base congruence and the fixing
identity are the two `decide +kernel` inputs at each instantiation. -/
private theorem physical_of {t₀ B₀ : ℕ}
    (hbase : (2 : ZMod 102036672) ^ (812 + 66 * t₀) = B₀ + 12)
    (hfix : (58989952 : ZMod 102036672) * (B₀ + 12) = B₀ + 12)
    (hB₀ : B₀ + 12 ≤ 2 ^ 27) (u : ℕ) :
    ∃ n, 2 ^ (812 + 66 * (t₀ + 177147 * u)) - 12 = B₀ + 102036672 * n := by
  have hpow : (2 : ZMod 102036672) ^ (66 * 177147) = 58989952 := by decide +kernel
  have hmul : ∀ u : ℕ, (58989952 : ZMod 102036672) ^ u * (B₀ + 12) = B₀ + 12 := by
    intro u
    induction u with
    | zero => simp
    | succ u ih =>
      rw [pow_succ', mul_assoc, ih]
      exact hfix
  have hz : (2 : ZMod 102036672) ^ (812 + 66 * (t₀ + 177147 * u)) = B₀ + 12 := by
    have hexp : 812 + 66 * (t₀ + 177147 * u) = (812 + 66 * t₀) + (66 * 177147) * u := by ring
    rw [hexp, pow_add, pow_mul, hpow, hbase, mul_comm]
    exact hmul u
  have hmodeq : 2 ^ (812 + 66 * (t₀ + 177147 * u)) ≡ B₀ + 12 [MOD 102036672] := by
    have h := (ZMod.natCast_eq_natCast_iff _ _ _).mp (by exact_mod_cast hz)
    exact h
  have hge : B₀ + 12 ≤ 2 ^ (812 + 66 * (t₀ + 177147 * u)) := by
    refine le_trans hB₀ ?_
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hsub : 2 ^ (812 + 66 * (t₀ + 177147 * u)) - 12 ≡ B₀ [MOD 102036672] := by
    have h := hmodeq
    rw [show 2 ^ (812 + 66 * (t₀ + 177147 * u)) =
        (2 ^ (812 + 66 * (t₀ + 177147 * u)) - 12) + 12 by omega] at h
    exact Nat.ModEq.add_right_cancel' 12 h
  have hdvd : 102036672 ∣ (2 ^ (812 + 66 * (t₀ + 177147 * u)) - 12) - B₀ :=
    (Nat.modEq_iff_dvd' (by omega)).mp hsub.symm
  obtain ⟨n, hn⟩ := hdvd
  exact ⟨n, by omega⟩

theorem physical_162029 (u : ℕ) :
    ∃ n, 2 ^ (812 + 66 * (162029 + 177147 * u)) - 12 = 13200436 + 102036672 * n :=
  physical_of (by decide +kernel) (by decide +kernel) (by norm_num) u

theorem physical_42311 (u : ℕ) :
    ∃ n, 2 ^ (812 + 66 * (42311 + 177147 * u)) - 12 = 88176628 + 102036672 * n :=
  physical_of (by decide +kernel) (by decide +kernel) (by norm_num) u

theorem physical_119342 (u : ℕ) :
    ∃ n, 2 ^ (812 + 66 * (119342 + 177147 * u)) - 12 = 48425716 + 102036672 * n :=
  physical_of (by decide +kernel) (by decide +kernel) (by norm_num) u

/-- The reversal applies at every pure grade in class 1. -/
theorem physical_reversal_162029 (u : ℕ) :
    ∃ n, 2 ^ (812 + 66 * (162029 + 177147 * u)) - 12 = 13200436 + 102036672 * n ∧
      shortcutStep^[17] (9767071 + 75497472 * n) = 9 * (13200436 + 102036672 * n) - 1 ∧
      shortcutStep^[17] (9 * (9767071 + 75497472 * n) - 1) = 13200436 + 102036672 * n ∧
      9767071 + 75497472 * n < 13200436 + 102036672 * n := by
  obtain ⟨n, hn⟩ := physical_162029 u
  exact ⟨n, hn, (reversal_162029 n).1, (reversal_162029 n).2.1, (reversal_162029 n).2.2.2.1⟩

/-- The reversal applies at every pure grade in class 2. -/
theorem physical_reversal_42311 (u : ℕ) :
    ∃ n, 2 ^ (812 + 66 * (42311 + 177147 * u)) - 12 = 88176628 + 102036672 * n ∧
      shortcutStep^[17] (65242351 + 75497472 * n) = 9 * (88176628 + 102036672 * n) - 1 ∧
      shortcutStep^[17] (9 * (65242351 + 75497472 * n) - 1) = 88176628 + 102036672 * n ∧
      65242351 + 75497472 * n < 88176628 + 102036672 * n := by
  obtain ⟨n, hn⟩ := physical_42311 u
  exact ⟨n, hn, (reversal_42311 n).1, (reversal_42311 n).2.1, (reversal_42311 n).2.2.2.1⟩

/-- The reversal applies at every pure grade in class 3. -/
theorem physical_reversal_119342 (u : ℕ) :
    ∃ n, 2 ^ (812 + 66 * (119342 + 177147 * u)) - 12 = 48425716 + 102036672 * n ∧
      shortcutStep^[17] (35830441 + 75497472 * n) = 9 * (48425716 + 102036672 * n) - 1 ∧
      shortcutStep^[17] (9 * (35830441 + 75497472 * n) - 1) = 48425716 + 102036672 * n ∧
      35830441 + 75497472 * n < 48425716 + 102036672 * n := by
  obtain ⟨n, hn⟩ := physical_119342 u
  exact ⟨n, hn, (reversal_119342 n).1, (reversal_119342 n).2.1, (reversal_119342 n).2.2.2.1⟩

#print axioms reversal_162029
#print axioms reversal_42311
#print axioms reversal_119342
#print axioms physical_reversal_162029
#print axioms physical_reversal_42311
#print axioms physical_reversal_119342

end CollatzConjecture.PureGradeClock17Reversals
