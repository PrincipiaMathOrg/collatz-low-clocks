import Mathlib
import Collatz.Community.Ledger.GateGainCore

/-!
# Terminal v2=9 formulas / positive-shadow odd budget (abstract core)

Part `lean-40c8eeff30fb`, from note `n-2a8ebe829a`, building on the
landed `GateGainCore` gain arithmetic.  Abstract inequality/formula
core of the uniform Book-path exclusions for the v2=9 receipt,
toward `Q(B)` on row 314 and `noDivergentOrbit`/`noNontrivialCycle`:

* Penultimate exponent: `3k ≤ K`, `K ≤ k + 2 + j`, `j + 3 ≤ 2k`
  is impossible; hence for `K = 243 + 324m` every terminal edge
  has `k ≥ 82`, contradicting the three-successor bound `k ≤ 9`.
* Negative-shadow gap: for `N ≥ 2`, `0 ≤ δ ≤ 10`,
  `δ / 3^(3N) + 1 / 2^(3N+1) < 1 / 3^N`, so the one-gate gain bound
  cannot cross a negative shadow at `k ≤ N = K/3`.
* Terminal gain: for `5 ≤ δ ≤ 10`, `ε ≤ 2`, `K_A, K_l ≥ 20`,
  `δ/3^8 - δ/3^K_A - ε/3^K_l > 1 / 2^(K_A+1)`, so a single gate
  cannot supply the witness-none predecessor gain.
* Terminal placement formulas: `729c + 62 = 2^t X` gives
  `c = (2^t X - 62) / 729`; `F = 9 * 2^(t+9-J)` is `18 * 2^t`
  for `J = 8` and `9 * 2^t` for `J = 9`; the exact clocks are
  `t = 702 + 4374m` (`J = 8`) and `t = 703 + 4374m` (`J = 9`).

NOT proved here (explicit remaining): the four six-step boundary
values, positive integral inverse-odd phase, `1 ↔ 2` / `3→5→8→4→2`
tail classification, first-placement classification, and the
predecessor rigidity/sponsor exclusion.  Collatz is not proved.
-/

namespace TerminalV2NineCore

/-- Positive-shadow odd budget contradiction: `k ≤ K/3` is
incompatible with `K ≤ k + 2 + j` and `j ≤ 2k - 3`. -/
theorem penultimate_not_le {k K j : ℕ}
    (hk : 3 * k ≤ K) (hK : K ≤ k + 2 + j) (hj : j + 3 ≤ 2 * k) :
    False := by
  omega

/-- Every terminal edge into the first-placement target
`K = 243 + 324m` starts at exponent `k ≥ 82`, given the
penultimate exclusion `¬ 3k ≤ K`. -/
theorem penultimate_ge_82 {k m : ℕ} (hk : ¬ 3 * k ≤ 243 + 324 * m) :
    82 ≤ k := by
  omega

/-- Three-successor completions need `k ≤ 9`, contradicting
`k ≥ 82`. -/
theorem no_three_successor {k : ℕ} (h1 : 82 ≤ k) (h2 : k ≤ 9) :
    False := by
  omega

/-- Negative-shadow gap exceeds the one-gate gain budget. -/
theorem neg_shadow_gap {N : ℕ} {δ : ℚ}
    (hN : 2 ≤ N) (hδ0 : 0 ≤ δ) (hδ : δ ≤ 10) :
    δ / 3 ^ (3 * N) + 1 / 2 ^ (3 * N + 1) < 1 / 3 ^ N := by
  have h3N : (0 : ℚ) < 3 ^ (3 * N) := by positivity
  have hδ' : δ / 3 ^ (3 * N) ≤ (10 : ℚ) / 3 ^ (3 * N) := by
    gcongr
  have h9 : (1 / 9 : ℚ) ^ N ≤ 1 / 81 := by
    rw [div_pow, one_pow]
    apply one_div_le_one_div_of_le (by norm_num)
    calc (81 : ℚ) = 9 ^ 2 := by norm_num
      _ ≤ 9 ^ N := pow_le_pow_right₀ (by norm_num) hN
  have h10 : (10 : ℚ) / 3 ^ (3 * N) ≤ (10 / 81) * (1 / 3 ^ N) := by
    have e1 : (10 : ℚ) / 3 ^ (3 * N) = 10 * (1 / 3) ^ N * (1 / 9) ^ N := by
      rw [pow_mul]
      norm_num [div_pow, ← mul_pow]
      field_simp
      rw [← mul_pow]
      norm_num
    calc (10 : ℚ) / 3 ^ (3 * N) = 10 * (1 / 3) ^ N * (1 / 9) ^ N := e1
      _ ≤ (10 / 81) * (1 / 3 ^ N) := by
          have hbound := mul_le_mul_of_nonneg_left h9
            (show (0 : ℚ) ≤ 10 * (1 / 3) ^ N by positivity)
          have e2 : (10 : ℚ) * (1 / 3) ^ N * (1 / 81) =
              (10 / 81) * (1 / 3 ^ N) := by
            rw [div_pow, one_pow]
            ring
          linarith [hbound]
  have h2 : (1 : ℚ) / 2 ^ (3 * N + 1) < (1 / 2) * (1 / 3 ^ N) := by
    have e2 : (1 : ℚ) / 2 ^ (3 * N + 1) = (1 / 2) * (1 / 8) ^ N := by
      rw [pow_succ, pow_mul]
      norm_num [div_pow]
    calc (1 : ℚ) / 2 ^ (3 * N + 1) = (1 / 2) * (1 / 8) ^ N := e2
      _ < (1 / 2) * (1 / 3 ^ N) := by
          have hlt : (1 / 8 : ℚ) ^ N < (1 / 3) ^ N :=
            pow_lt_pow_left₀ (by norm_num) (by norm_num) (by omega)
          have e4 : (1 / 2 : ℚ) * (1 / 3 ^ N) = (1 / 2) * (1 / 3) ^ N := by
            rw [div_pow, one_pow]
          rw [e4]
          linarith [hlt]
  have hmain : (10 / 81 : ℚ) * (1 / 3 ^ N) + (1 / 2) * (1 / 3 ^ N) <
      1 / 3 ^ N := by
    have hpos : (0 : ℚ) < 1 / 3 ^ N := by positivity
    linarith
  linarith [hδ', h10, h2, hmain]

/-- Terminal witness-none gain exceeds the single-gate bound. -/
theorem terminal_gain_gt {δ ε : ℚ} {KA Kl : ℕ}
    (hδ : 5 ≤ δ) (hδ' : δ ≤ 10) (hε : ε ≤ 2)
    (hKA : 20 ≤ KA) (hKl : 20 ≤ Kl) :
    1 / 2 ^ (KA + 1) < δ / 3 ^ 8 - δ / 3 ^ KA - ε / 3 ^ Kl := by
  have h1 : δ / 3 ^ KA ≤ 10 / 3 ^ 20 := by
    have hpow : (3 : ℚ) ^ 20 ≤ 3 ^ KA :=
      pow_le_pow_right₀ (by norm_num) hKA
    calc δ / 3 ^ KA ≤ 10 / 3 ^ KA := by gcongr
      _ ≤ 10 / 3 ^ 20 := by gcongr
  have h2 : ε / 3 ^ Kl ≤ 2 / 3 ^ 20 := by
    have hpow : (3 : ℚ) ^ 20 ≤ 3 ^ Kl :=
      pow_le_pow_right₀ (by norm_num) hKl
    calc ε / 3 ^ Kl ≤ 2 / 3 ^ Kl := by gcongr
      _ ≤ 2 / 3 ^ 20 := by gcongr
  have h3 : (1 : ℚ) / 2 ^ (KA + 1) ≤ 1 / 2 ^ 21 := by
    apply one_div_le_one_div_of_le (by positivity)
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have h4 : (5 : ℚ) / 3 ^ 8 ≤ δ / 3 ^ 8 :=
    div_le_div_of_nonneg_right hδ (by positivity)
  norm_num at h1 h2 h3 h4 ⊢
  linarith

/-- Terminal placement constant formula. -/
theorem terminal_c {c X : ℚ} {t : ℕ} (h : 729 * c + 62 = 2 ^ t * X) :
    c = (2 ^ t * X - 62) / 729 := by
  linarith

/-- Terminal fee formula, `J = 8`. -/
theorem terminal_F_J8 (t : ℕ) :
    9 * 2 ^ (t + 9 - 8) = 18 * 2 ^ t := by
  have : t + 9 - 8 = t + 1 := by omega
  rw [this, pow_succ]
  ring

/-- Terminal fee formula, `J = 9`. -/
theorem terminal_F_J9 (t : ℕ) :
    9 * 2 ^ (t + 9 - 9) = 9 * 2 ^ t := by
  have : t + 9 - 9 = t := by omega
  rw [this]

/-- Exact terminal clocks: `694 + J` gives `702`/`703`. -/
theorem terminal_clocks (m : ℕ) :
    694 + 8 + 4374 * m = 702 + 4374 * m ∧
    694 + 9 + 4374 * m = 703 + 4374 * m := by
  constructor <;> ring

/-- Lower endpoint exponent arithmetic. -/
theorem lower_exponent (m : ℕ) :
    354 + 2187 * m ≥ 354 ∧ 332 + 324 * m ≥ 332 := by
  constructor <;> omega

end TerminalV2NineCore
