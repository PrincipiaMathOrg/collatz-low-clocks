import Collatz.Community.Ledger.RidoutOfAbc
import Collatz.Community.Ledger.AbcWhiteChain

/-!
# `abc_explicit` (lsernau) ⇒ `Released.Statement` (Alpöge) ⇒ DB′ ⇒ white count → ∞

`CollatzConjecture.Ledger.RidoutOfAbc.AbcExplicit` is a verbatim copy of lsernau/abc-lean
`Statements.abc_explicit`: `c ≤ exp (2^2^(12n+89)) · rad(abc)^(1+1/(n+1))`.
`Collatz.AbcChain.Released.Statement` is the released abc statement with constant
`tower 3 (12n+90) = 2^2^2^(12n+90)`, consumed by `dbPrime_of_abc`, `white_tendsto_of_abc`,
`run_growth_of_abc`. Since `exp (2^2^m) ≤ 4^(2^2^m) = 2^(2^(2^m+1)) ≤ 2^2^2^(m+1)`, the first
implies the second (`released_of_abcExplicit`), so the whole abc chain on the ledger runs from
`AbcExplicit` alone.

Remark (not formalised): `RidoutStatement` (`RidoutDepthBound.lean`) is Ridout's theorem for every
real algebraic `ξ` and every pair of finite prime sets; it is not a consequence of the
`2^e σ − k 3^f` bound `ridout_of_abcAt`, which only covers `ξ = 1`, `S₁ = {2}`, `S₂ = {3}` in
effective form. The `ξ = 1` case is all `dbPrime_of_ridout` uses; here it is bypassed.
-/

set_option autoImplicit false

namespace Collatz.AbcChain

open CollatzConjecture.Ledger.RidoutOfAbc Released.AbcStatement UniqueFactorizationMonoid

theorem abcExplicit_tower_three (x : ℕ) : tower 3 x = 2 ^ 2 ^ 2 ^ x := rfl

/-- `exp (2^2^m) ≤ 2^2^2^(m+1)`. -/
theorem abcExplicit_exp_le_tower (m : ℕ) :
    Real.exp (2 ^ 2 ^ m) ≤ ((tower 3 (m + 1) : ℕ) : ℝ) := by
  rw [abcExplicit_tower_three]
  set N : ℕ := 2 ^ 2 ^ m with hN
  have hcast : ((2 : ℝ) ^ 2 ^ m) = (N : ℝ) := by rw [hN]; push_cast; ring
  rw [hcast, ← Real.exp_one_pow]
  have h1 : Real.exp 1 ^ N ≤ (4 : ℝ) ^ N := by
    apply pow_le_pow_left₀ (Real.exp_pos 1).le
    linarith [Real.exp_one_lt_d9]
  have h2 : (4 : ℝ) ^ N = ((2 ^ (2 * N) : ℕ) : ℝ) := by
    push_cast; rw [pow_mul]; norm_num
  have h3 : 2 * N ≤ 2 ^ 2 ^ (m + 1) := by
    rw [hN, pow_succ, pow_mul]
    have : 2 ≤ 2 ^ 2 ^ m := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ 2 ^ m := Nat.pow_le_pow_right (by norm_num) Nat.one_le_two_pow
    calc 2 * 2 ^ 2 ^ m ≤ 2 ^ 2 ^ m * 2 ^ 2 ^ m := Nat.mul_le_mul_right _ this
      _ = (2 ^ 2 ^ m) ^ 2 := by ring
  have h4 : (2 ^ (2 * N) : ℕ) ≤ 2 ^ 2 ^ 2 ^ (m + 1) := Nat.pow_le_pow_right (by norm_num) h3
  calc Real.exp 1 ^ N ≤ (4 : ℝ) ^ N := h1
    _ = ((2 ^ (2 * N) : ℕ) : ℝ) := h2
    _ ≤ _ := by exact_mod_cast h4

/-- **Bridge.** lsernau's `abc_explicit` implies the released abc statement. -/
theorem released_of_abcExplicit (h : AbcExplicit) : Released.Statement := by
  intro n a b c ha hb hcop habc
  have key := h n ha hb hcop habc
  have hrad : (naturalRadical (a * b * c) : ℕ) = radical (a * b * c) :=
    (Nat.radical_eq_prod_primeFactors).symm
  rw [hrad]
  have hK : Real.exp (2 ^ 2 ^ (12 * n + 89)) ≤ ((tower 3 (12 * n + 90) : ℕ) : ℝ) :=
    abcExplicit_exp_le_tower (12 * n + 89)
  have hR : (0 : ℝ) ≤ ((radical (a * b * c) : ℕ) : ℝ) ^ (1 + 1 / ((n : ℝ) + 1)) :=
    Real.rpow_nonneg (Nat.cast_nonneg _) _
  calc (c : ℝ) ≤ Real.exp (2 ^ 2 ^ (12 * n + 89)) *
        ((radical (a * b * c) : ℕ) : ℝ) ^ (1 + 1 / ((n : ℝ) + 1)) := key
    _ ≤ _ := mul_le_mul_of_nonneg_right hK hR

/-- **DB′ from `abc_explicit` alone**, with constant `tower 3 (12n+90)`. -/
theorem dbPrimeAt_of_abcExplicit (h : AbcExplicit) (n : ℕ) : DBPrimeAt n (abcConst n) :=
  dbPrimeAt_of_abc (released_of_abcExplicit h) n

theorem dbPrime_of_abcExplicit (h : AbcExplicit) : DBPrime :=
  dbPrime_of_abc (released_of_abcExplicit h)

/-- **White count → ∞ from `abc_explicit` alone.** -/
theorem white_tendsto_of_abcExplicit (h : AbcExplicit) (s : ℤ) (hs : Odd s) (c₀ : ℕ) :
    ∃ W : ℕ → ℕ, Filter.Tendsto W Filter.atTop Filter.atTop ∧
      ∀ L (p : BlockPath s), p.AtLevel c₀ L → W L ≤ p.whiteCount :=
  white_tendsto_of_abc (released_of_abcExplicit h) s hs c₀

end Collatz.AbcChain
