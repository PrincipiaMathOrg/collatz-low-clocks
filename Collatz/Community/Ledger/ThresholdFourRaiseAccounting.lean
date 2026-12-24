import Mathlib

/-! Raise accounting and LTE raise valuation for the threshold-4 strategy (`lean-3915e302454d`,
spec in `n-db8d57a231` §§1-3, setup `n-ec82060109`).

State `(k, c)`, `β = -c/3^k > 0`, `ε = 3^{-k}`. In integers `b = -c = 3^k β > 0`, so
`v₂ b = v₂ β`. Moves: lower `(k+1, b) ↦ (k, (b + 3^k)/2)` (`β ↦ (3β+1)/2`, `b` odd), halve
`b ↦ b/2` (`1 ≤ v ≤ 3`), raise `b ↦ (3b + 3^k - 1)/2` (`β ↦ (3β+1-ε)/2`, `v ≥ 4`, `k` fixed).
"Lands at `v' ≥ 4`" is `16 ∣ b'`. Proved here: (1) `lower_bad_iff`; (2) `raise_count_eq` and
`raise_accounting` for an arbitrary valuation sequence; (3) `raise_odd`, `raise_two_mod_four`,
`raise_reenter` and the LTE value `v₂(3^k-1) = 2 + v₂ k` for even `k ≥ 2`; (4) the `δ` laws.
Not claimed: any frequency or drift bound, or same-clock transfer for unbounded grades. -/

namespace CollatzConjecture.ThresholdFourRaiseAccounting

/-! ### (1) Bad lowers -/

/-- A lower from `(k+1, b)` lands at `v' ≥ 4` iff `β ≡ 21 mod 32`, i.e. `b ≡ 21·3^(k+1)`. -/
theorem lower_bad_iff (k b : ℕ) (hb : b % 2 = 1) :
    16 ∣ (b + 3 ^ k) / 2 ↔ b % 32 = 21 * 3 ^ (k + 1) % 32 := by
  have ho : 3 ^ k % 2 = 1 := Nat.odd_iff.mp (Odd.pow (by decide))
  rw [pow_succ]
  generalize 3 ^ k = X at ho ⊢
  omega

/-! ### (3) LTE valuation of a raise -/

lemma three_pow_mod (k : ℕ) : (k % 4 = 0 ∧ 3 ^ k % 16 = 1) ∨ (k % 4 = 1 ∧ 3 ^ k % 16 = 3) ∨
    (k % 4 = 2 ∧ 3 ^ k % 16 = 9) ∨ (k % 4 = 3 ∧ 3 ^ k % 16 = 11) := by
  induction k with
  | zero => decide
  | succ k ih => rw [pow_succ]; generalize 3 ^ k = X at ih ⊢; omega

/-- Raise at odd `k`: `v' = 0`. -/
theorem raise_odd {k b : ℕ} (hb : 16 ∣ b) (hk : k % 2 = 1) : (3 * b + 3 ^ k - 1) / 2 % 2 = 1 := by
  have := three_pow_mod k
  generalize 3 ^ k = X at this ⊢
  omega

/-- Raise at `k ≡ 2 mod 4`: `v' = 2` exactly. -/
theorem raise_two_mod_four {k b : ℕ} (hb : 16 ∣ b) (hk : k % 4 = 2) :
    (3 * b + 3 ^ k - 1) / 2 % 8 = 4 := by
  have := three_pow_mod k
  generalize 3 ^ k = X at this ⊢
  omega

/-- A re-entering raise (`v ≥ 4` and `v' ≥ 4`) needs `4 ∣ k`. -/
theorem raise_reenter {k b : ℕ} (hb : 16 ∣ b) (h : 16 ∣ (3 * b + 3 ^ k - 1) / 2) : 4 ∣ k := by
  have := three_pow_mod k
  generalize 3 ^ k = X at this h
  omega

/-- LTE: `v₂(3^k - 1) = 2 + v₂ k` for even `k ≥ 2` (and `= 1` for odd `k`). -/
theorem lte_even {k : ℕ} (hk : k ≠ 0) (he : Even k) :
    multiplicity 2 (3 ^ k - 1) = 2 + multiplicity 2 k := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h := Nat.multiplicity_pow_two_sub_pow (x := 3) (y := 1) (by norm_num) (by norm_num)
    (by norm_num) hk he
  rw [one_pow, show (3 + 1 : ℕ) = 2 ^ 2 by norm_num, show (3 - 1 : ℕ) = 2 by norm_num,
    Nat.multiplicity_prime_pow, Nat.multiplicity_self (by norm_num)] at h
  omega

theorem lte_odd {k : ℕ} (hk : k % 2 = 1) : (3 ^ k - 1) % 4 = 2 := by
  have := three_pow_mod k
  generalize 3 ^ k = X at this ⊢
  omega

/-! ### (2) Raise accounting along any valuation sequence -/

/-- Number of `i < N` satisfying `p i`. -/
def cnt (p : ℕ → Prop) [DecidablePred p] (N : ℕ) : ℕ :=
  ∑ i ∈ Finset.range N, if p i then 1 else 0

/-- Exact charging identity: with `w` the valuation sequence, raises are steps with `w ≥ 4`.
Every raise after step `0` is preceded by a bad lower (`w = 0`), a re-entering raise, or a
non-strategy entry from `1 ≤ w ≤ 3` (forced steps). -/
theorem raise_count_eq (w : ℕ → ℕ) (N : ℕ) :
    cnt (fun j => 4 ≤ w j) (N + 1) =
      (if 4 ≤ w 0 then 1 else 0) + cnt (fun i => w i = 0 ∧ 4 ≤ w (i + 1)) N +
        cnt (fun i => 4 ≤ w i ∧ 4 ≤ w (i + 1)) N +
        cnt (fun i => (1 ≤ w i ∧ w i ≤ 3) ∧ 4 ≤ w (i + 1)) N := by
  induction N with
  | zero => simp only [cnt, zero_add, Finset.sum_range_one, Finset.range_zero, Finset.sum_empty, add_zero]
  | succ N ih =>
    unfold cnt at ih ⊢
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ]
    split_ifs <;> omega

/-- `R ≤ B + R4 + F + 1`, where `F` counts entries into `v ≥ 4` at the forced steps: outside
the forced steps a halve lowers the valuation by one. -/
theorem raise_accounting (w : ℕ → ℕ) (forced : ℕ → Prop) [DecidablePred forced] (N : ℕ)
    (hhalve : ∀ i, ¬ forced i → 1 ≤ w i → w i ≤ 3 → w (i + 1) + 1 = w i) :
    cnt (fun j => 4 ≤ w j) (N + 1) ≤
      cnt (fun i => w i = 0 ∧ 4 ≤ w (i + 1)) N + cnt (fun i => 4 ≤ w i ∧ 4 ≤ w (i + 1)) N +
        cnt forced N + 1 := by
  rw [raise_count_eq]
  have hF : cnt (fun i => (1 ≤ w i ∧ w i ≤ 3) ∧ 4 ≤ w (i + 1)) N ≤ cnt forced N := by
    unfold cnt
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases hf : forced i
    · simp only [hf, ite_true]; split_ifs <;> omega
    · have := hhalve i hf
      split_ifs <;> omega
  split_ifs <;> omega

/-- A halve lowers the valuation by exactly one. -/
theorem halve_val {b : ℕ} (h2 : 2 ∣ b) : multiplicity 2 (b / 2) = multiplicity 2 b - 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact Nat.multiplicity_div h2

/-! ### (4) `δ = β + 1 - ε` -/

theorem delta_raise (β ε : ℚ) : (3 * β + 1 - ε) / 2 + 1 - ε = 3 * (β + 1 - ε) / 2 := by ring

theorem delta_lower (β ε : ℚ) : (3 * β + 1) / 2 + 1 - 3 * ε = 3 * ((β + 1 - ε) - ε) / 2 := by ring

theorem delta_halve (β ε : ℚ) : β / 2 + 1 - ε = ((β + 1 - ε) + 1 - ε) / 2 := by ring

theorem delta_pos {β ε : ℚ} (hβ : 0 < β) (hε : ε ≤ 1 / 3) : 0 < β + 1 - ε := by linarith

/-- Integer form at fixed `k`: `D = b + 3^k - 1` obeys `2 D' = 3 D` under a raise. -/
theorem delta_raise_nat {k b : ℕ} (he : 2 ∣ 3 * b + 3 ^ k - 1) :
    2 * ((3 * b + 3 ^ k - 1) / 2 + 3 ^ k - 1) = 3 * (b + 3 ^ k - 1) := by
  have : 1 ≤ 3 ^ k := Nat.one_le_pow _ _ (by norm_num)
  generalize 3 ^ k = X at this he ⊢
  omega

/-- Each raise at fixed `k` lowers `v₂ δ` by exactly one. -/
theorem val_raise {δ : ℚ} (hδ : δ ≠ 0) : padicValRat 2 (3 * δ / 2) = padicValRat 2 δ - 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h3 : padicValRat 2 (3 : ℚ) = 0 := by
    rw [show (3 : ℚ) = ((3 : ℕ) : ℚ) by norm_num, padicValRat.of_nat,
      multiplicity_eq_zero_of_not_dvd (by norm_num)]
    rfl
  have h2 : padicValRat 2 (2 : ℚ) = 1 := by
    simpa using padicValRat.self (p := 2) (by norm_num)
  rw [padicValRat.div (by positivity) (by norm_num), padicValRat.mul (by norm_num) hδ, h3, h2]
  ring

/-- A run of `L` raises at fixed `k` consumes exactly `L` bits of `v₂ δ`. -/
theorem val_raise_run {δ : ℚ} (hδ : δ ≠ 0) (L : ℕ) :
    padicValRat 2 ((fun x : ℚ => 3 * x / 2)^[L] δ) = padicValRat 2 δ - L := by
  induction L with
  | zero => simp
  | succ L ih =>
    have hne : ∀ L : ℕ, (fun x : ℚ => 3 * x / 2)^[L] δ ≠ 0 := by
      intro L; induction L with
      | zero => simpa using hδ
      | succ L ihL => rw [Function.iterate_succ_apply']; positivity
    rw [Function.iterate_succ_apply', val_raise (hne L), ih]
    push_cast; ring

end CollatzConjecture.ThresholdFourRaiseAccounting
