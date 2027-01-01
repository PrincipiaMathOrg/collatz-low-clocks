import Mathlib

/-!
# Sparse preimage-preserving swap barrier `V_M` and non-existence of super-exponential odd-run orbits

Two complementary, pure-`ℕ`, zero-`sorry` theorems isolating the exact line separating
the real shortcut Collatz map `T` (`T (2x) = x`, `T (2x + 1) = 3x + 2`) from local perturbations:

1. **Barrier (`V_M` for every `M ≥ 2`):**
   Starting at `nSeq M 0 = 2^M - 1`, define an all-odd divergent sequence `nSeq M i ≡ -1 (mod 2^M)`.
   Whenever `T (nSeq M i) ≢ -1 (mod 2^M)`, swap the inputs `nSeq M i` and `nSeq M i + 2^M` via an
   involution `σ M : ℕ → ℕ`, and put `V M := T ∘ σ M`.
   Then:
   - All swap pairs `{nSeq M i, nSeq M i + 2^M}` are strictly disjoint (`swapPairs_disjoint`).
   - `σ M` is an involution (`sigma_involutive`), so `V M = T ∘ σ M` with `σ M` a bijection and
     every fibre of `V M` is the `σ M`-image of the matching fibre of `T` (`V_preimage_bijection`).
   - `V M n % 3 = T n % 3` for every `n` (`V_mod_three`).
   - `V M n % 2^(M-1) = T n % 2^(M-1)` for every `n` (`V_mod_pow2`).
   - `|(V M n : ℤ) - T n| ≤ 3 * 2^(M-1)` for every `n` (`V_bounded_error`).
   - Every start `x` keeps its exact first `M` parity bits (`V_parity_word_eq`).
   - `V M` plants a strictly increasing all-odd divergent orbit (`V_orbit`, `nSeq_strictMono`,
     `nSeq_odd`, `nSeq_unbounded`).

2. **Real `T` theorem (`no_super_exp_ones_orbit`):**
   For the real map `T` (with zero swaps), let `ℓ z : ℕ → ℕ` satisfy `1 ≤ ℓ r`, `1 ≤ z r`,
   and `3 ^ (ℓ r) ≤ 2 ^ (ℓ (r + 1))` for all `r` (e.g., `ℓ r = 2 ^ r`, `z r = 1`, which has odd
   density `1 - O(log m / m) → 1`). Then NO `N : ℕ` can follow the parity pattern
   `1^{ℓ 0} 0^{z 0} 1^{ℓ 1} 0^{z 1} ⋯` — proved by a direct strict infinite descent in `ℕ`.

Note: This file makes no claim about either open Collatz step.
-/

namespace CollatzConjecture.SparseSwapAndRuns

/-- Shortcut Collatz map: `T (2x) = x`, `T (2x + 1) = (3(2x+1) + 1) / 2 = 3x + 2`. -/
def T (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

lemma T_even {n : ℕ} (h : n % 2 = 0) : T n = n / 2 := by
  simp [T, h]

lemma T_odd {n : ℕ} (h : n % 2 = 1) : T n = (3 * n + 1) / 2 := by
  simp [T, h]

private lemma two_pow_eq_mul {k : ℕ} (hk : 1 ≤ k) : 2 ^ k = 2 * 2 ^ (k - 1) := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
  simp [pow_succ, mul_comm]

lemma T_odd_add_pow2 {n k : ℕ} (hk : 1 ≤ k) (hn : n % 2 = 1) :
    T (n + 2 ^ k) = T n + 3 * 2 ^ (k - 1) := by
  have h2k := two_pow_eq_mul hk
  have h1 : (n + 2 ^ k) % 2 = 1 := by omega
  rw [T_odd h1, T_odd hn, h2k]; omega

lemma T_mod_congr {a b k : ℕ} (h : a % 2 ^ (k + 1) = b % 2 ^ (k + 1)) :
    T a % 2 ^ k = T b % 2 ^ k := by
  have h2p : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ, mul_comm]
  have hp : a % 2 = b % 2 := by
    have hd : 2 ∣ 2 ^ (k + 1) := dvd_pow_self 2 (by omega)
    have ha := Nat.mod_mod_of_dvd a hd
    have hb := Nat.mod_mod_of_dvd b hd
    rw [← ha, ← hb, h]
  by_cases ha0 : a % 2 = 0
  · have hb0 : b % 2 = 0 := by omega
    rw [T_even ha0, T_even hb0]
    have hqa : a = 2 * (2 ^ k * (a / 2 ^ (k + 1))) + a % 2 ^ (k + 1) := by
      have hm := Nat.div_add_mod a (2 ^ (k + 1))
      have hr : 2 ^ (k + 1) * (a / 2 ^ (k + 1)) = 2 * (2 ^ k * (a / 2 ^ (k + 1))) := by
        rw [h2p]; ring
      linarith
    have hqb : b = 2 * (2 ^ k * (b / 2 ^ (k + 1))) + b % 2 ^ (k + 1) := by
      have hm := Nat.div_add_mod b (2 ^ (k + 1))
      have hr : 2 ^ (k + 1) * (b / 2 ^ (k + 1)) = 2 * (2 ^ k * (b / 2 ^ (k + 1))) := by
        rw [h2p]; ring
      linarith
    have hda : a / 2 = 2 ^ k * (a / 2 ^ (k + 1)) + (a % 2 ^ (k + 1)) / 2 := by
      conv_lhs => rw [hqa]
      exact Nat.mul_add_div (by norm_num) _ _
    have hdb : b / 2 = 2 ^ k * (b / 2 ^ (k + 1)) + (b % 2 ^ (k + 1)) / 2 := by
      conv_lhs => rw [hqb]
      exact Nat.mul_add_div (by norm_num) _ _
    rw [hda, hdb, h, Nat.mul_add_mod, Nat.mul_add_mod]
  · have ha1 : a % 2 = 1 := by omega
    have hb1 : b % 2 = 1 := by omega
    rw [T_odd ha1, T_odd hb1]
    have hqa : 3 * a + 1 = 2 * (3 * 2 ^ k * (a / 2 ^ (k + 1))) + (3 * (a % 2 ^ (k + 1)) + 1) := by
      have hm := Nat.div_add_mod a (2 ^ (k + 1))
      have hr : 2 ^ (k + 1) * (a / 2 ^ (k + 1)) = 2 * (2 ^ k * (a / 2 ^ (k + 1))) := by
        rw [h2p]; ring
      linarith
    have hqb : 3 * b + 1 = 2 * (3 * 2 ^ k * (b / 2 ^ (k + 1))) + (3 * (b % 2 ^ (k + 1)) + 1) := by
      have hm := Nat.div_add_mod b (2 ^ (k + 1))
      have hr : 2 ^ (k + 1) * (b / 2 ^ (k + 1)) = 2 * (2 ^ k * (b / 2 ^ (k + 1))) := by
        rw [h2p]; ring
      linarith
    have hda : (3 * a + 1) / 2 = 3 * 2 ^ k * (a / 2 ^ (k + 1)) + (3 * (a % 2 ^ (k + 1)) + 1) / 2 := by
      conv_lhs => rw [hqa]
      exact Nat.mul_add_div (by norm_num) _ _
    have hdb : (3 * b + 1) / 2 = 3 * 2 ^ k * (b / 2 ^ (k + 1)) + (3 * (b % 2 ^ (k + 1)) + 1) / 2 := by
      conv_lhs => rw [hqb]
      exact Nat.mul_add_div (by norm_num) _ _
    rw [hda, hdb, h]
    rw [show 3 * 2 ^ k * (a / 2 ^ (k + 1)) = 2 ^ k * (3 * (a / 2 ^ (k + 1))) by ring,
        show 3 * 2 ^ k * (b / 2 ^ (k + 1)) = 2 ^ k * (3 * (b / 2 ^ (k + 1))) by ring,
        Nat.mul_add_mod, Nat.mul_add_mod]

/-! ## Part 1: Sparse preimage-preserving swap barrier `V M` -/

/-- One step of the planted all-odd orbit for `M ≥ 2`. -/
def stepSeq (M n : ℕ) : ℕ :=
  if T n % 2 ^ M = 2 ^ M - 1 then T n else T n + 3 * 2 ^ (M - 1)

/-- The planted all-odd divergent sequence starting at `2^M - 1`. -/
def nSeq (M : ℕ) : ℕ → ℕ
  | 0 => 2 ^ M - 1
  | i + 1 => stepSeq M (nSeq M i)

/-- Every term satisfies `nSeq M i ≡ -1 (mod 2^M)`. -/
theorem nSeq_mod (M : ℕ) (hM : 2 ≤ M) : ∀ i : ℕ, nSeq M i % 2 ^ M = 2 ^ M - 1
  | 0 => by
    simp only [nSeq]
    exact Nat.mod_eq_of_lt (by have := Nat.two_pow_pos M; omega)
  | i + 1 => by
    have ih := nSeq_mod M hM i
    have h2m := two_pow_eq_mul (show 1 ≤ M by omega)
    have hpos : 0 < 2 ^ (M - 1) := Nat.two_pow_pos _
    have hodd : nSeq M i % 2 = 1 := by
      have hm := Nat.mod_mod_of_dvd (nSeq M i) (dvd_pow_self 2 (show M ≠ 0 by omega))
      rw [ih, h2m] at hm; omega
    simp only [nSeq, stepSeq]
    split_ifs with h
    · exact h
    · have ht : T (nSeq M i) % 2 ^ (M - 1) = 2 ^ (M - 1) - 1 := by
        have hposM : 0 < 2 ^ M := Nat.two_pow_pos M
        have hlt2 : 2 ^ (M - 1) < 2 ^ M := Nat.pow_lt_pow_right (by norm_num) (by omega)
        have hm1 : nSeq M i % 2 ^ ((M - 1) + 1) = (2 ^ M - 1) % 2 ^ ((M - 1) + 1) := by
          rw [show (M - 1) + 1 = M by omega, ih,
              Nat.mod_eq_of_lt (by omega)]
        have hcong := T_mod_congr hm1
        have hTtop : T (2 ^ M - 1) = 3 * 2 ^ (M - 1) - 1 := by
          have ho : (2 ^ M - 1) % 2 = 1 := by omega
          rw [T_odd ho]; omega
        rw [hcong, hTtop]
        rw [show 3 * 2 ^ (M - 1) - 1 = 2 ^ (M - 1) * 2 + (2 ^ (M - 1) - 1) by omega,
            Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      have ht2 : T (nSeq M i) % 2 ^ M = 2 ^ (M - 1) - 1 := by
        have hd := Nat.mod_mod_of_dvd (T (nSeq M i)) (Nat.pow_dvd_pow 2 (show M - 1 ≤ M by omega))
        rw [ht] at hd
        set r := T (nSeq M i) % 2 ^ M
        have hdm := Nat.div_add_mod r (2 ^ (M - 1))
        have hlt : r < 2 ^ (M - 1) * 2 := by
          calc r < 2 ^ M := Nat.mod_lt _ (Nat.two_pow_pos M)
            _ = 2 ^ (M - 1) * 2 := by rw [h2m]; ring
        have hqlt : r / 2 ^ (M - 1) < 2 := Nat.div_lt_of_lt_mul hlt
        have hq : r / 2 ^ (M - 1) = 0 ∨ r / 2 ^ (M - 1) = 1 := by
          generalize r / 2 ^ (M - 1) = q at hqlt ⊢; omega
        rcases hq with hq0 | hq1
        · rw [hq0, hd] at hdm; linarith
        · exfalso; apply h
          rw [hq1, hd] at hdm; omega
      have hposM : 0 < 2 ^ M := Nat.two_pow_pos M
      have hlt2 : 2 ^ (M - 1) < 2 ^ M := Nat.pow_lt_pow_right (by norm_num) (by omega)
      rw [Nat.add_mod, ht2, show 3 * 2 ^ (M - 1) = 2 ^ M + 2 ^ (M - 1) by omega,
          Nat.add_mod_left, Nat.mod_eq_of_lt hlt2,
          Nat.mod_eq_of_lt (by omega)]
      omega

/-- Every term of `nSeq M` is odd. -/
theorem nSeq_odd (M : ℕ) (hM : 2 ≤ M) (i : ℕ) : Odd (nSeq M i) := by
  have ih := nSeq_mod M hM i
  have h2m := two_pow_eq_mul (show 1 ≤ M by omega)
  have hm := Nat.mod_mod_of_dvd (nSeq M i) (dvd_pow_self 2 (show M ≠ 0 by omega))
  rw [ih, h2m] at hm
  have hpos : 0 < 2 ^ (M - 1) := Nat.two_pow_pos _
  refine ⟨nSeq M i / 2, ?_⟩
  omega

/-- Growth bound: `2 * nSeq M (i + 1) ≥ 3 * nSeq M i + 1` for all `i`. -/
theorem nSeq_growth (M : ℕ) (hM : 2 ≤ M) (i : ℕ) :
    3 * nSeq M i + 1 ≤ 2 * nSeq M (i + 1) := by
  have ho : nSeq M i % 2 = 1 := by
    obtain ⟨k, hk⟩ := nSeq_odd M hM i; omega
  have hT : 2 * T (nSeq M i) = 3 * nSeq M i + 1 := by rw [T_odd ho]; omega
  simp only [nSeq, stepSeq]
  split_ifs <;> omega

/-- Strict monotonicity (hence divergent orbit). -/
theorem nSeq_strictMono (M : ℕ) (hM : 2 ≤ M) : StrictMono (nSeq M) := by
  apply strictMono_nat_of_lt_succ
  intro i
  have hg := nSeq_growth M hM i
  have hge := nSeq_mod M hM i
  have hle : nSeq M i % 2 ^ M ≤ nSeq M i := Nat.mod_le _ _
  have hlt : 0 < nSeq M i := by
    have : 2 ^ M ≥ 4 := by
      have : 2 ^ 2 ≤ 2 ^ M := Nat.pow_le_pow_right (by norm_num) hM
      omega
    omega
  omega

/-- The orbit is unbounded (`∀ B, ∃ i, B < nSeq M i`). -/
theorem nSeq_unbounded (M : ℕ) (hM : 2 ≤ M) (B : ℕ) : ∃ i : ℕ, B < nSeq M i :=
  ⟨B + 1, lt_of_lt_of_le (Nat.lt_succ_self B) ((nSeq_strictMono M hM).id_le (B + 1))⟩

/-- `nSeq M 0` always triggers a swap (`T (2^M - 1) ≢ -1 (mod 2^M)`). -/
private lemma nSeq_zero_swaps (M : ℕ) (hM : 2 ≤ M) :
    T (nSeq M 0) % 2 ^ M ≠ 2 ^ M - 1 := by
  have h2m := two_pow_eq_mul (show 1 ≤ M by omega)
  have hpos : 0 < 2 ^ (M - 1) := Nat.two_pow_pos _
  have ho : (2 ^ M - 1) % 2 = 1 := by omega
  simp only [nSeq]
  rw [T_odd ho, show (3 * (2 ^ M - 1) + 1) / 2 = 2 ^ M + (2 ^ (M - 1) - 1) by omega,
      Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  omega

/-- Lower bound: `nSeq M i ≥ 3 * 2^M - 1` for all `i ≥ 1`. -/
private lemma nSeq_ge_three_pow (M : ℕ) (hM : 2 ≤ M) :
    ∀ i : ℕ, 1 ≤ i → 3 * 2 ^ M - 1 ≤ nSeq M i
  | 0, h => by omega
  | 1, _ => by
    have hsw : T (2 ^ M - 1) % 2 ^ M ≠ 2 ^ M - 1 := nSeq_zero_swaps M hM
    have h2m := two_pow_eq_mul (show 1 ≤ M by omega)
    have hpos : 0 < 2 ^ (M - 1) := Nat.two_pow_pos _
    have ho : (2 ^ M - 1) % 2 = 1 := by omega
    simp only [nSeq, stepSeq, hsw, ite_false]
    rw [T_odd ho]; omega
  | i + 2, _ => by
    have ih := nSeq_ge_three_pow M hM (i + 1) (by omega)
    have hlt := nSeq_strictMono M hM (Nat.lt_succ_self (i + 1))
    exact le_trans ih (le_of_lt hlt)

/-- **All swap pairs `{nSeq M i, nSeq M i + 2^M}` are strictly separated and disjoint.** -/
theorem swapPairs_disjoint (M : ℕ) (hM : 2 ≤ M) (i : ℕ) :
    nSeq M i + 2 ^ M < nSeq M (i + 1) := by
  cases i with
  | zero =>
    have h1 := nSeq_ge_three_pow M hM 1 (by omega)
    have hpos : 0 < 2 ^ M := Nat.two_pow_pos _
    simp only [nSeq] at h1 ⊢
    omega
  | succ j =>
    have hg := nSeq_growth M hM (j + 1)
    have hge := nSeq_ge_three_pow M hM (j + 1) (by omega)
    have hpos : 0 < 2 ^ M := Nat.two_pow_pos _
    omega

/-- Active swap predicate: `n = nSeq M i` and `T n ≢ -1 (mod 2^M)`. -/
def isSwapBase (M n : ℕ) : Prop :=
  (∃ i, nSeq M i = n) ∧ T n % 2 ^ M ≠ 2 ^ M - 1

noncomputable instance (M n : ℕ) : Decidable (isSwapBase M n) := Classical.propDecidable _

/-- The involution `σ M : ℕ → ℕ` swapping `n_i ↔ n_i + 2^M` at every active swap step. -/
noncomputable def sigma (M n : ℕ) : ℕ :=
  if isSwapBase M n then n + 2 ^ M
  else if 2 ^ M ≤ n ∧ isSwapBase M (n - 2 ^ M) then n - 2 ^ M
  else n

private lemma no_double_swap (M : ℕ) (hM : 2 ≤ M) {n : ℕ} (h : isSwapBase M n) :
    ¬ (∃ i, nSeq M i = n + 2 ^ M) := by
  obtain ⟨⟨i, rfl⟩, _⟩ := h
  rintro ⟨j, hj⟩
  rcases lt_or_ge i j with hij | hji
  · have hstep : nSeq M (i + 1) ≤ nSeq M j :=
      (nSeq_strictMono M hM).monotone (by omega)
    have hsep := swapPairs_disjoint M hM i
    omega
  · have hle : nSeq M j ≤ nSeq M i := (nSeq_strictMono M hM).monotone hji
    have hpos : 0 < 2 ^ M := Nat.two_pow_pos _
    omega

private lemma no_sub_swap (M : ℕ) (hM : 2 ≤ M) {n : ℕ}
    (h1 : ∃ i, nSeq M i = n) (h2 : 2 ^ M ≤ n) :
    ¬ (∃ j, nSeq M j = n - 2 ^ M) := by
  obtain ⟨i, rfl⟩ := h1
  rintro ⟨j, hj⟩
  have hne : j ≠ i := by
    rintro rfl; have := Nat.two_pow_pos M; omega
  rcases lt_or_ge j i with hji | hij
  · have hstep : nSeq M (j + 1) ≤ nSeq M i :=
      (nSeq_strictMono M hM).monotone (by omega)
    have hsep := swapPairs_disjoint M hM j
    omega
  · have hle : nSeq M i ≤ nSeq M j := (nSeq_strictMono M hM).monotone hij
    have hpos : 0 < 2 ^ M := Nat.two_pow_pos _
    omega

/-- `sigma M` is an exact involution (hence a bijection on `ℕ`). -/
theorem sigma_involutive (M : ℕ) (hM : 2 ≤ M) : Function.Involutive (sigma M) := by
  intro n
  unfold sigma
  by_cases h1 : isSwapBase M n
  · rw [ite_eq_left h1]
    have hn : ¬ isSwapBase M (n + 2 ^ M) := fun h => no_double_swap M hM h1 h.1
    rw [ite_eq_right hn, ite_eq_left ⟨by omega, by simpa using h1⟩]; omega
  · rw [ite_eq_right h1]
    by_cases h2 : 2 ^ M ≤ n ∧ isSwapBase M (n - 2 ^ M)
    · rw [ite_eq_left h2, ite_eq_left h2.2]; omega
    · rw [ite_eq_right h2, ite_eq_right h1, ite_eq_right h2]

/-- The sparse preimage-preserving swap map `V M := T ∘ sigma M`. -/
noncomputable def V (M n : ℕ) : ℕ := T (sigma M n)

/-- **Exact preimage-count preservation:** `V M = T ∘ sigma M` with `sigma M` a bijection. -/
theorem V_preimage_bijection (M : ℕ) (hM : 2 ≤ M) :
    Function.Bijective (sigma M) ∧ ∀ n, V M n = T (sigma M n) :=
  ⟨(sigma_involutive M hM).bijective, fun _ => rfl⟩

/-- `sigma M` leaves every `n` congruent to `n` mod `2^M`. -/
theorem sigma_mod_pow2 (M n : ℕ) : sigma M n % 2 ^ M = n % 2 ^ M := by
  unfold sigma
  split_ifs with h1 h2
  · simp [Nat.add_mod_right]
  · have : n = (n - 2 ^ M) + 2 ^ M := by omega
    conv_rhs => rw [this]
    simp [Nat.add_mod_right]
  · rfl

/-- `V M` preserves the exact mod-`2^(M-1)` residue of `T` everywhere. -/
theorem V_mod_pow2 (M : ℕ) (hM : 2 ≤ M) (n : ℕ) :
    V M n % 2 ^ (M - 1) = T n % 2 ^ (M - 1) := by
  unfold V
  apply T_mod_congr
  rw [show (M - 1) + 1 = M by omega]
  exact sigma_mod_pow2 M n

/-- **Every start `x` keeps its first `M` parity bits under `V M`:** the `t`-th iterates
    agree modulo `2^(M-t)` for `t < M`. -/
theorem V_parity_word_eq (M : ℕ) (hM : 2 ≤ M) :
    ∀ t < M, ∀ x : ℕ, (V M)^[t] x % 2 ^ (M - t) = T^[t] x % 2 ^ (M - t)
  | 0, _, x => by simp
  | t + 1, ht, x => by
    have ih := V_parity_word_eq M hM t (by omega) x
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have hVmod := V_mod_pow2 M hM ((V M)^[t] x)
    have hdiv : 2 ^ (M - (t + 1)) ∣ 2 ^ (M - 1) :=
      Nat.pow_dvd_pow 2 (by omega)
    have hv : V M ((V M)^[t] x) % 2 ^ (M - (t + 1)) =
        T ((V M)^[t] x) % 2 ^ (M - (t + 1)) := by
      have ha := Nat.mod_mod_of_dvd (V M ((V M)^[t] x)) hdiv
      have hb := Nat.mod_mod_of_dvd (T ((V M)^[t] x)) hdiv
      rw [← ha, ← hb, hVmod]
    rw [hv]
    apply T_mod_congr
    rw [show M - (t + 1) + 1 = M - t by omega]
    exact ih

/-- **Exact mod-3 output residue preserved everywhere:** `V M n % 3 = T n % 3`. -/
theorem V_mod_three (M : ℕ) (hM : 2 ≤ M) (n : ℕ) : V M n % 3 = T n % 3 := by
  unfold V sigma
  split_ifs with h1 h2
  · have ho : n % 2 = 1 := by
      obtain ⟨i, rfl⟩ := h1.1; obtain ⟨k, hk⟩ := nSeq_odd M hM i; omega
    rw [T_odd_add_pow2 (by omega) ho]
    omega
  · have ho : (n - 2 ^ M) % 2 = 1 := by
      obtain ⟨i, hi⟩ := h2.2.1; obtain ⟨k, hk⟩ := nSeq_odd M hM i; omega
    have hrew : n = (n - 2 ^ M) + 2 ^ M := by omega
    conv_rhs => rw [hrew, T_odd_add_pow2 (by omega) ho]
    omega
  · rfl

/-- **Bounded additive error:** `|(V M n : ℤ) - T n| ≤ 3 * 2^(M-1)` for every `n`. -/
theorem V_bounded_error (M : ℕ) (hM : 2 ≤ M) (n : ℕ) :
    |(V M n : ℤ) - (T n : ℤ)| ≤ 3 * (2 : ℤ) ^ (M - 1) := by
  unfold V sigma
  split_ifs with h1 h2
  · have ho : n % 2 = 1 := by
      obtain ⟨i, rfl⟩ := h1.1; obtain ⟨k, hk⟩ := nSeq_odd M hM i; omega
    rw [T_odd_add_pow2 (by omega) ho]
    push_cast
    rw [show (T n : ℤ) + 3 * 2 ^ (M - 1) - T n = 3 * 2 ^ (M - 1) by ring,
        abs_of_nonneg (by positivity)]
  · have ho : (n - 2 ^ M) % 2 = 1 := by
      obtain ⟨i, hi⟩ := h2.2.1; obtain ⟨k, hk⟩ := nSeq_odd M hM i; omega
    have hrew : n = (n - 2 ^ M) + 2 ^ M := by omega
    have hTd : T n = T (n - 2 ^ M) + 3 * 2 ^ (M - 1) := by
      conv_lhs => rw [hrew, T_odd_add_pow2 (by omega) ho]
    rw [hTd]
    push_cast
    rw [show (T (n - 2 ^ M) : ℤ) - (T (n - 2 ^ M) + 3 * 2 ^ (M - 1)) = -(3 * 2 ^ (M - 1)) by ring,
        abs_neg, abs_of_nonneg (by positivity)]
  · simp

/-- **`nSeq M` is an exact orbit of `V M`:** `V M (nSeq M i) = nSeq M (i + 1)`. -/
theorem V_orbit (M : ℕ) (hM : 2 ≤ M) (i : ℕ) : V M (nSeq M i) = nSeq M (i + 1) := by
  unfold V sigma
  simp only [nSeq, stepSeq]
  by_cases hsw : T (nSeq M i) % 2 ^ M = 2 ^ M - 1
  · have h1 : ¬ isSwapBase M (nSeq M i) := fun h => h.2 hsw
    have h2 : ¬ (2 ^ M ≤ nSeq M i ∧ isSwapBase M (nSeq M i - 2 ^ M)) := fun h =>
      no_sub_swap M hM ⟨i, rfl⟩ h.1 h.2.1
    rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left hsw]
  · have h1 : isSwapBase M (nSeq M i) := ⟨⟨i, rfl⟩, hsw⟩
    have ho : nSeq M i % 2 = 1 := by
      obtain ⟨k, hk⟩ := nSeq_odd M hM i; omega
    rw [ite_eq_left h1, ite_eq_right hsw, T_odd_add_pow2 (by omega) ho]

/-! ## Part 2: For real `T`, no positive integer follows super-exponential runs of `1`s -/

/-- Exact effect of `ℓ` consecutive odd steps on `T`: if `n + 1 = c * 2^ℓ`, then
    `T^[ℓ] n + 1 = c * 3^ℓ`. -/
lemma T_odd_run : ∀ (ℓ n c : ℕ), n + 1 = c * 2 ^ ℓ →
    T^[ℓ] n + 1 = c * 3 ^ ℓ
  | 0, n, c, h => by simpa using h
  | ℓ + 1, n, c, h => by
    have h2 : 2 ^ (ℓ + 1) = 2 * 2 ^ ℓ := by rw [pow_succ, mul_comm]
    have hev : n + 1 = 2 * (c * 2 ^ ℓ) := by rw [h, h2]; ring
    have ho : n % 2 = 1 := by omega
    have hTn : 2 * T n = 3 * n + 1 := by rw [T_odd ho]; omega
    have hstep : T n + 1 = (c * 3) * 2 ^ ℓ := by linarith
    rw [Function.iterate_succ_apply]
    have ih := T_odd_run ℓ (T n) (c * 3) hstep
    rw [ih, pow_succ]; ring

/-- Conversely, `ℓ` consecutive odd steps force `2^ℓ ∣ (n + 1)`. -/
lemma dvd_of_odd_run : ∀ (ℓ n : ℕ), (∀ i < ℓ, T^[i] n % 2 = 1) → 2 ^ ℓ ∣ (n + 1)
  | 0, _, _ => one_dvd _
  | ℓ + 1, n, h => by
    have h0 : n % 2 = 1 := by simpa using h 0 (by omega)
    have htail : ∀ i < ℓ, T^[i] (T n) % 2 = 1 := by
      intro i hi
      simpa [Function.iterate_succ_apply] using h (i + 1) (by omega)
    obtain ⟨c, hc⟩ := dvd_of_odd_run ℓ (T n) htail
    have hTn : 2 * T n = 3 * n + 1 := by rw [T_odd h0]; omega
    have h3 : 3 * (n + 1) = c * 2 ^ (ℓ + 1) := by
      rw [pow_succ]; linarith
    have hcop : Nat.Coprime (2 ^ (ℓ + 1)) 3 :=
      (by norm_num : Nat.Coprime 2 3).pow_left _
    exact hcop.dvd_of_dvd_mul_left ⟨c, by rw [h3, mul_comm]⟩

/-- Conversely, `z` consecutive even steps force `T^[z] m * 2^z = m`. -/
lemma even_run_eq : ∀ (z m : ℕ), (∀ i < z, T^[i] m % 2 = 0) → T^[z] m * 2 ^ z = m
  | 0, m, _ => by simp
  | z + 1, m, h => by
    have h0 : m % 2 = 0 := by simpa using h 0 (by omega)
    have htail : ∀ i < z, T^[i] (T m) % 2 = 0 := by
      intro i hi
      simpa [Function.iterate_succ_apply] using h (i + 1) (by omega)
    have ih := even_run_eq z (T m) htail
    rw [Function.iterate_succ_apply, pow_succ]
    have hTm : T m * 2 = m := by rw [T_even h0]; omega
    linarith

/-- Cumulative start position of run `r` in a parity pattern `1^{ℓ 0} 0^{z 0} 1^{ℓ 1} 0^{z 1} ⋯`. -/
def runStart (ℓ z : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | r + 1 => runStart ℓ z r + ℓ r + z r

/-- **No positive integer follows super-exponential runs of `1`s under real `T`.**
    If `1 ≤ ℓ r`, `1 ≤ z r`, and `3 ^ (ℓ r) ≤ 2 ^ (ℓ (r + 1))` for all `r`, then NO `N : ℕ`
    can have parity pattern `1^{ℓ 0} 0^{z 0} 1^{ℓ 1} 0^{z 1} ⋯`. -/
theorem no_super_exp_ones_orbit (ℓ z : ℕ → ℕ)
    (hℓ : ∀ r, 1 ≤ ℓ r) (hz : ∀ r, 1 ≤ z r)
    (hgrow : ∀ r, 3 ^ (ℓ r) ≤ 2 ^ (ℓ (r + 1))) (N : ℕ) :
    ¬ ∀ r, (∀ i < ℓ r, T^[runStart ℓ z r + i] N % 2 = 1) ∧
           (∀ i < z r, T^[runStart ℓ z r + ℓ r + i] N % 2 = 0) := by
  intro hall
  have hex : ∀ r, ∃ c : ℕ, 1 ≤ c ∧ T^[runStart ℓ z r] N + 1 = c * 2 ^ (ℓ r) := by
    intro r
    have hd : 2 ^ (ℓ r) ∣ (T^[runStart ℓ z r] N + 1) := by
      apply dvd_of_odd_run (ℓ r)
      intro i hi
      rw [← Function.iterate_add_apply, Nat.add_comm i]
      exact (hall r).1 i hi
    obtain ⟨c, hc⟩ := hd
    have hcpos : 1 ≤ c := by
      by_contra h0
      have hc0 : c = 0 := by omega
      rw [hc0, mul_zero] at hc
      omega
    exact ⟨c, hcpos, by rw [hc, mul_comm]⟩
  choose c hc_pos hc_eq using hex
  have hdesc : ∀ r, c (r + 1) < c r := by
    intro r
    have h_odd := T_odd_run (ℓ r) (T^[runStart ℓ z r] N) (c r) (hc_eq r)
    have h_even : T^[z r] (T^[runStart ℓ z r + ℓ r] N) * 2 ^ (z r) =
        T^[runStart ℓ z r + ℓ r] N := by
      apply even_run_eq
      intro i hi
      rw [← Function.iterate_add_apply, Nat.add_comm i]
      exact (hall r).2 i hi
    have h_mid : T^[runStart ℓ z r + ℓ r] N + 1 = c r * 3 ^ (ℓ r) := by
      rw [Nat.add_comm (runStart ℓ z r) (ℓ r), Function.iterate_add_apply]
      exact h_odd
    have h_next : T^[z r] (T^[runStart ℓ z r + ℓ r] N) = T^[runStart ℓ z (r + 1)] N := by
      rw [← Function.iterate_add_apply, Nat.add_comm (z r)]
      rfl
    have hstart : T^[runStart ℓ z (r + 1)] N * 2 ^ (z r) = c r * 3 ^ (ℓ r) - 1 := by
      rw [← h_next, h_even]
      omega
    have hpos3 : 3 ≤ 3 ^ (ℓ r) := by
      have : 3 ^ 1 ≤ 3 ^ (ℓ r) := Nat.pow_le_pow_right (by norm_num) (hℓ r)
      simpa using this
    have hpos2z : 2 ≤ 2 ^ (z r) := by
      have : 2 ^ 1 ≤ 2 ^ (z r) := Nat.pow_le_pow_right (by norm_num) (hz r)
      simpa using this
    have hmul : c (r + 1) * 2 ^ (ℓ (r + 1) + z r) = c r * 3 ^ (ℓ r) + (2 ^ (z r) - 1) := by
      have hcr1 := hc_eq (r + 1)
      rw [pow_add]
      calc c (r + 1) * (2 ^ (ℓ (r + 1)) * 2 ^ (z r))
          = (c (r + 1) * 2 ^ (ℓ (r + 1))) * 2 ^ (z r) := by ring
        _ = (T^[runStart ℓ z (r + 1)] N + 1) * 2 ^ (z r) := by rw [hcr1]
        _ = T^[runStart ℓ z (r + 1)] N * 2 ^ (z r) + 2 ^ (z r) := by ring
        _ = (c r * 3 ^ (ℓ r) - 1) + 2 ^ (z r) := by rw [hstart]
        _ = c r * 3 ^ (ℓ r) + (2 ^ (z r) - 1) := by
            have : 1 ≤ c r * 3 ^ (ℓ r) := Nat.mul_pos (hc_pos r) (by omega)
            omega
    have hstrict : c (r + 1) * 2 ^ (ℓ (r + 1) + z r) < c r * 2 ^ (ℓ (r + 1) + z r) := by
      rw [hmul, pow_add]
      have h1 : 2 ^ (z r) - 1 < c r * (2 ^ (z r) - 1) * 3 ^ (ℓ r) := by
        have hp1 : 1 ≤ 2 ^ (z r) - 1 := by omega
        have hlt1 : 1 < c r * 3 ^ (ℓ r) := by nlinarith [hc_pos r, hpos3]
        calc 2 ^ (z r) - 1
            = 1 * (2 ^ (z r) - 1) := by ring
          _ < (c r * 3 ^ (ℓ r)) * (2 ^ (z r) - 1) := Nat.mul_lt_mul_of_pos_right hlt1 (by omega)
          _ = c r * (2 ^ (z r) - 1) * 3 ^ (ℓ r) := by ring
      have h2 : c r * 3 ^ (ℓ r) + c r * (2 ^ (z r) - 1) * 3 ^ (ℓ r) =
          c r * 3 ^ (ℓ r) * 2 ^ (z r) := by
        have : 1 + (2 ^ (z r) - 1) = 2 ^ (z r) := by omega
        calc c r * 3 ^ (ℓ r) + c r * (2 ^ (z r) - 1) * 3 ^ (ℓ r)
            = c r * 3 ^ (ℓ r) * (1 + (2 ^ (z r) - 1)) := by ring
          _ = c r * 3 ^ (ℓ r) * 2 ^ (z r) := by rw [this]
      calc c r * 3 ^ (ℓ r) + (2 ^ (z r) - 1)
          < c r * 3 ^ (ℓ r) + c r * (2 ^ (z r) - 1) * 3 ^ (ℓ r) := by omega
        _ = c r * 3 ^ (ℓ r) * 2 ^ (z r) := h2
        _ ≤ c r * 2 ^ (ℓ (r + 1)) * 2 ^ (z r) := by
            apply Nat.mul_le_mul_right
            exact Nat.mul_le_mul_left (c r) (hgrow r)
        _ = c r * (2 ^ (ℓ (r + 1)) * 2 ^ (z r)) := by ring
    exact lt_of_mul_lt_mul_right hstrict (Nat.zero_le _)
  have hbound : ∀ r, c r + r ≤ c 0 := by
    intro r
    induction r with
    | zero => simp
    | succ r ih => have := hdesc r; omega
  have := hbound (c 0 + 1)
  omega

/-- Concrete corollary: `ℓ r = 2 ^ r`, `z r = 1` (odd density `1 - O(log m / m) → 1`)
    has no solution in `ℕ`. -/
theorem no_pow2_ones_orbit (N : ℕ) :
    ¬ ∀ r, (∀ i < 2 ^ r, T^[runStart (fun k => 2 ^ k) (fun _ => 1) r + i] N % 2 = 1) ∧
           (∀ i < 1, T^[runStart (fun k => 2 ^ k) (fun _ => 1) r + 2 ^ r + i] N % 2 = 0) := by
  apply no_super_exp_ones_orbit (fun k => 2 ^ k) (fun _ => 1)
  · intro r; exact Nat.one_le_pow r 2 (by norm_num)
  · intro _; omega
  · intro r
    rw [pow_succ, mul_comm (2 ^ r) 2, pow_mul]
    exact Nat.pow_le_pow_left (by norm_num) (2 ^ r)

end CollatzConjecture.SparseSwapAndRuns
