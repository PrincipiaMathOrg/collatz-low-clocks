import Mathlib
import Collatz.Basic
import Collatz.Reduction
import Collatz.Community.Ledger.StripPackingCycle
import Collatz.Community.Ledger.StripPackingGapFree
import Collatz.Community.Ledger.SturmianPacking

/-!
# Exact Prefix-Difference Rigidity, Unconditional Sub-Dyadic & 1-Balanced Cycle Exclusion,
# Generalized `3x + c` Classification, and Two-Block `(1^a, 2^b)` Obstruction

This module establishes an elementary algebraic rigidity principle for Collatz and generalized
`3x + c` cycles obtained by subtracting exact cycle numerator equations across distinct rotations:
```
  (2^P - 3^k) * (x_j - x_i) = c * ∑_{t < k} 3^(k - 1 - t) * (2^(s_t(j)) - 2^(s_t(i)))
```
and combining it with the universal cyclic prefix-sum telescoping identity
`∑_{t < k} s_t(i + 1) + k * a_i = ∑_{t < k} s_t(i) + P`.

## Main Results (all `0 sorry`, standard axioms `[propext, Classical.choice, Quot.sound]` only)

1. **Universal 1-Balanced / Sturmian / Christoffel Exclusion (`no_nontrivial_cycle_balanced_one`):**
   100% unconditional (ZERO Rhin, ZERO Baker, ZERO Barina, ZERO continued fractions, ZERO
   real analysis or logarithms): NO nontrivial positive integral Collatz cycle word over ANY
   alphabet `{a, a + 1}` (`a ≥ 1`) can be 1-balanced (`∀ t i j, pref i t ≤ pref j t + 1`).

2. **Complete Unconditional Literal Sub-Dyadic Cycle Exclusion (`no_nontrivial_cycle_subdyadic_strict`):**
   100% unconditional (ZERO Rhin, ZERO Baker, ZERO Barina, ZERO CF, ZERO primitivity, ZERO
   `lo` cutoff): EVERY positive integral Collatz cycle word `w` with **literal `hi < 2 * lo`**
   satisfies `cycleRoot w = 1`. This completely closes the `(2 - 10^(-19), 2)` sliver left open
   by `SturmianPacking.no_nontrivial_cycle_subdyadic_unconditional` using pure mod-8 arithmetic.

3. **Exact Generalized `3x + c` Sub-Dyadic & 1-Balanced Classification:**
   For ANY integer `c` (odd, `3 ∤ c`, covering `3x + 1`, `3x - 1`, `3x + 5`, `3x + 13`, `3x - 11`,
   `3x - 17`, etc.):
   - `generalized_balanced_one_denom_dvd`: every primitive 1-balanced `3x + c` cycle of length
     `k ≥ 2` satisfies `(2^P - 3^k : ℤ) ∣ c`.
   - `generalized_subdyadic_denom_dvd`: every primitive `3x + c` cycle (`k ≥ 2`) with
     `xMax < 2 * xMin`, `3 * xMax < 6 * xMin + c`, and `c ≤ 2 * xMin` is 1-balanced and hence
     satisfies `(2^P - 3^k : ℤ) ∣ c`.
   - `three_x_minus_one_subdyadic_unique`: in `3x - 1`, EVERY primitive positive sub-dyadic cycle
     (`k ≥ 2`, `xMax < 2 * xMin`) has `k = 2` and `P = 3` (the unique `5 ↔ 7` cycle).

4. **Sparse Rotation-Difference Divisibility & Complete Two-Block `(1^a, 2^b)` Exclusion:**
   - `generalized_single_site_diff_dvd` and `no_nontrivial_cycle_single_site_diff_le_three`:
     on ANY nontrivial positive integral Collatz cycle (no height ratio bound, no balancedness),
     no two rotations can agree on all prefix sums except a single site with gap `Δ ∈ {1, 2, 3}`.
   - `generalized_two_site_diff_dvd`: if two rotations agree everywhere except two indices
     `t₁ < t₂`, then `(2^P - 3^k : ℤ)` divides
     `c * (3^(t₂ - t₁) * (2^(pref a j t₁) - 2^(pref a i t₁)) + (2^(pref a j t₂) - 2^(pref a i t₂)))`.
   - `two_block_one_two_denom_dvd` & `no_nontrivial_cycle_two_block_one_two_of_rhin`:
     unconditional exact divisibilities `D ∣ (3^a - 2^a)` and `D ∣ (4^b - 3^b)` for every
     two-block cycle word `1^a 2^b` (`a ≥ 1, b ≥ 1`, unbounded height ratio `(3/2)^a → ∞`),
     plus complete exclusion for all `a, b ≥ 1` under `PeriodicRank.RhinTwoLogBound` (no Barina,
     no `lo` cutoff).
-/

namespace CollatzConjecture.ExactCycleRigidity

open Finset StripPackingCycle StripPackingGapFree SturmianPacking

/-! ### Section 1: Pure `ℕ`/`ℤ` arithmetic lemmas and prefix-sum identities -/

/-- Prefix sum of `t` consecutive exponents starting at index `i`. -/
def pref (a : ℕ → ℕ) (i t : ℕ) : ℕ :=
  ∑ s ∈ Finset.range t, a (i + s)

lemma pref_zero (a : ℕ → ℕ) (i : ℕ) : pref a i 0 = 0 := by simp [pref]

lemma pref_succ (a : ℕ → ℕ) (i t : ℕ) : pref a i (t + 1) = pref a i t + a (i + t) := by
  simp [pref, Finset.sum_range_succ]

lemma pref_succ_shift (a : ℕ → ℕ) (i t : ℕ) :
    pref a (i + 1) t + a i = pref a i (t + 1) := by
  unfold pref
  rw [Finset.sum_range_succ', add_zero]
  congr 1
  apply Finset.sum_congr rfl
  intro s _
  congr 1
  omega

lemma pref_pos_of_pos {a : ℕ → ℕ} {i k : ℕ} (hk : 1 ≤ k) (ha : ∀ r, 1 ≤ a r) :
    1 ≤ pref a i k := by
  have h0 : 0 ∈ Finset.range k := Finset.mem_range.mpr (by omega)
  have hle : a (i + 0) ≤ ∑ s ∈ Finset.range k, a (i + s) :=
    Finset.single_le_sum (f := fun s => a (i + s)) (fun _ _ => Nat.zero_le _) h0
  rw [add_zero] at hle
  have hpos := ha i
  unfold pref
  omega

/-- Exact cyclic telescoping identity valid for EVERY periodic sequence `a` of period `k`:
`∑_{t < k} pref a (i + 1) t + k * a i = ∑_{t < k} pref a i t + pref a 0 k`. -/
lemma cyclic_pref_total_step {a : ℕ → ℕ} {k : ℕ}
    (hper : ∀ i, a (i + k) = a i) (i : ℕ) :
    (∑ t ∈ Finset.range k, pref a (i + 1) t) + k * a i =
      (∑ t ∈ Finset.range k, pref a i t) + pref a 0 k := by
  have hP_eq : pref a i k = pref a 0 k := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have h1 := pref_succ_shift a i k
      have h2 := pref_succ a i k
      have hpk := hper i
      omega
  have hsum_add :
      (∑ t ∈ Finset.range k, pref a (i + 1) t) + k * a i =
        ∑ t ∈ Finset.range k, (pref a (i + 1) t + a i) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul]
  rw [hsum_add]
  have hcongr : ∑ t ∈ Finset.range k, (pref a (i + 1) t + a i) =
      ∑ t ∈ Finset.range k, pref a i (t + 1) :=
    Finset.sum_congr rfl fun t _ => pref_succ_shift a i t
  rw [hcongr]
  have hshift :
      (∑ t ∈ Finset.range k, pref a i (t + 1)) + pref a i 0 =
        (∑ t ∈ Finset.range k, pref a i t) + pref a i k := by
    rw [← Finset.sum_range_succ', ← Finset.sum_range_succ]
  rw [pref_zero, add_zero, hP_eq] at hshift
  exact hshift

/-- Sum of `pref a i t` over a full period `i < k` equals `t * pref a 0 k`. -/
lemma sum_pref_period {a : ℕ → ℕ} {k : ℕ} (hper : ∀ i, a (i + k) = a i) (t : ℕ) :
    ∑ i ∈ Finset.range k, pref a i t = t * pref a 0 k := by
  have hshift : ∀ s : ℕ, ∑ i ∈ Finset.range k, a (i + s) = pref a 0 k := by
    intro s
    induction s with
    | zero => simp [pref]
    | succ s ih =>
      have h1 : (∑ i ∈ Finset.range k, a (i + (s + 1))) + a s =
          (∑ i ∈ Finset.range k, a (i + s)) + a (k + s) := by
        have hL : ∑ i ∈ Finset.range (k + 1), a (i + s) =
            (∑ i ∈ Finset.range k, a (i + (s + 1))) + a s := by
          rw [Finset.sum_range_succ']
          simp only [zero_add]
          congr 1
          apply Finset.sum_congr rfl
          intro i _
          congr 1; omega
        have hR : ∑ i ∈ Finset.range (k + 1), a (i + s) =
            (∑ i ∈ Finset.range k, a (i + s)) + a (k + s) :=
          Finset.sum_range_succ _ k
        omega
      have hper' : a (k + s) = a s := by rw [add_comm]; exact hper s
      omega
  unfold pref
  rw [Finset.sum_comm]
  calc ∑ s ∈ Finset.range t, ∑ i ∈ Finset.range k, a (i + s)
      = ∑ _s ∈ Finset.range t, pref a 0 k := Finset.sum_congr rfl fun s _ => hshift s
    _ = t * pref a 0 k := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]

/-- Exact `ℤ` multi-step affine recurrence for any `3x + c` trajectory. -/
lemma generalized_iter_eq {c : ℤ} {x a : ℕ → ℕ}
    (hstep : ∀ t, (2 : ℤ) ^ (a t) * (x (t + 1) : ℤ) = 3 * (x t : ℤ) + c)
    (i : ℕ) : ∀ r : ℕ,
    (2 : ℤ) ^ (pref a i r) * (x (i + r) : ℤ) =
      (3 : ℤ) ^ r * (x i : ℤ) +
        c * ∑ t ∈ Finset.range r, (3 : ℤ) ^ (r - 1 - t) * (2 : ℤ) ^ (pref a i t)
  | 0 => by simp [pref]
  | r + 1 => by
    have ih := generalized_iter_eq hstep i r
    have hst := hstep (i + r)
    rw [pref_succ, pow_add, mul_assoc, show i + (r + 1) = (i + r) + 1 by omega, hst]
    have h1 : (2 : ℤ) ^ pref a i r * (3 * (x (i + r) : ℤ) + c) =
        3 * ((2 : ℤ) ^ pref a i r * (x (i + r) : ℤ)) + c * (2 : ℤ) ^ pref a i r := by ring
    rw [h1, ih]
    have hsum :
        3 * (∑ t ∈ Finset.range r, (3 : ℤ) ^ (r - 1 - t) * (2 : ℤ) ^ pref a i t) +
          (2 : ℤ) ^ pref a i r =
        ∑ t ∈ Finset.range (r + 1), (3 : ℤ) ^ (r - t) * (2 : ℤ) ^ pref a i t := by
      rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro t ht
      have htr : t < r := Finset.mem_range.mp ht
      rw [show r - t = (r - 1 - t) + 1 by omega, pow_succ']
      ring
    calc 3 * ((3 : ℤ) ^ r * (x i : ℤ) +
            c * ∑ t ∈ Finset.range r, (3 : ℤ) ^ (r - 1 - t) * (2 : ℤ) ^ pref a i t) +
          c * (2 : ℤ) ^ pref a i r
        = (3 : ℤ) ^ (r + 1) * (x i : ℤ) +
            c * (3 * (∑ t ∈ Finset.range r, (3 : ℤ) ^ (r - 1 - t) * (2 : ℤ) ^ pref a i t) +
              (2 : ℤ) ^ pref a i r) := by rw [pow_succ']; ring
      _ = (3 : ℤ) ^ (r + 1) * (x i : ℤ) +
            c * ∑ t ∈ Finset.range (r + 1), (3 : ℤ) ^ (r + 1 - 1 - t) * (2 : ℤ) ^ pref a i t := by
          rw [hsum]; simp only [Nat.add_sub_cancel]

/-- Exact cycle numerator identity for any periodic `3x + c` orbit of period `k`. -/
lemma generalized_cycle_eq {k : ℕ} {c : ℤ} {x a : ℕ → ℕ}
    (hx_per : ∀ i, x (i + k) = x i) (ha_per : ∀ i, a (i + k) = a i)
    (hstep : ∀ t, (2 : ℤ) ^ (a t) * (x (t + 1) : ℤ) = 3 * (x t : ℤ) + c) (i : ℕ) :
    ((2 : ℤ) ^ (pref a 0 k) - (3 : ℤ) ^ k) * (x i : ℤ) =
      c * ∑ t ∈ Finset.range k, (3 : ℤ) ^ (k - 1 - t) * (2 : ℤ) ^ (pref a i t) := by
  have hP : pref a i k = pref a 0 k := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have h1 := pref_succ_shift a i k
      have h2 := pref_succ a i k
      have hpk := ha_per i
      omega
  have hit := generalized_iter_eq hstep i k
  rw [hx_per i, hP] at hit
  linarith

/-- Elementary mod-8 impossibility: `2^P ≠ 3^k + 1` for every `k ≥ 2`. -/
theorem no_pow_two_sub_pow_three_eq_one {P k : ℕ} (hk : 2 ≤ k) :
    2 ^ P ≠ 3 ^ k + 1 := by
  intro heq
  have h3_mod8 : ∀ n : ℕ, 3 ^ n % 8 = 1 ∨ 3 ^ n % 8 = 3 := by
    intro n
    induction n with
    | zero => left; norm_num
    | succ n ih =>
      rw [pow_succ]
      rcases ih with h1 | h3
      · right; omega
      · left; omega
  have h2P_ge : 10 ≤ 2 ^ P := by
    have : 9 ≤ 3 ^ k := le_trans (by norm_num : 9 ≤ 3 ^ 2) (Nat.pow_le_pow_right (by norm_num) hk)
    omega
  have hP4 : 4 ≤ P := by
    by_contra hlt
    have hle : 2 ^ P ≤ 8 := (Nat.pow_le_pow_right (by norm_num) (by omega : P ≤ 3)).trans (by norm_num)
    omega
  have h2_mod8 : 2 ^ P % 8 = 0 := by
    have hsplit : 2 ^ P = 8 * 2 ^ (P - 3) := by
      rw [show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_add, Nat.add_sub_of_le (by omega)]
    rw [hsplit]; omega
  rcases h3_mod8 k with h1 | h3 <;> omega

/-- Elementary classification of `3^k = 2^P + 1` (exact `3x - 1` Catalan equation):
the only solutions with `k ≥ 1` are `(k, P) = (1, 1)` and `(k, P) = (2, 3)`. -/
theorem pow_three_sub_pow_two_eq_one_iff {P k : ℕ} (hk : 1 ≤ k) (heq : 3 ^ k = 2 ^ P + 1) :
    (k = 1 ∧ P = 1) ∨ (k = 2 ∧ P = 3) := by
  rcases Nat.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
  · have hm_pos : 1 ≤ m := by omega
    have h3m_ge : 3 ≤ 3 ^ m := le_trans (by norm_num : 3 ≤ 3 ^ 1) (Nat.pow_le_pow_right (by norm_num) hm_pos)
    have hfac : (3 ^ m - 1) * (3 ^ m + 1) = 2 ^ P := by
      have hsq : 3 ^ k = 3 ^ m * 3 ^ m := by rw [hm, pow_add]
      zify [show 1 ≤ 3 ^ m by omega]
      have hsqZ : (3 : ℤ) ^ k = (3 : ℤ) ^ m * (3 : ℤ) ^ m := by exact_mod_cast hsq
      have heqZ : (3 : ℤ) ^ k = (2 : ℤ) ^ P + 1 := by exact_mod_cast heq
      nlinarith
    have hd1 : (3 ^ m - 1) ∣ 2 ^ P := ⟨3 ^ m + 1, hfac.symm⟩
    have hd2 : (3 ^ m + 1) ∣ 2 ^ P := ⟨3 ^ m - 1, by rw [mul_comm]; exact hfac.symm⟩
    obtain ⟨a, _, ha⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd1
    obtain ⟨b, _, hb⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd2
    have hab : 2 ^ a + 2 = 2 ^ b := by omega
    have ha1 : a = 1 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : a = 0 := by omega
        subst this; simp at ha; omega
      · have h2a : 4 ∣ 2 ^ a := by
          have : 2 ^ a = 4 * 2 ^ (a - 2) := by
            rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add, Nat.add_sub_of_le (by omega)]
          exact ⟨2 ^ (a - 2), this⟩
        have hb_ge : 2 ≤ b := by
          by_contra hblt
          have : 2 ^ b ≤ 2 := (Nat.pow_le_pow_right (by norm_num) (by omega : b ≤ 1)).trans (by norm_num)
          omega
        have h2b : 4 ∣ 2 ^ b := by
          have : 2 ^ b = 4 * 2 ^ (b - 2) := by
            rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add, Nat.add_sub_of_le (by omega)]
          exact ⟨2 ^ (b - 2), this⟩
        omega
    rw [ha1] at ha
    have hm1 : m = 1 := by
      by_contra hne
      have : 9 ≤ 3 ^ m := le_trans (by norm_num : 9 ≤ 3 ^ 2) (Nat.pow_le_pow_right (by norm_num) (by omega))
      omega
    have hk2 : k = 2 := by omega
    rw [hk2] at heq
    have hP3 : P = 3 := by
      have h2P : 2 ^ P = 8 := by norm_num at heq; omega
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : 2 ^ P ≤ 4 := (Nat.pow_le_pow_right (by norm_num) (by omega : P ≤ 2)).trans (by norm_num)
        omega
      · have : 16 ≤ 2 ^ P := le_trans (by norm_num : 16 ≤ 2 ^ 4) (Nat.pow_le_pow_right (by norm_num) (by omega))
        omega
    exact Or.inr ⟨hk2, hP3⟩
  · have h3_odd_mod4 : ∀ r : ℕ, 3 ^ (2 * r + 1) % 4 = 3 := by
      intro r
      induction r with
      | zero => norm_num
      | succ r ih =>
        rw [show 2 * (r + 1) + 1 = (2 * r + 1) + 2 by omega, pow_add]
        omega
    have h3m4 : 3 ^ k % 4 = 3 := by rw [hm]; exact h3_odd_mod4 m
    have hP1 : P = 1 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : P = 0 := by omega
        subst this; norm_num at heq
        have : 3 ≤ 3 ^ k := le_trans (by norm_num : 3 ≤ 3 ^ 1) (Nat.pow_le_pow_right (by norm_num) hk)
        omega
      · have h4 : 2 ^ P % 4 = 0 := by
          have : 2 ^ P = 4 * 2 ^ (P - 2) := by
            rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add, Nat.add_sub_of_le (by omega)]
          rw [this]; omega
        omega
    rw [hP1] at heq
    have hk1 : k = 1 := by
      by_contra hne
      have : 9 ≤ 3 ^ k := le_trans (by norm_num : 9 ≤ 3 ^ 2) (Nat.pow_le_pow_right (by norm_num) (by omega))
      omega
    exact Or.inl ⟨hk1, hP1⟩

/-- Coprimality of `D = 2^P - 3^k` with `2` and `3` whenever `P ≥ 1` and `k ≥ 1`. -/
lemma denom_isCoprime_two_three {P k : ℕ} (hP : 1 ≤ P) (hk : 1 ≤ k) :
    IsCoprime ((2 : ℤ) ^ P - (3 : ℤ) ^ k) 2 ∧ IsCoprime ((2 : ℤ) ^ P - (3 : ℤ) ^ k) 3 := by
  have h2 : IsCoprime ((2 : ℤ) ^ P - (3 : ℤ) ^ k) 2 := by
    have hodd : ((2 : ℤ) ^ P - (3 : ℤ) ^ k) % 2 = 1 := by
      have h2e : ((2 : ℤ) ^ P) % 2 = 0 := by
        rw [show P = (P - 1) + 1 by omega, pow_succ]; omega
      have h3o : ((3 : ℤ) ^ k) % 2 = 1 := by
        induction k with
        | zero => omega
        | succ n ih =>
          cases n with
          | zero => norm_num
          | succ m =>
            rw [pow_succ]
            have := ih (by omega)
            omega
      omega
    exact ⟨1, -(((2 : ℤ) ^ P - (3 : ℤ) ^ k) / 2), by omega⟩
  have h3 : IsCoprime ((2 : ℤ) ^ P - (3 : ℤ) ^ k) 3 := by
    have h3k : ((3 : ℤ) ^ k) % 3 = 0 := by
      rw [show k = (k - 1) + 1 by omega, pow_succ]; omega
    have h2m3 : ∀ n : ℕ, 1 ≤ n → ((2 : ℤ) ^ n) % 3 = 1 ∨ ((2 : ℤ) ^ n) % 3 = 2 := by
      intro n hn
      induction n with
      | zero => omega
      | succ n ih =>
        cases n with
        | zero => right; norm_num
        | succ m =>
          rw [pow_succ]
          rcases ih (by omega) with h1 | h2 <;> [right; left] <;> omega
    rcases h2m3 P hP with h1 | h2
    · exact ⟨1, -(((2 : ℤ) ^ P - (3 : ℤ) ^ k) / 3), by omega⟩
    · exact ⟨-1, (((2 : ℤ) ^ P - (3 : ℤ) ^ k) / 3 + 1), by omega⟩
  exact ⟨h2, h3⟩

lemma denom_ne_zero {P k : ℕ} (hP : 1 ≤ P) (hk : 1 ≤ k) :
    (2 : ℤ) ^ P - (3 : ℤ) ^ k ≠ 0 := by
  intro heq
  have h2 := (denom_isCoprime_two_three hP hk).1
  rw [heq] at h2
  obtain ⟨a, b, hab⟩ := h2
  omega

/-! ### Section 2: Sparse rotation-difference divisibility and 1-balanced `3x + c` theorem -/

/-- **Single-Site Rotation-Difference Divisibility (all `3x + c` maps):**
If two rotations `i, j` of a `3x + c` cycle agree on all prefix sums `t < k` except a single
index `t* < k` where `pref a j t* = pref a i t* + Δ`, then `(2^P - 3^k : ℤ) ∣ c * (2^Δ - 1)`. -/
theorem generalized_single_site_diff_dvd {k : ℕ} {c : ℤ} {x a : ℕ → ℕ}
    (hk : 1 ≤ k) (hx_per : ∀ i, x (i + k) = x i) (ha_per : ∀ i, a (i + k) = a i)
    (ha_pos : ∀ i, 1 ≤ a i)
    (hstep : ∀ t, (2 : ℤ) ^ (a t) * (x (t + 1) : ℤ) = 3 * (x t : ℤ) + c)
    {i j tStar Δ : ℕ} (htStar : tStar < k)
    (heq_other : ∀ t < k, t ≠ tStar → pref a j t = pref a i t)
    (hdiff : pref a j tStar = pref a i tStar + Δ) :
    ((2 : ℤ) ^ (pref a 0 k) - (3 : ℤ) ^ k) ∣ c * ((2 : ℤ) ^ Δ - 1) := by
  set P := pref a 0 k
  set D : ℤ := (2 : ℤ) ^ P - (3 : ℤ) ^ k
  have hP_pos : 1 ≤ P := pref_pos_of_pos hk ha_pos
  have hi := generalized_cycle_eq hx_per ha_per hstep i
  have hj := generalized_cycle_eq hx_per ha_per hstep j
  have hsub : D * ((x j : ℤ) - (x i : ℤ)) =
      c * ((3 : ℤ) ^ (k - 1 - tStar) * (2 : ℤ) ^ (pref a i tStar) * ((2 : ℤ) ^ Δ - 1)) := by
    have hsum_diff :
        (∑ t ∈ Finset.range k, (3 : ℤ) ^ (k - 1 - t) * (2 : ℤ) ^ (pref a j t)) -
        (∑ t ∈ Finset.range k, (3 : ℤ) ^ (k - 1 - t) * (2 : ℤ) ^ (pref a i t)) =
        (3 : ℤ) ^ (k - 1 - tStar) * (2 : ℤ) ^ (pref a i tStar) * ((2 : ℤ) ^ Δ - 1) := by
      rw [← Finset.sum_sub_distrib,
        Finset.sum_eq_single tStar
          (fun t ht hne => by rw [heq_other t (Finset.mem_range.mp ht) hne, sub_self])
          (fun hnot => absurd (Finset.mem_range.mpr htStar) hnot)]
      rw [hdiff, pow_add]
      ring
    calc D * ((x j : ℤ) - (x i : ℤ)) = D * (x j : ℤ) - D * (x i : ℤ) := by ring
      _ = c * ((∑ t ∈ Finset.range k, (3 : ℤ) ^ (k - 1 - t) * (2 : ℤ) ^ (pref a j t)) -
            (∑ t ∈ Finset.range k, (3 : ℤ) ^ (k - 1 - t) * (2 : ℤ) ^ (pref a i t))) := by
          rw [hi, hj]; ring
      _ = c * ((3 : ℤ) ^ (k - 1 - tStar) * (2 : ℤ) ^ (pref a i tStar) * ((2 : ℤ) ^ Δ - 1)) := by
          rw [hsum_diff]
  have hdvd_prod : D ∣ ((3 : ℤ) ^ (k - 1 - tStar) * (2 : ℤ) ^ (pref a i tStar)) * (c * ((2 : ℤ) ^ Δ - 1)) :=
    ⟨(x j : ℤ) - (x i : ℤ), by linear_combination -hsub⟩
  have hcop2 := (denom_isCoprime_two_three hP_pos hk).1
  have hcop3 := (denom_isCoprime_two_three hP_pos hk).2
  have hcop : IsCoprime D ((3 : ℤ) ^ (k - 1 - tStar) * (2 : ℤ) ^ (pref a i tStar)) :=
    (hcop3.pow_right).mul_right (hcop2.pow_right)
  exact hcop.dvd_of_dvd_mul_left hdvd_prod

/-- **Two-Site Rotation-Difference Divisibility (all `3x + c` maps):**
If two rotations `i, j` agree on all prefix sums `t < k` except two indices `t₁ < t₂ < k`, then
`D ∣ c * (3^(t₂ - t₁) * (2^(pref a j t₁) - 2^(pref a i t₁)) + (2^(pref a j t₂) - 2^(pref a i t₂)))`. -/
theorem generalized_two_site_diff_dvd {k : ℕ} {c : ℤ} {x a : ℕ → ℕ}
    (hk : 1 ≤ k) (hx_per : ∀ i, x (i + k) = x i) (ha_per : ∀ i, a (i + k) = a i)
    (ha_pos : ∀ i, 1 ≤ a i)
    (hstep : ∀ t, (2 : ℤ) ^ (a t) * (x (t + 1) : ℤ) = 3 * (x t : ℤ) + c)
    {i j t₁ t₂ : ℕ} (ht₁₂ : t₁ < t₂) (ht₂ : t₂ < k)
    (heq_other : ∀ t < k, t ≠ t₁ → t ≠ t₂ → pref a j t = pref a i t) :
    ((2 : ℤ) ^ (pref a 0 k) - (3 : ℤ) ^ k) ∣
      c * ((3 : ℤ) ^ (t₂ - t₁) * ((2 : ℤ) ^ (pref a j t₁) - (2 : ℤ) ^ (pref a i t₁)) +
        ((2 : ℤ) ^ (pref a j t₂) - (2 : ℤ) ^ (pref a i t₂))) := by
  set P := pref a 0 k
  set D : ℤ := (2 : ℤ) ^ P - (3 : ℤ) ^ k
  have hP_pos : 1 ≤ P := pref_pos_of_pos hk ha_pos
  have hi := generalized_cycle_eq hx_per ha_per hstep i
  have hj := generalized_cycle_eq hx_per ha_per hstep j
  have hsum_diff :
      (∑ t ∈ Finset.range k, (3 : ℤ) ^ (k - 1 - t) * (2 : ℤ) ^ (pref a j t)) -
      (∑ t ∈ Finset.range k, (3 : ℤ) ^ (k - 1 - t) * (2 : ℤ) ^ (pref a i t)) =
      (3 : ℤ) ^ (k - 1 - t₂) *
        ((3 : ℤ) ^ (t₂ - t₁) * ((2 : ℤ) ^ (pref a j t₁) - (2 : ℤ) ^ (pref a i t₁)) +
          ((2 : ℤ) ^ (pref a j t₂) - (2 : ℤ) ^ (pref a i t₂))) := by
    rw [← Finset.sum_sub_distrib]
    have hpair : ({t₁, t₂} : Finset ℕ) ⊆ Finset.range k := by
      intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl <;> exact Finset.mem_range.mpr (by omega)
    have hzero : ∀ t ∈ Finset.range k, t ∉ ({t₁, t₂} : Finset ℕ) →
        (3 : ℤ) ^ (k - 1 - t) * (2 : ℤ) ^ pref a j t -
        (3 : ℤ) ^ (k - 1 - t) * (2 : ℤ) ^ pref a i t = 0 := by
      intro t ht hnot
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      rw [heq_other t (Finset.mem_range.mp ht) hnot.1 hnot.2, sub_self]
    rw [← Finset.sum_subset hpair hzero, Finset.sum_pair (by omega : t₁ ≠ t₂)]
    have hpow : (3 : ℤ) ^ (k - 1 - t₁) = (3 : ℤ) ^ (k - 1 - t₂) * (3 : ℤ) ^ (t₂ - t₁) := by
      rw [← pow_add, show (k - 1 - t₂) + (t₂ - t₁) = k - 1 - t₁ by omega]
    rw [hpow]; ring
  have hsub : D * ((x j : ℤ) - (x i : ℤ)) =
      (3 : ℤ) ^ (k - 1 - t₂) *
        (c * ((3 : ℤ) ^ (t₂ - t₁) * ((2 : ℤ) ^ (pref a j t₁) - (2 : ℤ) ^ (pref a i t₁)) +
          ((2 : ℤ) ^ (pref a j t₂) - (2 : ℤ) ^ (pref a i t₂)))) := by
    calc D * ((x j : ℤ) - (x i : ℤ)) = D * (x j : ℤ) - D * (x i : ℤ) := by ring
      _ = c * ((∑ t ∈ Finset.range k, (3 : ℤ) ^ (k - 1 - t) * (2 : ℤ) ^ (pref a j t)) -
            (∑ t ∈ Finset.range k, (3 : ℤ) ^ (k - 1 - t) * (2 : ℤ) ^ (pref a i t))) := by
          rw [hi, hj]; ring
      _ = _ := by rw [hsum_diff]; ring
  have hcop3 : IsCoprime D ((3 : ℤ) ^ (k - 1 - t₂)) :=
    (denom_isCoprime_two_three hP_pos hk).2.pow_right
  exact hcop3.dvd_of_dvd_mul_left ⟨(x j : ℤ) - (x i : ℤ), by linear_combination -hsub⟩

/-- **Flagship Theorem 1 (1-Balanced Generalized `3x + c` Rigidity):**
For ANY integer `c` and ANY primitive periodic `3x + c` orbit of length `k ≥ 2` whose
exponent sequence `a` is 1-balanced (`∀ t < k, ∀ i j, pref a i t ≤ pref a j t + 1`),
the cycle denominator `2^P - 3^k` MUST divide `c`. -/
theorem generalized_balanced_one_denom_dvd {k : ℕ} {c : ℤ} {x a : ℕ → ℕ}
    (hk2 : 2 ≤ k) (hx_per : ∀ i, x (i + k) = x i) (ha_per : ∀ i, a (i + k) = a i)
    (ha_pos : ∀ i, 1 ≤ a i)
    (hprim : ∀ i < k, ∀ j < k, x i = x j → i = j)
    (hstep : ∀ t, (2 : ℤ) ^ (a t) * (x (t + 1) : ℤ) = 3 * (x t : ℤ) + c)
    (hbal : ∀ t < k, ∀ i j, pref a i t ≤ pref a j t + 1) :
    ((2 : ℤ) ^ (pref a 0 k) - (3 : ℤ) ^ k) ∣ c := by
  have hkpos : 0 < k := by omega
  set P := pref a 0 k with hP_def
  have hP_pos : 1 ≤ P := pref_pos_of_pos (by omega) ha_pos
  have hD_ne : (2 : ℤ) ^ P - (3 : ℤ) ^ k ≠ 0 := denom_ne_zero hP_pos (by omega)
  -- Step 1: Averaging + 1-balancedness forces `pref a i t ∈ {⌊t*P/k⌋, ⌊t*P/k⌋ + 1}`
  have hpref_bounds : ∀ t < k, ∀ i, (t * P) / k ≤ pref a i t ∧ pref a i t ≤ (t * P) / k + 1 := by
    intro t ht i
    have hsum : ∑ j ∈ Finset.range k, pref a j t = t * P := by
      rw [hP_def]; exact sum_pref_period ha_per t
    have hper_pref : ∀ r n, pref a (n + k) r = pref a n r := by
      intro r n
      unfold pref
      apply Finset.sum_congr rfl
      intro s _
      rw [show n + k + s = (n + s) + k by omega, ha_per]
    have hmod_pref : ∀ r n, pref a (n % k) r = pref a n r := by
      intro r n
      have hdiv : n = n % k + k * (n / k) := by have := Nat.div_add_mod n k; omega
      conv_rhs => rw [hdiv]
      induction (n / k) with
      | zero => simp
      | succ q ih =>
        rw [Nat.mul_succ, ← add_assoc, hper_pref, ih]
    constructor
    · by_contra hlt
      push Not at hlt
      have hle_all : ∀ j ∈ Finset.range k, pref a j t ≤ (t * P) / k := fun j _ => by
        have := hbal t ht j i; omega
      have hstrict : pref a (i % k) t < (t * P) / k := by rw [hmod_pref]; omega
      have hsum_lt : ∑ j ∈ Finset.range k, pref a j t < ∑ _j ∈ Finset.range k, ((t * P) / k) :=
        Finset.sum_lt_sum hle_all ⟨i % k, Finset.mem_range.mpr (Nat.mod_lt i hkpos), hstrict⟩
      rw [hsum, Finset.sum_const, Finset.card_range, smul_eq_mul] at hsum_lt
      have := Nat.div_mul_le_self (t * P) k
      rw [mul_comm] at this
      omega
    · by_contra hgt
      push Not at hgt
      have hge_all : ∀ j ∈ Finset.range k, (t * P) / k + 1 ≤ pref a j t := fun j _ => by
        have := hbal t ht i j; omega
      have hstrict : (t * P) / k + 1 < pref a (i % k) t := by rw [hmod_pref]; omega
      have hsum_gt : ∑ _j ∈ Finset.range k, ((t * P) / k + 1) < ∑ j ∈ Finset.range k, pref a j t :=
        Finset.sum_lt_sum hge_all ⟨i % k, Finset.mem_range.mpr (Nat.mod_lt i hkpos), hstrict⟩
      rw [hsum, Finset.sum_const, Finset.card_range, smul_eq_mul] at hsum_gt
      have hdm := Nat.div_add_mod (t * P) k
      have hml := Nat.mod_lt (t * P) hkpos
      have : t * P < k * ((t * P) / k + 1) := by linarith
      omega
  -- Step 2: Primitivity forces `Nat.Coprime P k`
  have hcop : Nat.Coprime P k := by
    by_contra hnot
    set g := Nat.gcd P k
    have hg_gt1 : 1 < g := by
      have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right P hkpos
      have : g ≠ 1 := hnot
      omega
    set t := k / g
    have hg_dvd_k : g ∣ k := Nat.gcd_dvd_right P k
    have hg_dvd_P : g ∣ P := Nat.gcd_dvd_left P k
    have ht_pos : 1 ≤ t := by
      have : g ≤ k := Nat.le_of_dvd hkpos hg_dvd_k
      exact Nat.div_pos this (by omega)
    have ht_lt : t < k := Nat.div_lt_self hkpos hg_gt1
    have hkdvd : k ∣ t * P := by
      obtain ⟨p', hp'⟩ := hg_dvd_P
      obtain ⟨k', hk'⟩ := hg_dvd_k
      have ht_eq : t = k' := by
        show k / g = k'
        rw [hk', Nat.mul_div_cancel_left _ (by omega)]
      rw [ht_eq, hp', hk']
      exact ⟨p', by ring⟩
    have hmul_div : k * ((t * P) / k) = t * P := Nat.mul_div_cancel' hkdvd
    have hall_eq : ∀ i < k, pref a i t = (t * P) / k := by
      intro i hi
      by_contra hne
      have hge : ∀ j ∈ Finset.range k, (t * P) / k ≤ pref a j t :=
        fun j _ => (hpref_bounds t ht_lt j).1
      have hgt : (t * P) / k < pref a i t := by
        have := (hpref_bounds t ht_lt i).1; omega
      have hsum_gt : ∑ _j ∈ Finset.range k, ((t * P) / k) < ∑ j ∈ Finset.range k, pref a j t :=
        Finset.sum_lt_sum hge ⟨i, Finset.mem_range.mpr hi, hgt⟩
      have hsum_t : ∑ j ∈ Finset.range k, pref a j t = t * P := by
        rw [hP_def]; exact sum_pref_period ha_per t
      rw [hsum_t, Finset.sum_const, Finset.card_range, smul_eq_mul] at hsum_gt
      omega
    have hall_eq_all : ∀ i, pref a i t = (t * P) / k := by
      intro i
      have hper_pref : ∀ n, pref a (n + k) t = pref a n t := fun n => by
        unfold pref; apply Finset.sum_congr rfl; intro s _
        rw [show n + k + s = (n + s) + k by omega, ha_per]
      have hmod : pref a (i % k) t = pref a i t := by
        have hdiv : i = i % k + k * (i / k) := by have := Nat.div_add_mod i k; omega
        conv_rhs => rw [hdiv]
        induction (i / k) with
        | zero => simp
        | succ q ih => rw [Nat.mul_succ, ← add_assoc, hper_pref, ih]
      rw [← hmod]
      exact hall_eq (i % k) (Nat.mod_lt i hkpos)
    have ha_tper : ∀ i, a (i + t) = a i := by
      intro i
      have h1 := pref_succ_shift a i t
      have h2 := pref_succ a i t
      have h3 := hall_eq_all i
      have h4 := hall_eq_all (i + 1)
      omega
    have hpref_tper : ∀ r, pref a t r = pref a 0 r := by
      intro r
      unfold pref
      apply Finset.sum_congr rfl
      intro s _
      rw [zero_add, add_comm t s, ha_tper]
    have h0 := generalized_cycle_eq hx_per ha_per hstep 0
    have ht_eq := generalized_cycle_eq hx_per ha_per hstep t
    have hsum_eq :
        (∑ r ∈ Finset.range k, (3 : ℤ) ^ (k - 1 - r) * (2 : ℤ) ^ pref a t r) =
        (∑ r ∈ Finset.range k, (3 : ℤ) ^ (k - 1 - r) * (2 : ℤ) ^ pref a 0 r) :=
      Finset.sum_congr rfl fun r _ => by rw [hpref_tper r]
    rw [hsum_eq, ← h0] at ht_eq
    have hx_eq : x t = x 0 := by
      have : (x t : ℤ) = (x 0 : ℤ) := mul_left_cancel₀ hD_ne ht_eq
      exact_mod_cast this
    have ht0 : t = 0 := hprim t ht_lt 0 hkpos hx_eq
    omega
  -- Step 3: Centered sum `Φ(i) = ∑_{t < k} (pref a i t - ⌊t*P/k⌋) ∈ {0, ..., k - 1}`
  let base := ∑ t ∈ Finset.range k, (t * P) / k
  let Φ : ℕ → ℕ := fun i => ∑ t ∈ Finset.range k, (pref a i t - (t * P) / k)
  have hΦ_lt : ∀ i, Φ i < k := by
    intro i
    have h0 : pref a i 0 - (0 * P) / k = 0 := by simp [pref_zero]
    have hsum_split : Φ i = ∑ t ∈ Finset.Ico 1 k, (pref a i t - (t * P) / k) := by
      unfold Φ
      have hr : Finset.range k = insert 0 (Finset.Ico 1 k) := by
        ext t; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [hr, Finset.sum_insert (by simp), h0, zero_add]
    rw [hsum_split]
    calc ∑ t ∈ Finset.Ico 1 k, (pref a i t - (t * P) / k)
        ≤ ∑ _t ∈ Finset.Ico 1 k, 1 := by
          apply Finset.sum_le_sum; intro t ht
          have := (hpref_bounds t (Finset.mem_Ico.mp ht).2 i).2; omega
      _ = k - 1 := by simp
      _ < k := by omega
  have hΦ_add_base : ∀ i, Φ i + base = ∑ t ∈ Finset.range k, pref a i t := by
    intro i
    unfold Φ base
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro t ht
    exact Nat.sub_add_cancel (hpref_bounds t (Finset.mem_range.mp ht) i).1
  have hΦ_step : ∀ i, Φ (i + 1) + k * a i = Φ i + P := by
    intro i
    have htot := cyclic_pref_total_step ha_per i
    have h1 := hΦ_add_base (i + 1)
    have h2 := hΦ_add_base i
    omega
  have hΦ_mod : ∀ i, Φ i = (Φ 0 + i * P) % k := by
    intro i
    have hmod : Φ i % k = (Φ 0 + i * P) % k := by
      induction i with
      | zero => simp
      | succ i ih =>
        have hst := hΦ_step i
        have h1 : (Φ (i + 1) + k * a i) % k = Φ (i + 1) % k := by
          rw [add_comm, Nat.mul_add_mod]
        rw [← h1, hst, Nat.add_mod (Φ i) P k, ih, show (i + 1) * P = i * P + P by ring,
          ← add_assoc, Nat.add_mod (Φ 0 + i * P) P k]
    rw [← Nat.mod_eq_of_lt (hΦ_lt i), hmod]
  -- Step 4: Bijectivity of `i ↦ (Φ 0 + i * P) % k` on `range k` yields `i₀, i₁` with `Φ i₀ = 0, Φ i₁ = 1`
  have hΦ_inj : Set.InjOn Φ (Finset.range k : Set ℕ) := by
    intro i hi j hj hij
    rw [Finset.mem_coe, Finset.mem_range] at hi hj
    rw [hΦ_mod i, hΦ_mod j] at hij
    have hcong : ∀ u v, u < k → v < k → u ≤ v → (Φ 0 + u * P) % k = (Φ 0 + v * P) % k → u = v := by
      intro u v hu hv huv heq
      have hkdvd : k ∣ (v - u) * P := by
        have hsub : (Φ 0 + v * P) = (Φ 0 + u * P) + (v - u) * P := by
          have : u * P ≤ v * P := Nat.mul_le_mul_right P huv
          rw [Nat.sub_mul]; omega
        have h1 : ((Φ 0 + u * P) + (v - u) * P) % k = (Φ 0 + u * P) % k := by
          rw [← hsub, heq]
        have h2 : ((Φ 0 + u * P) % k + ((v - u) * P) % k) % k = (Φ 0 + u * P) % k := by
          rwa [Nat.add_mod] at h1
        have hlt1 : (Φ 0 + u * P) % k < k := Nat.mod_lt _ hkpos
        have hlt2 : ((v - u) * P) % k < k := Nat.mod_lt _ hkpos
        have hzero : ((v - u) * P) % k = 0 := by
          by_cases hsum : (Φ 0 + u * P) % k + ((v - u) * P) % k < k
          · rw [Nat.mod_eq_of_lt hsum] at h2; omega
          · have hmod_sub : ((Φ 0 + u * P) % k + ((v - u) * P) % k) % k =
                (Φ 0 + u * P) % k + ((v - u) * P) % k - k := by
              rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
            rw [hmod_sub] at h2; omega
        exact Nat.dvd_of_mod_eq_zero hzero
      have hkdvd' : k ∣ v - u := hcop.symm.dvd_of_dvd_mul_right hkdvd
      have hvu_lt : v - u < k := by omega
      have hvu0 : v - u = 0 := Nat.eq_zero_of_dvd_of_lt hkdvd' hvu_lt
      omega
    rcases le_total i j with hle | hle
    · exact hcong i j hi hj hle hij
    · exact (hcong j i hj hi hle hij.symm).symm
  have hΦ_surj : (Finset.range k).image Φ = Finset.range k := by
    apply Finset.eq_of_subset_of_card_le
    · intro v hv
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
      exact Finset.mem_range.mpr (hΦ_lt i)
    · rw [Finset.card_image_of_injOn hΦ_inj]
  have h0_mem : 0 ∈ (Finset.range k).image Φ := by rw [hΦ_surj]; exact Finset.mem_range.mpr hkpos
  have h1_mem : 1 ∈ (Finset.range k).image Φ := by rw [hΦ_surj]; exact Finset.mem_range.mpr (by omega)
  obtain ⟨i₀, _, hi₀⟩ := Finset.mem_image.mp h0_mem
  obtain ⟨i₁, _, hi₁⟩ := Finset.mem_image.mp h1_mem
  -- Step 5: `Φ i₀ = 0` and `Φ i₁ = 1` give a unique site `tStar < k` with unit step `Δ = 1`
  have hi₀_eq : ∀ t < k, pref a i₀ t = (t * P) / k := by
    intro t ht
    have hzero : pref a i₀ t - (t * P) / k = 0 :=
      (Finset.sum_eq_zero_iff.mp hi₀) t (Finset.mem_range.mpr ht)
    have hge := (hpref_bounds t ht i₀).1
    omega
  set diffSet := (Finset.range k).filter (fun t => pref a i₁ t ≠ (t * P) / k)
  have hdiff_card : diffSet.card = 1 := by
    have hsum_eq_card : Φ i₁ = diffSet.card := by
      unfold Φ
      rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.range k)
        (p := fun t => pref a i₁ t ≠ (t * P) / k)]
      have hzero : ∑ t ∈ (Finset.range k).filter (fun t => ¬pref a i₁ t ≠ (t * P) / k),
          (pref a i₁ t - (t * P) / k) = 0 := by
        apply Finset.sum_eq_zero; intro t ht
        have := (Finset.mem_filter.mp ht).2; push Not at this; omega
      rw [hzero, add_zero]
      calc ∑ t ∈ diffSet, (pref a i₁ t - (t * P) / k)
          = ∑ _t ∈ diffSet, 1 := by
            apply Finset.sum_congr rfl; intro t ht
            have hmem := Finset.mem_filter.mp ht
            have hb := hpref_bounds t (Finset.mem_range.mp hmem.1) i₁
            omega
        _ = diffSet.card := by simp
    omega
  obtain ⟨tStar, htStar_eq⟩ := Finset.card_eq_one.mp hdiff_card
  have htStar_mem : tStar ∈ diffSet := by rw [htStar_eq]; simp
  have htStar_lt : tStar < k := Finset.mem_range.mp (Finset.mem_filter.mp htStar_mem).1
  have htStar_ne : pref a i₁ tStar ≠ (tStar * P) / k := (Finset.mem_filter.mp htStar_mem).2
  have htStar_step : pref a i₁ tStar = pref a i₀ tStar + 1 := by
    have hb := hpref_bounds tStar htStar_lt i₁
    rw [hi₀_eq tStar htStar_lt]; omega
  have heq_other : ∀ t < k, t ≠ tStar → pref a i₁ t = pref a i₀ t := by
    intro t ht hne
    have hnot : t ∉ diffSet := by rw [htStar_eq]; simpa using hne
    have hnot' : ¬(pref a i₁ t ≠ (t * P) / k) := fun h =>
      hnot (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht, h⟩)
    push Not at hnot'
    rw [hnot', hi₀_eq t ht]
  have hdvd := generalized_single_site_diff_dvd (by omega : 1 ≤ k) hx_per ha_per ha_pos hstep
    htStar_lt heq_other htStar_step
  simpa using hdvd

/-! ### Section 3: Exact cyclic rotation and sub-dyadic `3x + c` classification -/

/-- **Flagship Theorem 2 (Exact Sub-Dyadic `3x + c` Classification):**
For ANY integer `c` and ANY primitive periodic `3x + c` orbit of length `k ≥ 2` bounded by
`xMin ≤ x i ≤ xMax` with:
- `xMax < 2 * xMin`,
- `3 * xMax < 6 * xMin + c` (automatic from `xMax < 2 * xMin` whenever `c ≥ -1`),
- `c ≤ 2 * xMin`,
the exponent sequence `a` is 1-balanced and therefore `(2^P - 3^k : ℤ) ∣ c`. -/
theorem generalized_subdyadic_denom_dvd {k : ℕ} {c : ℤ} {x a : ℕ → ℕ}
    (hk2 : 2 ≤ k) (hx_per : ∀ i, x (i + k) = x i) (ha_per : ∀ i, a (i + k) = a i)
    (ha_pos : ∀ i, 1 ≤ a i)
    (hprim : ∀ i < k, ∀ j < k, x i = x j → i = j)
    (hstep : ∀ t, (2 : ℤ) ^ (a t) * (x (t + 1) : ℤ) = 3 * (x t : ℤ) + c)
    {xMin xMax : ℕ} (hband : ∀ i, xMin ≤ x i ∧ x i ≤ xMax)
    (hsub : xMax < 2 * xMin)
    (hsep : 3 * (xMax : ℤ) < 6 * (xMin : ℤ) + c)
    (hc_ub : c ≤ 2 * (xMin : ℤ)) :
    ((2 : ℤ) ^ (pref a 0 k) - (3 : ℤ) ^ k) ∣ c := by
  classical
  have hkpos : 0 < k := by omega
  have hx_mod : ∀ i, x (i % k) = x i := by
    intro i
    have hdiv : i = i % k + k * (i / k) := by have := Nat.div_add_mod i k; omega
    conv_rhs => rw [hdiv]
    induction (i / k) with
    | zero => simp
    | succ q ih => rw [Nat.mul_succ, ← add_assoc, hx_per, ih]
  have ha_mod : ∀ i, a (i % k) = a i := by
    intro i
    have hdiv : i = i % k + k * (i / k) := by have := Nat.div_add_mod i k; omega
    conv_rhs => rw [hdiv]
    induction (i / k) with
    | zero => simp
    | succ q ih => rw [Nat.mul_succ, ← add_assoc, ha_per, ih]
  -- Exact step dichotomy: `a i ∈ {1, 2}`, determined by `3 * x i + c < 4 * xMin`
  have hdich : ∀ i,
      (3 * (x i : ℤ) + c < 4 * (xMin : ℤ) → a i = 1 ∧ 2 * (x (i + 1) : ℤ) = 3 * (x i : ℤ) + c) ∧
      (4 * (xMin : ℤ) ≤ 3 * (x i : ℤ) + c → a i = 2 ∧ 4 * (x (i + 1) : ℤ) = 3 * (x i : ℤ) + c) := by
    intro i
    have hst := hstep i
    have hlo1 : (xMin : ℤ) ≤ (x (i + 1) : ℤ) := by exact_mod_cast (hband (i + 1)).1
    have hhi1 : (x (i + 1) : ℤ) ≤ (xMax : ℤ) := by exact_mod_cast (hband (i + 1)).2
    have hhi0 : (x i : ℤ) ≤ (xMax : ℤ) := by exact_mod_cast (hband i).2
    have hsubZ : (xMax : ℤ) < 2 * (xMin : ℤ) := by exact_mod_cast hsub
    have ha_le2 : a i ≤ 2 := by
      by_contra hgt
      have h8 : (8 : ℤ) ≤ (2 : ℤ) ^ (a i) :=
        le_trans (by norm_num : (8 : ℤ) ≤ 2 ^ 3) (pow_le_pow_right₀ (by norm_num) (by omega))
      have hge8 : 8 * (xMin : ℤ) ≤ (2 : ℤ) ^ (a i) * (x (i + 1) : ℤ) := by nlinarith
      linarith
    have ha_ge1 : 1 ≤ a i := ha_pos i
    constructor
    · intro hlt
      have ha1 : a i = 1 := by
        by_contra hne
        have ha2 : a i = 2 := by omega
        rw [ha2] at hst; norm_num at hst; linarith
      rw [ha1] at hst; norm_num at hst; exact ⟨ha1, hst⟩
    · intro hge
      have ha2 : a i = 2 := by
        by_contra hne
        have ha1 : a i = 1 := by omega
        rw [ha1] at hst; norm_num at hst; linarith
      rw [ha2] at hst; norm_num at hst; exact ⟨ha2, hst⟩
  -- Sorted states `e : Fin k ↪o ℕ`
  let vals : Finset ℕ := (Finset.range k).image x
  have hcard : vals.card = k := by
    rw [Finset.card_image_of_injOn]
    · exact Finset.card_range k
    · intro i hi j hj heq
      exact hprim i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj) heq
  let e : Fin k ↪o ℕ := vals.orderEmbOfFin hcard
  have he_mem : ∀ m : Fin k, e m ∈ vals := fun m => Finset.orderEmbOfFin_mem vals hcard m
  have he_range : ∀ v ∈ vals, ∃ m : Fin k, e m = v := fun v hv => by
    have : v ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hv
    exact this
  have he_band : ∀ m : Fin k, xMin ≤ e m ∧ e m ≤ xMax := fun m => by
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (he_mem m)
    rw [← hi]; exact hband i
  have hpos_ex : ∀ i : ℕ, ∃ m : Fin k, e m = x i := fun i =>
    he_range (x i) (Finset.mem_image.mpr ⟨i % k, Finset.mem_range.mpr (Nat.mod_lt i hkpos), hx_mod i⟩)
  let pos : ℕ → Fin k := fun i => Classical.choose (hpos_ex i)
  have hpos_spec : ∀ i, e (pos i) = x i := fun i => Classical.choose_spec (hpos_ex i)
  have hidx_ex : ∀ m : Fin k, ∃ i < k, x i = e m := fun m => by
    obtain ⟨i, hi, hval⟩ := Finset.mem_image.mp (he_mem m)
    exact ⟨i, Finset.mem_range.mp hi, hval⟩
  let idx : Fin k → ℕ := fun m => Classical.choose (hidx_ex m)
  have hidx_lt : ∀ m, idx m < k := fun m => (Classical.choose_spec (hidx_ex m)).1
  have hidx_spec : ∀ m, x (idx m) = e m := fun m => (Classical.choose_spec (hidx_ex m)).2
  have hpos_idx : ∀ m, pos (idx m) = m := fun m => e.injective (by rw [hpos_spec, hidx_spec])
  have hidx_pos : ∀ i, idx (pos i) = i % k := fun i =>
    hprim _ (hidx_lt (pos i)) _ (Nat.mod_lt i hkpos) (by rw [hidx_spec, hpos_spec, hx_mod])
  let step : Fin k → Fin k := fun m => pos (idx m + 1)
  have hstep_pos : ∀ i, step (pos i) = pos (i + 1) := fun i => by
    apply e.injective
    simp only [step, hpos_spec, hidx_pos]
    rw [← hx_mod (i % k + 1), show (i % k + 1) % k = (i + 1) % k by
      rw [Nat.add_mod i 1, Nat.add_mod (i % k) 1, Nat.mod_mod], hx_mod]
  have hstep_iter_pos : ∀ t i, step^[t] (pos i) = pos (i + t) := by
    intro t
    induction t with
    | zero => intro i; simp
    | succ t ih => intro i; rw [Function.iterate_succ_apply', ih, hstep_pos, Nat.add_assoc]
  have hstep_bij : Function.Bijective step := by
    refine ⟨?_, ?_⟩
    · intro m₁ m₂ heq
      have h1 : x (idx m₁ + 1) = x (idx m₂ + 1) := by
        have := congrArg e heq; simpa [step, hpos_spec] using this
      have h2 : (idx m₁ + 1) % k = (idx m₂ + 1) % k :=
        hprim _ (Nat.mod_lt _ hkpos) _ (Nat.mod_lt _ hkpos) (by rw [hx_mod, hx_mod]; exact h1)
      have h3 : idx m₁ = idx m₂ := by
        have hm1 := hidx_lt m₁; have hm2 := hidx_lt m₂
        by_cases h1e : idx m₁ + 1 < k <;> by_cases h2e : idx m₂ + 1 < k
        · rw [Nat.mod_eq_of_lt h1e, Nat.mod_eq_of_lt h2e] at h2; omega
        · rw [Nat.mod_eq_of_lt h1e, show idx m₂ + 1 = k by omega, Nat.mod_self] at h2; omega
        · rw [show idx m₁ + 1 = k by omega, Nat.mod_self, Nat.mod_eq_of_lt h2e] at h2; omega
        · omega
      rw [← hpos_idx m₁, ← hpos_idx m₂, h3]
    · intro m
      refine ⟨pos (idx m + (k - 1)), ?_⟩
      rw [hstep_pos]
      apply e.injective
      rw [hpos_spec, show idx m + (k - 1) + 1 = idx m + k by omega, hx_per, hidx_spec]
  -- Partition `Fin k` into `I₁ = {m : 3 * e m + c < 4 * xMin}` of size `p`, and `q = k - p`
  let I₁ : Finset (Fin k) := Finset.univ.filter (fun m => 3 * (e m : ℤ) + c < 4 * (xMin : ℤ))
  set p := I₁.card with hp_def
  set q := k - p with hq_def
  have hcard_lt : ∀ y : Fin k, (Finset.univ.filter (fun z : Fin k => z < y)).card = y.val := by
    intro y
    have : (Finset.univ.filter (fun z : Fin k => z < y)) =
        (Finset.range y.val).attach.image (fun z => ⟨z.val, lt_trans (Finset.mem_range.mp z.2) y.isLt⟩) := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_attach,
        true_and, Subtype.exists, Finset.mem_range]
      exact ⟨fun hlt => ⟨z.val, hlt, Fin.ext rfl⟩, fun ⟨n, hn, hEq⟩ => by cases hEq; exact hn⟩
    rw [this, Finset.card_image_of_injective]
    · simp
    · intro u v huv; exact Subtype.ext (congrArg Fin.val huv)
  have hI₁_iff : ∀ m : Fin k, m.val < p ↔ 3 * (e m : ℤ) + c < 4 * (xMin : ℤ) := by
    have hdown : ∀ m₁ m₂ : Fin k, m₁ ≤ m₂ → m₂ ∈ I₁ → m₁ ∈ I₁ := fun m₁ m₂ hle hm₂ => by
      simp only [I₁, Finset.mem_filter, Finset.mem_univ, true_and] at hm₂ ⊢
      have : (e m₁ : ℤ) ≤ (e m₂ : ℤ) := by exact_mod_cast e.monotone hle
      linarith
    intro m; constructor
    · intro hlt; by_contra hnot
      have hsubI : I₁ ⊆ Finset.univ.filter (fun z : Fin k => z < m) := fun z hz => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        by_contra hge
        exact hnot (Finset.mem_filter.mp (hdown m z (le_of_not_gt hge) hz)).2
      have hle_c := Finset.card_le_card hsubI
      rw [hcard_lt] at hle_c; omega
    · intro hm_lt
      have hmI : m ∈ I₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm_lt⟩
      have hsubI : Finset.univ.filter (fun z : Fin k => z ≤ m) ⊆ I₁ :=
        fun z hz => hdown z m (Finset.mem_filter.mp hz).2 hmI
      have hcard_le : (Finset.univ.filter (fun z : Fin k => z ≤ m)).card = m.val + 1 := by
        have hsp : Finset.univ.filter (fun z : Fin k => z ≤ m) =
            insert m (Finset.univ.filter (fun z : Fin k => z < m)) := by
          ext z; simp [le_iff_eq_or_lt]
        rw [hsp, Finset.card_insert_of_notMem (by simp), hcard_lt]
      have hle_c := Finset.card_le_card hsubI
      rw [hcard_le] at hle_c; omega
  have hstep_eq1 : ∀ m : Fin k, m.val < p →
      a (idx m) = 1 ∧ 2 * (e (step m) : ℤ) = 3 * (e m : ℤ) + c := fun m hm => by
    have h := (hdich (idx m)).1 (by rw [hidx_spec]; exact (hI₁_iff m).mp hm)
    simpa [step, hpos_spec, hidx_spec] using h
  have hstep_eq2 : ∀ m : Fin k, p ≤ m.val →
      a (idx m) = 2 ∧ 4 * (e (step m) : ℤ) = 3 * (e m : ℤ) + c := fun m hm => by
    have hnot : ¬(3 * (e m : ℤ) + c < 4 * (xMin : ℤ)) := fun hlt => by
      have := (hI₁_iff m).mpr hlt; omega
    have h := (hdich (idx m)).2 (by rw [hidx_spec]; linarith)
    simpa [step, hpos_spec, hidx_spec] using h
  -- Prove `(step m).val = (m.val + q) % k`
  have hstep_rot : ∀ m : Fin k, (step m).val = (m.val + q) % k := by
    have horder : ∀ m₁ m₂ : Fin k, step m₁ < step m₂ ↔
        ((p ≤ m₁.val ∧ m₂.val < p) ∨ (m₁.val < p ∧ m₂.val < p ∧ m₁ < m₂) ∨
         (p ≤ m₁.val ∧ p ≤ m₂.val ∧ m₁ < m₂)) := by
      intro m₁ m₂
      rw [← e.lt_iff_lt]
      by_cases h1 : m₁.val < p <;> by_cases h2 : m₂.val < p
      · have he1 := (hstep_eq1 m₁ h1).2; have he2 := (hstep_eq1 m₂ h2).2
        have hem : m₁ < m₂ ↔ (e m₁ : ℤ) < (e m₂ : ℤ) := by rw [← e.lt_iff_lt]; exact_mod_cast Iff.rfl
        constructor
        · intro hlt; right; left; exact ⟨h1, h2, hem.mpr (by omega)⟩
        · rintro (⟨hge, _⟩ | ⟨_, _, hlt⟩ | ⟨hge, _⟩)
          · omega
          · have := hem.mp hlt; omega
          · omega
      · have he1 := (hstep_eq1 m₁ h1).2; have he2 := (hstep_eq2 m₂ (by omega)).2
        have h1ge : (xMin : ℤ) ≤ (e m₁ : ℤ) := by exact_mod_cast (he_band m₁).1
        have h2le : (e m₂ : ℤ) ≤ (xMax : ℤ) := by exact_mod_cast (he_band m₂).2
        have hstrict : (e (step m₂) : ℤ) < (e (step m₁) : ℤ) := by linarith
        constructor
        · intro hlt; omega
        · rintro (⟨hge, _⟩ | ⟨_, h2', _⟩ | ⟨hge, _⟩) <;> omega
      · have he1 := (hstep_eq2 m₁ (by omega)).2; have he2 := (hstep_eq1 m₂ h2).2
        have h1le : (e m₁ : ℤ) ≤ (xMax : ℤ) := by exact_mod_cast (he_band m₁).2
        have h2ge : (xMin : ℤ) ≤ (e m₂ : ℤ) := by exact_mod_cast (he_band m₂).1
        have hstrict : (e (step m₁) : ℤ) < (e (step m₂) : ℤ) := by linarith
        constructor
        · intro _; left; exact ⟨by omega, h2⟩
        · intro _; omega
      · have he1 := (hstep_eq2 m₁ (by omega)).2; have he2 := (hstep_eq2 m₂ (by omega)).2
        have hem : m₁ < m₂ ↔ (e m₁ : ℤ) < (e m₂ : ℤ) := by rw [← e.lt_iff_lt]; exact_mod_cast Iff.rfl
        constructor
        · intro hlt; right; right; exact ⟨by omega, by omega, hem.mpr (by omega)⟩
        · rintro (⟨_, h2'⟩ | ⟨h1', _, _⟩ | ⟨_, _, hlt⟩)
          · omega
          · omega
          · have := hem.mp hlt; omega
    intro m
    have hpre_card : (Finset.univ.filter (fun z : Fin k => step z < step m)).card = (step m).val := by
      rw [← hcard_lt (step m)]
      symm
      apply Finset.card_bij (fun y _ => (Equiv.ofBijective step hstep_bij).symm y)
      · intro y hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
        change (Equiv.ofBijective step hstep_bij) ((Equiv.ofBijective step hstep_bij).symm y) < step m
        rwa [(Equiv.ofBijective step hstep_bij).apply_symm_apply y]
      · intro y₁ _ y₂ _ heq; exact (Equiv.ofBijective step hstep_bij).symm.injective heq
      · intro z hz
        exact ⟨step z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz).2⟩,
          (Equiv.ofBijective step hstep_bij).symm_apply_apply z⟩
    have hge_card : (Finset.univ.filter (fun z : Fin k => p ≤ z.val)).card = q := by
      have hcomp := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin k)))
        (fun z => z.val < p)
      have hltp : (Finset.univ.filter (fun z : Fin k => z.val < p)).card = p := by
        have : Finset.univ.filter (fun z : Fin k => z.val < p) = I₁ := by
          ext z; simp [I₁, hI₁_iff]
        rw [this]
      have hnot : Finset.univ.filter (fun z : Fin k => ¬z.val < p) =
          Finset.univ.filter (fun z : Fin k => p ≤ z.val) := by
        ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
      rw [hltp, hnot, Finset.card_univ, Fintype.card_fin] at hcomp
      omega
    have hp_le_k : p ≤ k := by
      calc p = I₁.card := rfl
        _ ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_le_univ _
        _ = k := Fintype.card_fin k
    by_cases hm : m.val < p
    · have hfilt : Finset.univ.filter (fun z : Fin k => step z < step m) =
          Finset.univ.filter (fun z : Fin k => p ≤ z.val) ∪
          Finset.univ.filter (fun z : Fin k => z < m) := by
        ext z
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, horder z m]
        constructor
        · rintro (⟨hge, _⟩ | ⟨_, _, hlt⟩ | ⟨_, hge, _⟩)
          · exact Or.inl hge
          · exact Or.inr hlt
          · omega
        · rintro (hge | hlt)
          · exact Or.inl ⟨hge, hm⟩
          · exact Or.inr (Or.inl ⟨lt_trans hlt hm, hm, hlt⟩)
      have hdisj : Disjoint (Finset.univ.filter (fun z : Fin k => p ≤ z.val))
          (Finset.univ.filter (fun z : Fin k => z < m)) :=
        Finset.disjoint_left.mpr fun z hz1 hz2 => by
          have := (Finset.mem_filter.mp hz1).2
          have : z.val < m.val := (Finset.mem_filter.mp hz2).2
          omega
      rw [← hpre_card, hfilt, Finset.card_union_of_disjoint hdisj, hge_card, hcard_lt m]
      rw [Nat.mod_eq_of_lt (by omega : m.val + q < k)]; omega
    · have hfilt : Finset.univ.filter (fun z : Fin k => step z < step m) =
          Finset.univ.filter (fun z : Fin k => p ≤ z.val ∧ z < m) := by
        ext z
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, horder z m]
        constructor
        · rintro (⟨_, hlt⟩ | ⟨_, hlt, _⟩ | ⟨hge, _, hlt⟩)
          · omega
          · omega
          · exact ⟨hge, hlt⟩
        · rintro ⟨hge, hlt⟩
          exact Or.inr (Or.inr ⟨hge, by omega, hlt⟩)
      have hsplit : Finset.univ.filter (fun z : Fin k => z < m) =
          Finset.univ.filter (fun z : Fin k => z.val < p) ∪
          Finset.univ.filter (fun z : Fin k => p ≤ z.val ∧ z < m) := by
        ext z
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
        constructor
        · intro hlt
          by_cases hz : z.val < p
          · exact Or.inl hz
          · exact Or.inr ⟨by omega, hlt⟩
        · rintro (hz | ⟨_, hlt⟩)
          · show z.val < m.val; omega
          · exact hlt
      have hdisj : Disjoint (Finset.univ.filter (fun z : Fin k => z.val < p))
          (Finset.univ.filter (fun z : Fin k => p ≤ z.val ∧ z < m)) :=
        Finset.disjoint_left.mpr fun z hz1 hz2 => by
          have := (Finset.mem_filter.mp hz1).2
          have := (Finset.mem_filter.mp hz2).2.1
          omega
      have hltp : (Finset.univ.filter (fun z : Fin k => z.val < p)).card = p := by
        have : Finset.univ.filter (fun z : Fin k => z.val < p) = I₁ := by
          ext z; simp [I₁, hI₁_iff]
        rw [this]
      have hcard_eq := congrArg Finset.card hsplit
      rw [hcard_lt m, Finset.card_union_of_disjoint hdisj, hltp] at hcard_eq
      have hstep_val : (step m).val = m.val - p := by
        rw [← hpre_card, hfilt]; omega
      rw [hstep_val]
      have hadd : m.val + q = (m.val - p) + k := by omega
      have hlt_sub : m.val - p < k := by have := m.isLt; omega
      rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt hlt_sub]
  -- Exact Christoffel prefix-sum formula `pref a i t = t + ((pos i).val + t * q) / k`
  have hstep_iter_val : ∀ t (m : Fin k), (step^[t] m).val = (m.val + t * q) % k := by
    intro t
    induction t with
    | zero => intro m; simp [Nat.mod_eq_of_lt m.isLt]
    | succ t ih =>
      intro m
      rw [Function.iterate_succ_apply', hstep_rot, ih,
        show m.val + (t + 1) * q = (m.val + t * q) + q by ring,
        Nat.add_mod ((m.val + t * q) % k), Nat.mod_mod, ← Nat.add_mod]
  have hpref_formula : ∀ i t, pref a i t = t + ((pos i).val + t * q) / k := by
    intro i t
    induction t with
    | zero => simp [pref_zero, Nat.div_eq_of_lt (pos i).isLt]
    | succ t ih =>
      rw [pref_succ, ih]
      set m := step^[t] (pos i)
      have hm_eq : m = pos (i + t) := hstep_iter_pos t i
      have hm_val : m.val = ((pos i).val + t * q) % k := hstep_iter_val t (pos i)
      have ha_eq : a (i + t) = a (idx m) := by
        rw [hm_eq, hidx_pos, ha_mod]
      have hstep_a : a (idx m) = 1 + (m.val + q) / k := by
        by_cases hmp : m.val < p
        · rw [(hstep_eq1 m hmp).1, Nat.div_eq_of_lt (by omega : m.val + q < k)]
        · have hge : k ≤ m.val + q := by omega
          have hlt2 : m.val + q < 2 * k := by have := m.isLt; omega
          have hdiv1 : (m.val + q) / k = 1 := by
            rw [Nat.div_eq_sub_div hkpos hge, Nat.div_eq_of_lt (by omega)]
          rw [(hstep_eq2 m (by omega)).1, hdiv1]
      rw [ha_eq, hstep_a, hm_val]
      have htel := nat_div_add_mod_div ((pos i).val + t * q) q k hkpos
      rw [show (pos i).val + (t + 1) * q = ((pos i).val + t * q) + q by ring]
      omega
  -- Immediately 1-balanced!
  have hbal : ∀ t < k, ∀ i j, pref a i t ≤ pref a j t + 1 := by
    intro t _ i j
    rw [hpref_formula i t, hpref_formula j t]
    have hlt_add : (pos i).val + t * q < ((pos j).val + t * q) + k := by
      have := (pos i).isLt; omega
    have hdiv : ((pos i).val + t * q) / k ≤ (((pos j).val + t * q) + k) / k :=
      Nat.div_le_div_right hlt_add.le
    rw [Nat.add_div_right _ hkpos] at hdiv
    omega
  exact generalized_balanced_one_denom_dvd hk2 hx_per ha_per ha_pos hprim hstep hbal

/-! ### Section 4: Unconditional `3x + 1` and `3x - 1` flagship theorems -/

/-- Helper: minimal positive period of `rotVal w` for any positive integral cycle word `w`. -/
private lemma exists_min_period_rotVal {w : List ℕ} (hw : w ≠ []) (ha : ∀ a ∈ w, 0 < a)
    (hd : 0 < cycleDenominator w) (hden : (cycleRoot w).den = 1) :
    ∃ p : ℕ, 1 ≤ p ∧
      (∀ i, rotVal w (i + p) = rotVal w i) ∧
      (∀ i, w.getD ((i + p) % w.length) 0 = w.getD (i % w.length) 0) ∧
      (∀ i < p, ∀ j < p, rotVal w i = rotVal w j → i = j) := by
  classical
  have hkpos : 0 < w.length := List.length_pos_iff.mpr hw
  have hex : ∃ p, 0 < p ∧ rotVal w p = rotVal w 0 :=
    ⟨w.length, hkpos, by rw [← rotVal_mod, Nat.mod_self]⟩
  let p := Nat.find hex
  have hp_spec : 0 < p ∧ rotVal w p = rotVal w 0 := Nat.find_spec hex
  have hp_min : ∀ q, 0 < q → q < p → rotVal w q ≠ rotVal w 0 :=
    fun q hq1 hq2 h => Nat.find_min hex hq2 ⟨hq1, h⟩
  have hdet : ∀ i j d, rotVal w i = rotVal w j →
      rotVal w (i + d) = rotVal w (j + d) ∧
      w.getD ((i + d) % w.length) 0 = w.getD ((j + d) % w.length) 0 := by
    intro i j d hij
    have hrot : ∀ r, rotVal w (i + r) = rotVal w (j + r) := by
      intro r
      induction r with
      | zero => simpa using hij
      | succ r ih =>
        have h1 := rotVal_step hw hd hden (i + r)
        have h2 := rotVal_step hw hd hden (j + r)
        rw [ih] at h1
        exact (affine_step_unique (rotVal_not_even ha hd hden _)
          (rotVal_not_even ha hd hden _) h1 h2).2
    refine ⟨hrot d, ?_⟩
    have h1 := rotVal_step hw hd hden (i + d)
    have h2 := rotVal_step hw hd hden (j + d)
    rw [hrot d] at h1
    exact (affine_step_unique (rotVal_not_even ha hd hden _)
      (rotVal_not_even ha hd hden _) h1 h2).1
  refine ⟨p, hp_spec.1, fun i => by simpa [Nat.add_comm] using (hdet p 0 i hp_spec.2).1,
    fun i => by simpa [Nat.add_comm] using (hdet p 0 i hp_spec.2).2, ?_⟩
  intro i hi j hj hij
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hsh := (hdet i j (p - j) hij).1
    rw [show j + (p - j) = p by omega, hp_spec.2] at hsh
    exact hp_min (i + (p - j)) (by omega) (by omega) hsh
  · have hsh := (hdet j i (p - i) hij.symm).1
    rw [show i + (p - i) = p by omega, hp_spec.2] at hsh
    exact hp_min (j + (p - i)) (by omega) (by omega) hsh

/-- Helper: if a positive integral cycle word has period `1`, then `cycleRoot w = 1`. -/
private lemma cycleRoot_eq_one_of_period_one {w : List ℕ} (hw : w ≠ [])
    (hd : 0 < cycleDenominator w) (hden : (cycleRoot w).den = 1)
    (h1 : rotVal w 1 = rotVal w 0) :
    cycleRoot w = 1 := by
  have hst := rotVal_step hw hd hden 0
  rw [h1] at hst
  set a := w.getD (0 % w.length) 0
  set y := rotVal w 0
  have hy : 0 < y := rotVal_pos hd hden 0
  have ha2 : a = 2 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : 2 ^ a ≤ 2 := by
        rcases Nat.eq_zero_or_pos a with ha0 | hpos
        · rw [ha0]; norm_num
        · rw [show a = 1 by omega]; norm_num
      nlinarith
    · have : 8 ≤ 2 ^ a := le_trans (by norm_num : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by norm_num) (by omega))
      nlinarith
  rw [ha2] at hst
  have hy1 : y = 1 := by omega
  have hval : cycleValue w = 1 := by simpa [y, rotVal] using hy1
  rw [cycleRoot_eq_cycleValue hd hden, hval]; norm_num

/-- **Flagship Theorem 3 (100% Unconditional Exclusion of ALL 1-Balanced / Sturmian Cycles):**
With ZERO external hypotheses (no `RhinTwoLogBound`, no Baker, no Barina, no continued fractions,
no primitivity, no `lo` cutoff), EVERY positive integral Collatz cycle word `w` whose cyclic
exponent sequence is 1-balanced (`∀ t i j, pref a i t ≤ pref a j t + 1`) is trivial (`cycleRoot w = 1`). -/
theorem no_nontrivial_cycle_balanced_one
    {w : List ℕ} (hw : w ≠ []) (ha : ∀ a ∈ w, 0 < a)
    (hd : 0 < cycleDenominator w) (hden : (cycleRoot w).den = 1)
    (hbal : ∀ t i j, pref (fun r => w.getD (r % w.length) 0) i t ≤
      pref (fun r => w.getD (r % w.length) 0) j t + 1) :
    cycleRoot w = 1 := by
  have hkpos : 0 < w.length := List.length_pos_iff.mpr hw
  obtain ⟨p, hp1, hx_per, ha_per, hprim⟩ := exists_min_period_rotVal hw ha hd hden
  by_cases hp_eq1 : p = 1
  · subst hp_eq1
    exact cycleRoot_eq_one_of_period_one hw hd hden (by simpa using hx_per 0)
  · have hp2 : 2 ≤ p := by omega
    set a : ℕ → ℕ := fun r => w.getD (r % w.length) 0
    have ha_pos : ∀ i, 1 ≤ a i := fun i => by
      have hm : i % w.length < w.length := Nat.mod_lt i hkpos
      have : a i = w[i % w.length]'hm := by
        simp only [a, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm, Option.getD_some]
      rw [this]
      exact ha _ (List.getElem_mem hm)
    have hstep : ∀ t, (2 : ℤ) ^ (a t) * (rotVal w (t + 1) : ℤ) = 3 * (rotVal w t : ℤ) + 1 :=
      fun t => by exact_mod_cast rotVal_step hw hd hden t
    have hdvd := generalized_balanced_one_denom_dvd hp2 hx_per ha_per ha_pos hprim hstep
      (fun t _ i j => hbal t i j)
    -- `D = 2^P - 3^p > 0` since `D * rotVal w 0 = C > 0`
    have hD_pos : 0 < (2 : ℤ) ^ (pref a 0 p) - (3 : ℤ) ^ p := by
      have heq := generalized_cycle_eq hx_per ha_per hstep 0
      have hx0 : (0 : ℤ) < (rotVal w 0 : ℤ) := by exact_mod_cast rotVal_pos hd hden 0
      have hC_pos : (0 : ℤ) < ∑ t ∈ Finset.range p, (3 : ℤ) ^ (p - 1 - t) * (2 : ℤ) ^ pref a 0 t :=
        Finset.sum_pos (fun t _ => by positivity) ⟨0, Finset.mem_range.mpr (by omega)⟩
      nlinarith
    have hD_eq1 : (2 : ℤ) ^ (pref a 0 p) - (3 : ℤ) ^ p = 1 := by
      have hle : (2 : ℤ) ^ (pref a 0 p) - (3 : ℤ) ^ p ≤ 1 := Int.le_of_dvd (by norm_num) hdvd
      omega
    have hnat : 2 ^ (pref a 0 p) = 3 ^ p + 1 := by
      have : ((2 ^ pref a 0 p : ℕ) : ℤ) = ((3 ^ p + 1 : ℕ) : ℤ) := by push_cast; omega
      exact_mod_cast this
    exact absurd hnat (no_pow_two_sub_pow_three_eq_one hp2)

/-- **Flagship Theorem 4 (100% Unconditional Complete Literal Sub-Dyadic Cycle Exclusion):**
With ZERO external hypotheses (no `RhinTwoLogBound`, no Baker, no Barina, no continued fractions,
no primitivity, no `lo` cutoff, and NO `(2 - 10^(-19), 2)` sliver), EVERY positive integral
Collatz cycle word `w` with **literal `hi < 2 * lo`** is trivial (`cycleRoot w = 1`). -/
theorem no_nontrivial_cycle_subdyadic_strict
    {w : List ℕ} (hw : w ≠ []) (ha : ∀ a ∈ w, 0 < a)
    (hd : 0 < cycleDenominator w) (hden : (cycleRoot w).den = 1)
    {lo hi : ℕ} (hband : ∀ i, lo ≤ rotVal w i ∧ rotVal w i ≤ hi)
    (hsub : hi < 2 * lo) :
    cycleRoot w = 1 := by
  have hkpos : 0 < w.length := List.length_pos_iff.mpr hw
  obtain ⟨p, hp1, hx_per, ha_per, hprim⟩ := exists_min_period_rotVal hw ha hd hden
  by_cases hp_eq1 : p = 1
  · subst hp_eq1
    exact cycleRoot_eq_one_of_period_one hw hd hden (by simpa using hx_per 0)
  · have hp2 : 2 ≤ p := by omega
    have hlo_pos : 1 ≤ lo := by
      have := (hband 0).1; have := (hband 0).2; omega
    set a : ℕ → ℕ := fun r => w.getD (r % w.length) 0
    have ha_pos : ∀ i, 1 ≤ a i := fun i => by
      have hm : i % w.length < w.length := Nat.mod_lt i hkpos
      have : a i = w[i % w.length]'hm := by
        simp only [a, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm, Option.getD_some]
      rw [this]; exact ha _ (List.getElem_mem hm)
    have hstep : ∀ t, (2 : ℤ) ^ (a t) * (rotVal w (t + 1) : ℤ) = 3 * (rotVal w t : ℤ) + 1 :=
      fun t => by exact_mod_cast rotVal_step hw hd hden t
    have hdvd := generalized_subdyadic_denom_dvd (c := 1) hp2 hx_per ha_per ha_pos hprim hstep
      hband hsub (by omega) (by omega)
    have hD_pos : 0 < (2 : ℤ) ^ (pref a 0 p) - (3 : ℤ) ^ p := by
      have heq := generalized_cycle_eq hx_per ha_per hstep 0
      have hx0 : (0 : ℤ) < (rotVal w 0 : ℤ) := by exact_mod_cast rotVal_pos hd hden 0
      have hC_pos : (0 : ℤ) < ∑ t ∈ Finset.range p, (3 : ℤ) ^ (p - 1 - t) * (2 : ℤ) ^ pref a 0 t :=
        Finset.sum_pos (fun t _ => by positivity) ⟨0, Finset.mem_range.mpr (by omega)⟩
      nlinarith
    have hD_eq1 : (2 : ℤ) ^ (pref a 0 p) - (3 : ℤ) ^ p = 1 := by
      have hle : (2 : ℤ) ^ (pref a 0 p) - (3 : ℤ) ^ p ≤ 1 := Int.le_of_dvd (by norm_num) hdvd
      omega
    have hnat : 2 ^ (pref a 0 p) = 3 ^ p + 1 := by
      have : ((2 ^ pref a 0 p : ℕ) : ℤ) = ((3 ^ p + 1 : ℕ) : ℤ) := by push_cast; omega
      exact_mod_cast this
    exact absurd hnat (no_pow_two_sub_pow_three_eq_one hp2)

/-- **Exact `3x - 1` Control Classification (`5 ↔ 7` Uniqueness):**
In the `3x - 1` world, ANY primitive positive sub-dyadic cycle of length `k ≥ 2` with
`xMax < 2 * xMin` and `1 ≤ xMin` MUST have `k = 2` and total exponent sum `P = 3`
(the unique `5 ↔ 7` cycle). -/
theorem three_x_minus_one_subdyadic_unique {k : ℕ} {x a : ℕ → ℕ}
    (hk2 : 2 ≤ k) (hx_per : ∀ i, x (i + k) = x i) (ha_per : ∀ i, a (i + k) = a i)
    (ha_pos : ∀ i, 1 ≤ a i)
    (hprim : ∀ i < k, ∀ j < k, x i = x j → i = j)
    (hstep : ∀ t, (2 : ℤ) ^ (a t) * (x (t + 1) : ℤ) = 3 * (x t : ℤ) - 1)
    {xMin xMax : ℕ} (hband : ∀ i, xMin ≤ x i ∧ x i ≤ xMax)
    (hxMin_pos : 1 ≤ xMin) (hsub : xMax < 2 * xMin) :
    k = 2 ∧ pref a 0 k = 3 := by
  have hstep' : ∀ t, (2 : ℤ) ^ (a t) * (x (t + 1) : ℤ) = 3 * (x t : ℤ) + (-1) :=
    fun t => by linarith [hstep t]
  have hdvd := generalized_subdyadic_denom_dvd (c := -1) hk2 hx_per ha_per ha_pos hprim hstep'
    hband hsub (by omega) (by omega)
  have hD_neg : (2 : ℤ) ^ (pref a 0 k) - (3 : ℤ) ^ k < 0 := by
    have heq := generalized_cycle_eq hx_per ha_per hstep' 0
    have hx0 : (0 : ℤ) < (x 0 : ℤ) := by
      have := (hband 0).1; exact_mod_cast (show 0 < x 0 by omega)
    have hC_pos : (0 : ℤ) < ∑ t ∈ Finset.range k, (3 : ℤ) ^ (k - 1 - t) * (2 : ℤ) ^ pref a 0 t :=
      Finset.sum_pos (fun t _ => by positivity) ⟨0, Finset.mem_range.mpr (by omega)⟩
    nlinarith
  have hdvd1 : ((3 : ℤ) ^ k - (2 : ℤ) ^ (pref a 0 k)) ∣ 1 := by
    obtain ⟨q, hq⟩ := hdvd
    exact ⟨q, by linarith⟩
  have hD_eq : (3 : ℤ) ^ k - (2 : ℤ) ^ (pref a 0 k) = 1 := by
    have hle : (3 : ℤ) ^ k - (2 : ℤ) ^ (pref a 0 k) ≤ 1 := Int.le_of_dvd (by norm_num) hdvd1
    omega
  have hnat : 3 ^ k = 2 ^ (pref a 0 k) + 1 := by
    have : ((3 ^ k : ℕ) : ℤ) = ((2 ^ pref a 0 k + 1 : ℕ) : ℤ) := by push_cast; omega
    exact_mod_cast this
  rcases pow_three_sub_pow_two_eq_one_iff (by omega) hnat with ⟨hk1, _⟩ | ⟨hk2', hP3⟩
  · omega
  · exact ⟨hk2', hP3⟩

/-- **Unconditional Exclusion of Single-Site Prefix-Difference Gaps `Δ ∈ {1, 2, 3}` (Arbitrary Span):**
On ANY nontrivial positive integral Collatz cycle word `w` (NO height ratio bound, NO balancedness),
if two rotations `i, j` agree on all prefix sums `t < w.length` except a single site `t*`
with gap `1 ≤ Δ ≤ 3`, then `cycleRoot w = 1`. -/
theorem no_nontrivial_cycle_single_site_diff_le_three
    {w : List ℕ} (hw : w ≠ []) (ha : ∀ a ∈ w, 0 < a)
    (hd : 0 < cycleDenominator w) (hden : (cycleRoot w).den = 1)
    {i j tStar Δ : ℕ} (htStar : tStar < w.length) (hΔ1 : 1 ≤ Δ) (hΔ3 : Δ ≤ 3)
    (heq_other : ∀ t < w.length, t ≠ tStar →
      pref (fun r => w.getD (r % w.length) 0) j t =
      pref (fun r => w.getD (r % w.length) 0) i t)
    (hdiff : pref (fun r => w.getD (r % w.length) 0) j tStar =
      pref (fun r => w.getD (r % w.length) 0) i tStar + Δ) :
    cycleRoot w = 1 := by
  have hkpos : 0 < w.length := List.length_pos_iff.mpr hw
  by_cases hk1 : w.length = 1
  · exact cycleRoot_eq_one_of_length_one hk1 hd hden
  · have hk2 : 2 ≤ w.length := by omega
    set k := w.length
    set a : ℕ → ℕ := fun r => w.getD (r % k) 0
    have hx_per : ∀ r, rotVal w (r + k) = rotVal w r := fun r => by
      rw [← rotVal_mod w (r + k), Nat.add_mod_right, rotVal_mod]
    have ha_per : ∀ r, a (r + k) = a r := fun r => by
      simp only [a, Nat.add_mod_right]
    have ha_pos : ∀ r, 1 ≤ a r := fun r => by
      have hm : r % k < k := Nat.mod_lt r hkpos
      have : a r = w[r % k]'hm := by
        simp only [a, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm, Option.getD_some]
      rw [this]; exact ha _ (List.getElem_mem hm)
    have hstep : ∀ t, (2 : ℤ) ^ (a t) * (rotVal w (t + 1) : ℤ) = 3 * (rotVal w t : ℤ) + 1 :=
      fun t => by exact_mod_cast rotVal_step hw hd hden t
    have hP_eq : pref a 0 k = w.sum := by
      have htake : ∀ n ≤ k, pref a 0 n = (w.take n).sum := by
        intro n hn
        induction n with
        | zero => simp [pref]
        | succ n ih =>
          have hn_lt : n < w.length := by omega
          rw [pref_succ, ih (by omega), zero_add, List.take_succ_eq_append_getElem hn_lt,
            List.sum_append, List.sum_singleton]
          simp only [a, Nat.mod_eq_of_lt (by omega : n < k), List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem hn_lt, Option.getD_some]
      simpa [k] using htake k le_rfl
    have hdvd := generalized_single_site_diff_dvd (by omega : 1 ≤ k) hx_per ha_per ha_pos hstep
      htStar heq_other hdiff
    rw [hP_eq, one_mul] at hdvd
    have hD_pos : 0 < (2 : ℤ) ^ w.sum - (3 : ℤ) ^ k := hd
    have hcop3 := (denom_isCoprime_two_three (P := w.sum) (k := k)
      (by rw [← hP_eq]; exact pref_pos_of_pos (by omega) ha_pos) (by omega)).2
    have hD_cases : (2 : ℤ) ^ w.sum - (3 : ℤ) ^ k = 1 ∨ (2 : ℤ) ^ w.sum - (3 : ℤ) ^ k = 7 := by
      have hΔ_cases : Δ = 1 ∨ Δ = 2 ∨ Δ = 3 := by omega
      rcases hΔ_cases with rfl | rfl | rfl
      · left
        have hle : (2 : ℤ) ^ w.sum - (3 : ℤ) ^ k ≤ 1 := Int.le_of_dvd (by norm_num) (by norm_num at hdvd; exact hdvd)
        omega
      · exfalso
        norm_num at hdvd
        have h1 : ((2 : ℤ) ^ w.sum - (3 : ℤ) ^ k) ∣ 1 := by
          have := hcop3.dvd_of_dvd_mul_right (by simpa using hdvd : ((2 : ℤ) ^ w.sum - (3 : ℤ) ^ k) ∣ 1 * 3)
          exact this
        have hle : (2 : ℤ) ^ w.sum - (3 : ℤ) ^ k ≤ 1 := Int.le_of_dvd (by norm_num) h1
        have hnat : 2 ^ w.sum = 3 ^ k + 1 := by
          have : ((2 ^ w.sum : ℕ) : ℤ) = ((3 ^ k + 1 : ℕ) : ℤ) := by push_cast; omega
          exact_mod_cast this
        exact no_pow_two_sub_pow_three_eq_one hk2 hnat
      · norm_num at hdvd
        have hle : (2 : ℤ) ^ w.sum - (3 : ℤ) ^ k ≤ 7 := Int.le_of_dvd (by norm_num) hdvd
        have hnat_dvd : ((2 ^ w.sum - 3 ^ k : ℕ) : ℤ) ∣ 7 := by
          have h3lt : 3 ^ k < 2 ^ w.sum := by
            have : ((3 ^ k : ℕ) : ℤ) < ((2 ^ w.sum : ℕ) : ℤ) := by push_cast; omega
            exact_mod_cast this
          rwa [Nat.cast_sub h3lt.le, Nat.cast_pow, Nat.cast_pow]
        have hnat_dvd' : (2 ^ w.sum - 3 ^ k) ∣ 7 := Int.ofNat_dvd.mp hnat_dvd
        rcases (Nat.dvd_prime (by norm_num : Nat.Prime 7)).mp hnat_dvd' with h1 | h7
        · left
          have h3lt : 3 ^ k < 2 ^ w.sum := by
            have : ((3 ^ k : ℕ) : ℤ) < ((2 ^ w.sum : ℕ) : ℤ) := by push_cast; omega
            exact_mod_cast this
          have : ((2 ^ w.sum - 3 ^ k : ℕ) : ℤ) = 1 := by exact_mod_cast h1
          rw [Nat.cast_sub h3lt.le, Nat.cast_pow, Nat.cast_pow] at this
          norm_num at this; exact this
        · right
          have h3lt : 3 ^ k < 2 ^ w.sum := by
            have : ((3 ^ k : ℕ) : ℤ) < ((2 ^ w.sum : ℕ) : ℤ) := by push_cast; omega
            exact_mod_cast this
          have : ((2 ^ w.sum - 3 ^ k : ℕ) : ℤ) = 7 := by exact_mod_cast h7
          rw [Nat.cast_sub h3lt.le, Nat.cast_pow, Nat.cast_pow] at this
          norm_num at this; exact this
    rcases hD_cases with hD1 | hD7
    · exfalso
      have hnat : 2 ^ w.sum = 3 ^ k + 1 := by
        have : ((2 ^ w.sum : ℕ) : ℤ) = ((3 ^ k + 1 : ℕ) : ℤ) := by push_cast; omega
        exact_mod_cast this
      exact no_pow_two_sub_pow_three_eq_one hk2 hnat
    · -- `2^P - 3^k = 7` forces `k = 2, P = 4` (by mod 8 and mod 3 + factoring `(2^r - 3^m)(2^r + 3^m) = 7`)
      have hnat : 2 ^ w.sum = 3 ^ k + 7 := by
        have : ((2 ^ w.sum : ℕ) : ℤ) = ((3 ^ k + 7 : ℕ) : ℤ) := by push_cast; omega
        exact_mod_cast this
      have h2P_ge : 16 ≤ 2 ^ w.sum := by
        have : 9 ≤ 3 ^ k := le_trans (by norm_num : 9 ≤ 3 ^ 2) (Nat.pow_le_pow_right (by norm_num) hk2)
        omega
      have hP_ge4 : 4 ≤ w.sum := by
        by_contra hlt
        have : 2 ^ w.sum ≤ 8 := (Nat.pow_le_pow_right (by norm_num) (by omega : w.sum ≤ 3)).trans (by norm_num)
        omega
      have h2_mod8 : 2 ^ w.sum % 8 = 0 := by
        have : 2 ^ w.sum = 8 * 2 ^ (w.sum - 3) := by
          rw [show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_add, Nat.add_sub_of_le (by omega)]
        rw [this]; omega
      have hk_even : Even k := by
        by_contra hodd
        rw [Nat.not_even_iff_odd] at hodd
        obtain ⟨m, hm⟩ := hodd
        have h3_odd_mod8 : ∀ r : ℕ, 3 ^ (2 * r + 1) % 8 = 3 := by
          intro r; induction r with
          | zero => norm_num
          | succ r ih => rw [show 2 * (r + 1) + 1 = (2 * r + 1) + 2 by omega, pow_add]; omega
        have := h3_odd_mod8 m; rw [← hm] at this; omega
      have hP_even : Even w.sum := by
        by_contra hodd
        rw [Nat.not_even_iff_odd] at hodd
        obtain ⟨r, hr⟩ := hodd
        have h2_odd_mod3 : ∀ s : ℕ, 2 ^ (2 * s + 1) % 3 = 2 := by
          intro s; induction s with
          | zero => norm_num
          | succ s ih => rw [show 2 * (s + 1) + 1 = (2 * s + 1) + 2 by omega, pow_add]; omega
        have h3_mod3 : 3 ^ k % 3 = 0 := by
          rw [show k = (k - 1) + 1 by omega, pow_succ]; omega
        have := h2_odd_mod3 r; rw [← hr] at this; omega
      obtain ⟨m, hm⟩ := hk_even
      obtain ⟨r, hr⟩ := hP_even
      have hfac : (2 ^ r - 3 ^ m) * (2 ^ r + 3 ^ m) = 7 := by
        have h2sq : 2 ^ w.sum = 2 ^ r * 2 ^ r := by rw [hr, pow_add]
        have h3sq : 3 ^ k = 3 ^ m * 3 ^ m := by rw [hm, pow_add]
        have h3lt2 : 3 ^ m < 2 ^ r := by
          by_contra hge
          push Not at hge
          have := Nat.mul_le_mul hge hge
          omega
        zify [h3lt2.le]
        have h2sqZ : (2 : ℤ) ^ w.sum = (2 : ℤ) ^ r * (2 : ℤ) ^ r := by exact_mod_cast h2sq
        have h3sqZ : (3 : ℤ) ^ k = (3 : ℤ) ^ m * (3 : ℤ) ^ m := by exact_mod_cast h3sq
        have hnatZ : (2 : ℤ) ^ w.sum = (3 : ℤ) ^ k + 7 := by exact_mod_cast hnat
        nlinarith
      have hd1 : (2 ^ r - 3 ^ m) ∣ 7 := ⟨2 ^ r + 3 ^ m, hfac.symm⟩
      rcases (Nat.dvd_prime (by norm_num : Nat.Prime 7)).mp hd1 with h1 | h7
      · have hsum7 : 2 ^ r + 3 ^ m = 7 := by rw [h1, one_mul] at hfac; exact hfac
        have h3m_eq : 3 ^ m = 3 := by omega
        have hm1 : m = 1 := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hm0 : m = 0 := by omega
            rw [hm0] at h3m_eq
            norm_num at h3m_eq
          · have : 9 ≤ 3 ^ m := le_trans (by norm_num : 9 ≤ 3 ^ 2) (Nat.pow_le_pow_right (by norm_num) (by omega))
            omega
        have hk2' : k = 2 := by omega
        have hP4 : w.sum = 4 := by
          have : 2 ^ r = 4 := by omega
          have hr2 : r = 2 := by
            by_contra hne
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · have : 2 ^ r ≤ 2 := (Nat.pow_le_pow_right (by norm_num) (by omega : r ≤ 1)).trans (by norm_num)
              omega
            · have : 8 ≤ 2 ^ r := le_trans (by norm_num : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by norm_num) (by omega))
              omega
          omega
        -- Only positive length-2 words summing to 4 are `[2, 2]`, `[1, 3]`, `[3, 1]`
        cases hw_eq : w with
        | nil => exact absurd hw_eq hw
        | cons x₀ t₀ =>
          cases ht0 : t₀ with
          | nil => simp [k, hw_eq, ht0] at hk2'
          | cons x₁ t₁ =>
            cases ht1 : t₁ with
            | cons x₂ t₂ => simp [k, hw_eq, ht0, ht1] at hk2'
            | nil =>
              have hx0_pos : 0 < x₀ := ha x₀ (by simp [hw_eq])
              have hx1_pos : 0 < x₁ := ha x₁ (by simp [hw_eq, ht0])
              have hsum4 : x₀ + x₁ = 4 := by simpa [hw_eq, ht0, ht1] using hP4
              have hst0 := rotVal_step hw hd hden 0
              have hst1 := rotVal_step hw hd hden 1
              have hper2 : rotVal w 2 = rotVal w 0 := by
                have := hx_per 0; simpa [k, hw_eq, ht0, ht1] using this
              rw [hper2] at hst1
              have ha0 : w.getD (0 % w.length) 0 = x₀ := by simp [hw_eq, ht0, ht1]
              have ha1 : w.getD (1 % w.length) 0 = x₁ := by simp [hw_eq, ht0, ht1]
              rw [ha0] at hst0
              rw [ha1] at hst1
              have hcases : (x₀ = 2 ∧ x₁ = 2) ∨ (x₀ = 1 ∧ x₁ = 3) ∨ (x₀ = 3 ∧ x₁ = 1) := by omega
              rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · norm_num at hst0 hst1
                have hy0 : rotVal w 0 = 1 := by omega
                have hval : cycleValue w = 1 := by simpa [rotVal] using hy0
                rw [← ht1, ← ht0, ← hw_eq, cycleRoot_eq_cycleValue hd hden, hval]; norm_num
              · norm_num at hst0 hst1; omega
              · norm_num at hst0 hst1; omega
      · have hsum1 : 2 ^ r + 3 ^ m = 1 := by
          rw [h7] at hfac
          omega
        have : 1 ≤ 3 ^ m := Nat.one_le_pow _ _ (by norm_num)
        have : 1 ≤ 2 ^ r := Nat.one_le_pow _ _ (by norm_num)
        omega

/-! ### Section 5: Exact two-block `(1^a, 2^b)` divisibility and exclusion (unbounded height ratio) -/

/-- Exact closed-form algebraic identities for any two-block word `1^a 2^b` (`a ≥ 1, b ≥ 1`):
1. `wordNumerator (1^a ++ 2^b) = 3^(a+b) + 2^a * 4^b - 2^(a+1) * 3^b`,
2. `cycleDenominator (1^a ++ 2^b) ∣ (3^a - 2^a)` and `cycleDenominator (1^a ++ 2^b) ∣ (4^b - 3^b)`
   whenever `(cycleRoot (1^a ++ 2^b)).den = 1`. -/
theorem two_block_one_two_denom_dvd {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hd : 0 < cycleDenominator (List.replicate a 1 ++ List.replicate b 2))
    (hden : (cycleRoot (List.replicate a 1 ++ List.replicate b 2)).den = 1) :
    (cycleDenominator (List.replicate a 1 ++ List.replicate b 2)) ∣ ((3 : ℤ) ^ a - (2 : ℤ) ^ a) ∧
      (cycleDenominator (List.replicate a 1 ++ List.replicate b 2)) ∣ ((4 : ℤ) ^ b - (3 : ℤ) ^ b) := by
  set w := List.replicate a 1 ++ List.replicate b 2 with hw_def
  have hw : w ≠ [] := by
    intro h; have := congrArg List.length h; simp [hw_def] at this; omega
  have hlen : w.length = a + b := by simp [hw_def]
  have hsum : w.sum = a + 2 * b := by simp [hw_def]; ring
  set k := a + b
  set expSeq : ℕ → ℕ := fun r => w.getD (r % k) 0
  have hx_per : ∀ i, rotVal w (i + k) = rotVal w i := fun i => by
    rw [← rotVal_mod w (i + k), hlen, Nat.add_mod_right, ← hlen, rotVal_mod]
  have ha_per : ∀ i, expSeq (i + k) = expSeq i := fun i => by simp only [expSeq, Nat.add_mod_right]
  have hstep : ∀ t, (2 : ℤ) ^ (expSeq t) * (rotVal w (t + 1) : ℤ) = 3 * (rotVal w t : ℤ) + 1 :=
    fun t => by
      have h := rotVal_step hw hd hden t
      rw [hlen] at h
      exact_mod_cast h
  have hexp_lt_a : ∀ t < a, expSeq t = 1 := fun t ht => by
    have htk : t < k := by omega
    have htw : t < w.length := by rw [hlen]; exact htk
    simp only [expSeq, Nat.mod_eq_of_lt htk, List.getD_eq_getElem?_getD]
    rw [List.getElem?_eq_getElem htw, Option.getD_some]
    change (List.replicate a 1 ++ List.replicate b 2)[t]'(by simp; omega) = 1
    rw [List.getElem_append_left (by simp; omega)]
    simp
  have hexp_ge_a : ∀ t, a ≤ t → t < k → expSeq t = 2 := fun t ht1 ht2 => by
    have htw : t < w.length := by rw [hlen]; exact ht2
    simp only [expSeq, Nat.mod_eq_of_lt ht2, List.getD_eq_getElem?_getD]
    rw [List.getElem?_eq_getElem htw, Option.getD_some]
    change (List.replicate a 1 ++ List.replicate b 2)[t]'(by simp; omega) = 2
    rw [List.getElem_append_right (by simp; omega)]
    simp
  have hpref_lt_a : ∀ t ≤ a, pref expSeq 0 t = t := by
    intro t ht
    induction t with
    | zero => simp [pref]
    | succ t ih => rw [pref_succ, zero_add, hexp_lt_a t (by omega), ih (by omega)]
  have hpref_ge_a : ∀ r ≤ b, pref expSeq 0 (a + r) = a + 2 * r := by
    intro r hr
    induction r with
    | zero => simpa using hpref_lt_a a le_rfl
    | succ r ih =>
      rw [show a + (r + 1) = (a + r) + 1 by omega, pref_succ, zero_add,
        hexp_ge_a (a + r) (by omega) (by omega), ih (by omega)]
      ring
  have hP_eq : pref expSeq 0 k = a + 2 * b := hpref_ge_a b le_rfl
  have hcyc := generalized_cycle_eq hx_per ha_per hstep 0
  rw [hP_eq] at hcyc
  -- Evaluate the exact geometric sum `∑_{t < a + b} 3^(a + b - 1 - t) * 2^(pref expSeq 0 t)`
  have hgeom1 : ∀ n : ℕ, ∑ t ∈ Finset.range n, (3 : ℤ) ^ (n - 1 - t) * (2 : ℤ) ^ t = (3 : ℤ) ^ n - (2 : ℤ) ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      simp only [Nat.add_sub_cancel]
      rw [Nat.sub_self, pow_zero, one_mul]
      have hrew : ∑ t ∈ Finset.range n, (3 : ℤ) ^ (n - t) * (2 : ℤ) ^ t =
          3 * ∑ t ∈ Finset.range n, (3 : ℤ) ^ (n - 1 - t) * (2 : ℤ) ^ t := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro t ht
        have htn : t < n := Finset.mem_range.mp ht
        rw [show n - t = (n - 1 - t) + 1 by omega, pow_succ']; ring
      rw [hrew, ih, pow_succ', pow_succ']; ring
  have hgeom2 : ∀ n : ℕ, ∑ r ∈ Finset.range n, (3 : ℤ) ^ (n - 1 - r) * (4 : ℤ) ^ r = (4 : ℤ) ^ n - (3 : ℤ) ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      simp only [Nat.add_sub_cancel]
      rw [Nat.sub_self, pow_zero, one_mul]
      have hrew : ∑ r ∈ Finset.range n, (3 : ℤ) ^ (n - r) * (4 : ℤ) ^ r =
          3 * ∑ r ∈ Finset.range n, (3 : ℤ) ^ (n - 1 - r) * (4 : ℤ) ^ r := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro r hr
        have hrn : r < n := Finset.mem_range.mp hr
        rw [show n - r = (n - 1 - r) + 1 by omega, pow_succ']; ring
      rw [hrew, ih, pow_succ', pow_succ']; ring
  have hsum_exact :
      ∑ t ∈ Finset.range k, (3 : ℤ) ^ (k - 1 - t) * (2 : ℤ) ^ (pref expSeq 0 t) =
        (3 : ℤ) ^ b * ((3 : ℤ) ^ a - (2 : ℤ) ^ a) + (2 : ℤ) ^ a * ((4 : ℤ) ^ b - (3 : ℤ) ^ b) := by
    rw [show k = a + b by rfl, Finset.sum_range_add]
    congr 1
    · rw [← hgeom1 a, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t ht
      have hta : t < a := Finset.mem_range.mp ht
      rw [hpref_lt_a t hta.le, show a + b - 1 - t = b + (a - 1 - t) by omega, pow_add]; ring
    · rw [← hgeom2 b, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r hr
      have hrb : r < b := Finset.mem_range.mp hr
      rw [hpref_ge_a r hrb.le, show a + b - 1 - (a + r) = b - 1 - r by omega,
        pow_add, pow_mul, show ((2 : ℤ) ^ 2) = 4 by norm_num]; ring
  set D : ℤ := cycleDenominator w
  have hD_eq : D = (2 : ℤ) ^ (a + 2 * b) - (3 : ℤ) ^ (a + b) := by
    simp only [D, cycleDenominator, hlen, hsum, k]
  rw [← hD_eq, hsum_exact, one_mul] at hcyc
  have h2pow : (2 : ℤ) ^ (a + 2 * b) = (2 : ℤ) ^ a * (4 : ℤ) ^ b := by
    rw [pow_add, pow_mul, show ((2 : ℤ) ^ 2) = 4 by norm_num]
  have h3pow : (3 : ℤ) ^ (a + b) = (3 : ℤ) ^ a * (3 : ℤ) ^ b := by rw [pow_add]
  have hid1 : D * ((rotVal w 0 : ℤ) - 1) = 2 * (3 : ℤ) ^ b * ((3 : ℤ) ^ a - (2 : ℤ) ^ a) := by
    linear_combination hcyc - hD_eq - h2pow + h3pow
  have hid2 : D * ((rotVal w 0 : ℤ) + 1) = (2 : ℤ) ^ (a + 1) * ((4 : ℤ) ^ b - (3 : ℤ) ^ b) := by
    rw [pow_succ']
    linear_combination hcyc + hD_eq + h2pow - h3pow
  have hcop2 := (denom_isCoprime_two_three (P := a + 2 * b) (k := a + b) (by omega) (by omega)).1
  have hcop3 := (denom_isCoprime_two_three (P := a + 2 * b) (k := a + b) (by omega) (by omega)).2
  rw [← hD_eq] at hcop2 hcop3
  constructor
  · have hcop : IsCoprime D (2 * (3 : ℤ) ^ b) := hcop2.mul_right hcop3.pow_right
    exact hcop.dvd_of_dvd_mul_left ⟨(rotVal w 0 : ℤ) - 1, by linear_combination -hid1⟩
  · have hcop : IsCoprime D ((2 : ℤ) ^ (a + 1)) := hcop2.pow_right
    exact hcop.dvd_of_dvd_mul_left ⟨(rotVal w 0 : ℤ) + 1, by linear_combination -hid2⟩

private lemma two_block_small_check {a b : ℕ} (ha : 1 ≤ a) (hab : a < b) (hb : b ≤ 6)
    (h3 : 3 ^ (a + b) < 2 ^ (a + 2 * b)) :
    ¬(2 ^ (a + 2 * b) - 3 ^ (a + b) ≤ 3 ^ a - 2 ^ a) := by
  have ha5 : a ≤ 5 := by omega
  interval_cases a <;> interval_cases b <;> omega

private lemma exp3_beats_171 : ∀ b : ℕ, 7 ≤ b → 171 * (2 * b) < 2 * 3 ^ b
  | 0, h => by omega
  | 1, h => by omega
  | 2, h => by omega
  | 3, h => by omega
  | 4, h => by omega
  | 5, h => by omega
  | 6, h => by omega
  | 7, _ => by norm_num
  | b + 8, _ => by
    have ih := exp3_beats_171 (b + 7) (by omega)
    rw [pow_succ']
    omega

private lemma exp3_beats_rhin_two_block : ∀ b : ℕ, 70 ≤ b → 484 * (2 * b) ^ 14 < 3 ^ b := by
  have hbase : 484 * (2 * 70) ^ 14 < 3 ^ 70 := by norm_num
  intro b hb
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hb
  induction d with
  | zero => exact hbase
  | succ d ih =>
    have hstep : 484 * (2 * (70 + (d + 1))) ^ 14 ≤ 3 * (484 * (2 * (70 + d)) ^ 14) := by
      have hrat : (2 * (70 + (d + 1))) ^ 14 ≤ 3 * (2 * (70 + d)) ^ 14 := by
        have h1 : (70 + (d + 1)) ^ 14 * 70 ^ 14 ≤ 3 * (70 + d) ^ 14 * 70 ^ 14 := by
          have h71 : (71 : ℕ) ^ 14 ≤ 3 * 70 ^ 14 := by norm_num
          have hlin : (70 + (d + 1)) * 70 ≤ 71 * (70 + d) := by omega
          have hpow := Nat.pow_le_pow_left hlin 14
          rw [mul_pow, mul_pow] at hpow
          calc (70 + (d + 1)) ^ 14 * 70 ^ 14 ≤ 71 ^ 14 * (70 + d) ^ 14 := hpow
            _ ≤ (3 * 70 ^ 14) * (70 + d) ^ 14 := Nat.mul_le_mul_right _ h71
            _ = 3 * (70 + d) ^ 14 * 70 ^ 14 := by ring
        have h2 : (70 + (d + 1)) ^ 14 ≤ 3 * (70 + d) ^ 14 :=
          Nat.le_of_mul_le_mul_right h1 (by positivity)
        have h3 : (2 * (70 + (d + 1))) ^ 14 = 2 ^ 14 * (70 + (d + 1)) ^ 14 := mul_pow _ _ _
        have h4 : (2 * (70 + d)) ^ 14 = 2 ^ 14 * (70 + d) ^ 14 := mul_pow _ _ _
        rw [h3, h4]; nlinarith
      nlinarith
    have hpow3 : 3 ^ (70 + (d + 1)) = 3 * 3 ^ (70 + d) := by
      rw [show 70 + (d + 1) = (70 + d) + 1 by omega, pow_succ']
    omega

/-- **Flagship Theorem 5 (Complete Two-Block `(1^a, 2^b)` Cycle Exclusion — Unbounded Span):**
Under `PeriodicRank.RhinTwoLogBound`, NO positive integral Collatz cycle word has the two-block
form `1^a 2^b` (`a ≥ 1, b ≥ 1`, arbitrary unbounded height ratio `(3/2)^a → ∞`, no Barina, no `lo`
cutoff). -/
theorem no_nontrivial_cycle_two_block_one_two_of_rhin (hrhin : PeriodicRank.RhinTwoLogBound)
    {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hd : 0 < cycleDenominator (List.replicate a 1 ++ List.replicate b 2))
    (hden : (cycleRoot (List.replicate a 1 ++ List.replicate b 2)).den = 1) :
    False := by
  set w := List.replicate a 1 ++ List.replicate b 2
  have hlen : w.length = a + b := by simp [w]
  have hsum : w.sum = a + 2 * b := by simp [w]; ring
  have hD_eq : cycleDenominator w = (2 : ℤ) ^ (a + 2 * b) - (3 : ℤ) ^ (a + b) := by
    simp only [cycleDenominator, hlen, hsum]
  have h3lt2 : 3 ^ (a + b) < 2 ^ (a + 2 * b) := by
    have : ((3 ^ (a + b) : ℕ) : ℤ) < ((2 ^ (a + 2 * b) : ℕ) : ℤ) := by push_cast; linarith
    exact_mod_cast this
  -- `a < b` automatically from `3^(a+b) < 2^(a+2*b)`
  have ha_lt_b : a < b := by
    by_contra hge
    have hpow : (2 ^ (a + 2 * b)) ^ 2 ≤ (3 ^ (a + b)) ^ 2 := by
      calc (2 ^ (a + 2 * b)) ^ 2 = 2 ^ (2 * (a + 2 * b)) := by rw [← pow_mul, mul_comm]
        _ ≤ 2 ^ (3 * (a + b)) := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ = (2 ^ 3) ^ (a + b) := by rw [← pow_mul]
        _ ≤ (3 ^ 2) ^ (a + b) := Nat.pow_le_pow_left (by norm_num) _
        _ = (3 ^ (a + b)) ^ 2 := by rw [← pow_mul, ← pow_mul]; ring_nf
    have hlt_sq : 3 ^ (a + b) * 3 ^ (a + b) < 2 ^ (a + 2 * b) * 2 ^ (a + 2 * b) :=
      Nat.mul_lt_mul'' h3lt2 h3lt2
    rw [sq, sq] at hpow
    omega
  have hdvd := (two_block_one_two_denom_dvd ha hb hd hden).1
  rw [hD_eq] at hdvd
  have h2a_lt : 2 ^ a < 3 ^ a := Nat.pow_lt_pow_left (by norm_num) (by omega)
  have hD_le_num : 2 ^ (a + 2 * b) - 3 ^ (a + b) ≤ 3 ^ a - 2 ^ a := by
    have h2a_pos : (0 : ℤ) < (3 : ℤ) ^ a - (2 : ℤ) ^ a := by
      have hZ : ((2 ^ a : ℕ) : ℤ) < ((3 ^ a : ℕ) : ℤ) := by exact_mod_cast h2a_lt
      push_cast at hZ
      linarith
    have h1 : (2 : ℤ) ^ (a + 2 * b) - (3 : ℤ) ^ (a + b) ≤ (3 : ℤ) ^ a - (2 : ℤ) ^ a :=
      Int.le_of_dvd h2a_pos hdvd
    have h2 : (((2 ^ (a + 2 * b) - 3 ^ (a + b) : ℕ) : ℤ)) ≤ (((3 ^ a - 2 ^ a : ℕ) : ℤ)) := by
      rw [Nat.cast_sub h3lt2.le, Nat.cast_sub h2a_lt.le]; push_cast; linarith
    exact_mod_cast h2
  by_cases hb7 : 7 ≤ b
  · -- For `b ≥ 7`, `S log 2 - k log 3 < 3^(-b)` contradicts CF (`k < 10^20`) or Rhin (`k ≥ 10^20`)
    have hΛ_pos : 0 < ((a + 2 * b : ℕ) : ℝ) * Real.log 2 - ((a + b : ℕ) : ℝ) * Real.log 3 := by
      have hR : (3 : ℝ) ^ (a + b) < (2 : ℝ) ^ (a + 2 * b) := by exact_mod_cast h3lt2
      have := Real.log_lt_log (by positivity) hR
      rw [Real.log_pow, Real.log_pow] at this; linarith
    have hΛ_lt : ((a + 2 * b : ℕ) : ℝ) * Real.log 2 - ((a + b : ℕ) : ℝ) * Real.log 3 <
        1 / (3 : ℝ) ^ b := by
      have hD_lt : (2 : ℝ) ^ (a + 2 * b) - (3 : ℝ) ^ (a + b) < (3 : ℝ) ^ a := by
        have hnat_lt : 2 ^ (a + 2 * b) - 3 ^ (a + b) < 3 ^ a := by
          have : 1 ≤ 2 ^ a := Nat.one_le_pow _ _ (by norm_num)
          omega
        have hR : ((2 ^ (a + 2 * b) - 3 ^ (a + b) : ℕ) : ℝ) < ((3 ^ a : ℕ) : ℝ) := by exact_mod_cast hnat_lt
        rw [Nat.cast_sub h3lt2.le] at hR; push_cast at hR; exact hR
      have hdiv : ((2 : ℝ) ^ (a + 2 * b)) / ((3 : ℝ) ^ (a + b)) < 1 + 1 / (3 : ℝ) ^ b := by
        have h3pos : (0 : ℝ) < (3 : ℝ) ^ (a + b) := by positivity
        rw [div_lt_iff₀ h3pos, add_mul, one_mul]
        have hcancel : 1 / (3 : ℝ) ^ b * (3 : ℝ) ^ (a + b) = (3 : ℝ) ^ a := by
          rw [pow_add]; field_simp
        rw [hcancel]; linarith
      have hlog_eq : ((a + 2 * b : ℕ) : ℝ) * Real.log 2 - ((a + b : ℕ) : ℝ) * Real.log 3 =
          Real.log (((2 : ℝ) ^ (a + 2 * b)) / ((3 : ℝ) ^ (a + b))) := by
        rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]
      rw [hlog_eq]
      calc Real.log (((2 : ℝ) ^ (a + 2 * b)) / ((3 : ℝ) ^ (a + b)))
          < Real.log (1 + 1 / (3 : ℝ) ^ b) := Real.log_lt_log (by positivity) hdiv
        _ ≤ 1 / (3 : ℝ) ^ b := by
            have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + 1 / (3 : ℝ) ^ b)
            linarith
    by_cases hk_cf : a + b < 10 ^ 20
    · have hcf := StripPackingGapFree.log_form_cf_lower (k := a + b) (by omega) hk_cf ((a + 2 * b : ℕ) : ℤ)
      simp only [Int.cast_natCast, abs_of_pos hΛ_pos] at hcf
      have hbeats : 171 * (a + b) < 2 * 3 ^ b :=
        lt_of_le_of_lt (Nat.mul_le_mul_left 171 (by omega : a + b ≤ 2 * b)) (exp3_beats_171 b hb7)
      have hbeatsR : 171 * ((a + b : ℕ) : ℝ) < 2 * (3 : ℝ) ^ b := by exact_mod_cast hbeats
      have hcontra : 1 / (3 : ℝ) ^ b < 2 / (171 * ((a + b : ℕ) : ℝ)) := by
        rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith
      linarith
    · have hb70 : 70 ≤ b := by omega
      have hrh := hrhin (a + b) (by omega) ((a + 2 * b : ℕ) : ℤ)
      simp only [Int.cast_natCast, abs_of_pos hΛ_pos] at hrh
      have hk1 : (1 : ℝ) ≤ ((a + b : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ a + b by omega)
      have hp : ((a + b : ℕ) : ℝ) ^ (133 / 10 : ℝ) ≤ ((a + b : ℕ) : ℝ) ^ (14 : ℕ) := by
        rw [← Real.rpow_natCast ((a + b : ℕ) : ℝ) 14]
        exact Real.rpow_le_rpow_of_exponent_le hk1 (by norm_num)
      have hrh14 : 1 / (484 * ((a + b : ℕ) : ℝ) ^ (14 : ℕ)) <
          ((a + 2 * b : ℕ) : ℝ) * Real.log 2 - ((a + b : ℕ) : ℝ) * Real.log 3 := by
        have hle : 1 / (484 * ((a + b : ℕ) : ℝ) ^ (14 : ℕ)) ≤
            1 / (484 * ((a + b : ℕ) : ℝ) ^ (133 / 10 : ℝ)) := by
          apply one_div_le_one_div_of_le (by positivity)
          linarith
        linarith
      have hbeats : 484 * (a + b) ^ 14 < 3 ^ b :=
        lt_of_le_of_lt (Nat.mul_le_mul_left 484 (Nat.pow_le_pow_left (by omega : a + b ≤ 2 * b) 14))
          (exp3_beats_rhin_two_block b hb70)
      have hbeatsR : 484 * ((a + b : ℕ) : ℝ) ^ (14 : ℕ) < (3 : ℝ) ^ b := by exact_mod_cast hbeats
      have hcontra : 1 / (3 : ℝ) ^ b < 1 / (484 * ((a + b : ℕ) : ℝ) ^ (14 : ℕ)) := by
        rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith
      linarith
  · exact two_block_small_check ha ha_lt_b (by omega) h3lt2 hD_le_num

#print axioms cyclic_pref_total_step
#print axioms no_pow_two_sub_pow_three_eq_one
#print axioms pow_three_sub_pow_two_eq_one_iff
#print axioms generalized_single_site_diff_dvd
#print axioms generalized_two_site_diff_dvd
#print axioms generalized_balanced_one_denom_dvd
#print axioms generalized_subdyadic_denom_dvd
#print axioms no_nontrivial_cycle_balanced_one
#print axioms no_nontrivial_cycle_subdyadic_strict
#print axioms three_x_minus_one_subdyadic_unique
#print axioms no_nontrivial_cycle_single_site_diff_le_three
#print axioms two_block_one_two_denom_dvd
#print axioms no_nontrivial_cycle_two_block_one_two_of_rhin

end CollatzConjecture.ExactCycleRigidity
