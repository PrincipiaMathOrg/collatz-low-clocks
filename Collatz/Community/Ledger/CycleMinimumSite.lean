import Mathlib
import Collatz.Community.Ledger.StretchCoverExclusion

/-!
# The cycle minimum on orbit sites, and the repeated-stretch cycle exclusion

Opus 5.5 via Claude Code, for the Cycle arithmetic route (task lean-773ff2635826).

For a positive shortcut cycle `T^A a = a` with `k` odd sites and `3^k < 2^A`:
* `cycle_product`: `2^A · ∏ z = ∏ g(z)` over the sites, `g z = z` (even), `3z+1` (odd);
* `cycle_min_ineq`: if every site is `≥ m`, then `2^A (3m)^k ≤ 3^k (3m+1)^k`
  (each odd factor `(3z+1)/(3z) ≤ (3m+1)/(3m)`);
* `bernoulli_nat`: `(N+1)^k (N−k) ≤ N^(k+1)` for `k ≤ N`;
* `cycle_min_site_bound`: under the explicit two-logarithm hypothesis
  `2^A < 485·A^14·(2^A − 3^k)`, some site satisfies `T^n a + 1 ≤ 162·A^15`.
  (Derivation: `3m(2^A − 3^k) ≤ k 2^A`, then divide by `D = 2^A − 3^k`.)
* `no_cycle_of_strong_cover_twoLog`: with `H = 162 A^15`, `no_cycle_of_strong_cover` excludes
  every positive cycle covered by strong repeated stretches (any number of them).
The two-logarithm lower bound is an explicit hypothesis (the outside input of critique
n-9afe9c27e8, item (2); cf. `MerleTwoLogBound`, `PeriodicRank.RhinTwoLogBound`).
-/

namespace CollatzConjecture.RepeatedStretchSites

open Function CollatzConjecture.SignedPrefixGate Finset

/-- Odd indicator, as the one-step odd count. -/
def oddInd (z : ℕ) : ℕ := oddCount 1 z

theorem oddInd_eq (z : ℕ) : oddInd z = if Even z then 0 else 1 := by
  unfold oddInd
  by_cases h : Even z <;> simp [oddCount, h]

theorem oddCount_eq_sum : ∀ (A a : ℕ),
    oddCount A a = ∑ n ∈ range A, oddInd (shortcutStep^[n] a)
  | 0, a => by simp [oddCount]
  | A + 1, a => by
    rw [show A + 1 = 1 + A by omega, oddCount_add 1 A a, oddCount_eq_sum A,
      show 1 + A = A + 1 by omega, sum_range_succ', add_comm]
    congr 1
    all_goals (apply sum_congr rfl; intro n _; rw [← iterate_add_apply])

theorem step_pos {z : ℕ} (hz : 0 < z) : 0 < shortcutStep z := by
  rcases Nat.even_or_odd z with h | h
  · rw [TenHalvingMerger.step_of_even (Nat.even_iff.mp h)]; obtain ⟨r, hr⟩ := h; omega
  · rw [TenHalvingMerger.step_of_odd (Nat.odd_iff.mp h)]; omega

theorem iter_pos (a : ℕ) (ha : 0 < a) : ∀ n, 0 < shortcutStep^[n] a
  | 0 => ha
  | n + 1 => by rw [iterate_succ_apply']; exact step_pos (iter_pos a ha n)

theorem two_mul_step (z : ℕ) :
    2 * shortcutStep z = if Even z then z else 3 * z + 1 := by
  split_ifs with h
  · rw [TenHalvingMerger.step_of_even (Nat.even_iff.mp h)]; obtain ⟨r, hr⟩ := h; omega
  · have := Nat.odd_iff.mp (Nat.not_even_iff_odd.mp h)
    rw [TenHalvingMerger.step_of_odd this]; omega

theorem cycle_product (a A : ℕ) (ha : 0 < a) (hcyc : shortcutStep^[A] a = a) :
    2 ^ A * ∏ n ∈ range A, shortcutStep^[n] a =
      ∏ n ∈ range A, (if Even (shortcutStep^[n] a) then shortcutStep^[n] a
        else 3 * shortcutStep^[n] a + 1) := by
  have hshift : ∏ n ∈ range A, shortcutStep^[n + 1] a = ∏ n ∈ range A, shortcutStep^[n] a := by
    have h1 := prod_range_succ (fun n => shortcutStep^[n] a) A
    have h2 := prod_range_succ' (fun n => shortcutStep^[n] a) A
    simp only [iterate_zero, id_eq, hcyc] at h1 h2
    exact Nat.eq_of_mul_eq_mul_right ha (h2.symm.trans h1)
  calc 2 ^ A * ∏ n ∈ range A, shortcutStep^[n] a
      = 2 ^ A * ∏ n ∈ range A, shortcutStep^[n + 1] a := by rw [hshift]
    _ = ∏ n ∈ range A, (2 * shortcutStep^[n + 1] a) := by
        rw [prod_mul_distrib, prod_const, card_range]
    _ = _ := prod_congr rfl (fun n _ => by rw [iterate_succ_apply', two_mul_step])

theorem cycle_min_ineq (a A m : ℕ) (ha : 0 < a) (hcyc : shortcutStep^[A] a = a)
    (hm : ∀ n < A, m ≤ shortcutStep^[n] a) :
    2 ^ A * (3 * m) ^ oddCount A a ≤ 3 ^ oddCount A a * (3 * m + 1) ^ oddCount A a := by
  rw [oddCount_eq_sum]
  have hfac : ∀ n ∈ range A,
      (3 * m) ^ oddInd (shortcutStep^[n] a) *
        (if Even (shortcutStep^[n] a) then shortcutStep^[n] a else 3 * shortcutStep^[n] a + 1) ≤
      ((3 * m + 1) ^ oddInd (shortcutStep^[n] a) * 3 ^ oddInd (shortcutStep^[n] a)) *
        shortcutStep^[n] a := by
    intro n hn
    have hmn := hm n (mem_range.mp hn)
    rw [oddInd_eq]
    split_ifs
    · simp
    · simp only [pow_one]; nlinarith
  have hprod : ∏ n ∈ range A, ((3 * m) ^ oddInd (shortcutStep^[n] a) *
        (if Even (shortcutStep^[n] a) then shortcutStep^[n] a else 3 * shortcutStep^[n] a + 1)) ≤
      ∏ n ∈ range A, (((3 * m + 1) ^ oddInd (shortcutStep^[n] a) *
        3 ^ oddInd (shortcutStep^[n] a)) * shortcutStep^[n] a) := by
    exact Finset.prod_le_prod' hfac
  simp only [prod_mul_distrib, prod_pow_eq_pow_sum] at hprod
  rw [← cycle_product a A ha hcyc] at hprod
  have hP : 0 < ∏ n ∈ range A, shortcutStep^[n] a :=
    prod_pos (fun i _ => iter_pos a ha i)
  generalize ∏ n ∈ range A, shortcutStep^[n] a = P at hprod hP
  generalize ∑ i ∈ range A, oddInd (shortcutStep^[i] a) = k at hprod ⊢
  have : (2 ^ A * (3 * m) ^ k) * P ≤ (3 ^ k * (3 * m + 1) ^ k) * P := by
    calc (2 ^ A * (3 * m) ^ k) * P = (3 * m) ^ k * (2 ^ A * P) := by ring
      _ ≤ (3 * m + 1) ^ k * 3 ^ k * P := hprod
      _ = (3 ^ k * (3 * m + 1) ^ k) * P := by ring
  exact Nat.le_of_mul_le_mul_right this hP

theorem bernoulli_aux (N k : ℕ) (hk : k + 1 ≤ N) :
    (N + 1) * (N - (k + 1)) ≤ N * (N - k) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [show k + 1 + d - (k + 1) = d by omega, show k + 1 + d - k = d + 1 by omega]
  nlinarith

theorem bernoulli_nat (N : ℕ) : ∀ k, k ≤ N → (N + 1) ^ k * (N - k) ≤ N ^ (k + 1)
  | 0, _ => by simp
  | k + 1, hk => by
    have ih := bernoulli_nat N k (by omega)
    calc (N + 1) ^ (k + 1) * (N - (k + 1)) = (N + 1) ^ k * ((N + 1) * (N - (k + 1))) := by ring
      _ ≤ (N + 1) ^ k * (N * (N - k)) := Nat.mul_le_mul_left _ (bernoulli_aux N k hk)
      _ = ((N + 1) ^ k * (N - k)) * N := by ring
      _ ≤ N ^ (k + 1) * N := Nat.mul_le_mul_right _ ih
      _ = N ^ (k + 1 + 1) := by ring

theorem cycle_min_site_bound (a A : ℕ) (hA : 1 ≤ A) (ha : 0 < a)
    (hcyc : shortcutStep^[A] a = a)
    (hk : 3 ^ oddCount A a < 2 ^ A)
    (hlog : 2 ^ A < 485 * A ^ 14 * (2 ^ A - 3 ^ oddCount A a)) :
    ∃ n < A, shortcutStep^[n] a + 1 ≤ 162 * A ^ 15 := by
  obtain ⟨n0, hn0, hmin⟩ := exists_min_image (range A) (fun n => shortcutStep^[n] a)
    (nonempty_range_iff.mpr (by omega))
  refine ⟨n0, mem_range.mp hn0, ?_⟩
  obtain ⟨m, hmdef⟩ : ∃ m, m = shortcutStep^[n0] a := ⟨_, rfl⟩
  have hm : ∀ n < A, m ≤ shortcutStep^[n] a := by
    intro n hn
    rw [hmdef]
    exact hmin n (mem_range.mpr hn)
  have hineq := cycle_min_ineq a A m ha hcyc hm
  have hkA := oddCount_le A a
  rw [← hmdef]
  generalize oddCount A a = k at hineq hk hlog hkA
  have hA15 : 1 ≤ A ^ 15 := Nat.one_le_pow 15 A hA
  by_cases hkN : k ≤ 3 * m
  · have hb := bernoulli_nat (3 * m) k hkN
    have h1 : 2 ^ A * (3 * m) ^ k * (3 * m - k) ≤ 3 ^ k * (3 * m) ^ k * (3 * m) := by
      calc 2 ^ A * (3 * m) ^ k * (3 * m - k) ≤ 3 ^ k * (3 * m + 1) ^ k * (3 * m - k) :=
            Nat.mul_le_mul_right _ hineq
        _ = 3 ^ k * ((3 * m + 1) ^ k * (3 * m - k)) := by ring
        _ ≤ 3 ^ k * (3 * m) ^ (k + 1) := Nat.mul_le_mul_left _ hb
        _ = 3 ^ k * (3 * m) ^ k * (3 * m) := by ring
    have hmpos : 0 < m := by rw [hmdef]; exact iter_pos a ha n0
    have hPk : 0 < (3 * m) ^ k := by positivity
    have h2 : 2 ^ A * (3 * m - k) ≤ 3 ^ k * (3 * m) := by
      have : (3 * m) ^ k * (2 ^ A * (3 * m - k)) ≤ (3 * m) ^ k * (3 ^ k * (3 * m)) := by
        calc (3 * m) ^ k * (2 ^ A * (3 * m - k)) = 2 ^ A * (3 * m) ^ k * (3 * m - k) := by ring
          _ ≤ 3 ^ k * (3 * m) ^ k * (3 * m) := h1
          _ = (3 * m) ^ k * (3 ^ k * (3 * m)) := by ring
      exact Nat.le_of_mul_le_mul_left this hPk
    zify [hkN] at h2
    zify [hk.le] at hlog
    have hD : (0 : ℤ) < 2 ^ A - 3 ^ k := by
      have : (3 : ℤ) ^ k < 2 ^ A := by exact_mod_cast hk
      linarith
    have h3 : (3 * m : ℤ) * (2 ^ A - 3 ^ k) ≤ k * 2 ^ A := by linarith
    have h4 : (k : ℤ) * 2 ^ A ≤ k * (485 * A ^ 14 * (2 ^ A - 3 ^ k)) :=
      mul_le_mul_of_nonneg_left hlog.le (by positivity)
    have h5 : (3 * m : ℤ) * (2 ^ A - 3 ^ k) ≤ (485 * k * A ^ 14) * (2 ^ A - 3 ^ k) := by
      linarith
    have h6 : (3 * m : ℤ) ≤ 485 * k * A ^ 14 := le_of_mul_le_mul_right h5 hD
    have hkAZ : (k : ℤ) ≤ A := by exact_mod_cast hkA
    have h7 : (485 * k * A ^ 14 : ℤ) ≤ 485 * A ^ 15 := by
      have : (k : ℤ) * A ^ 14 ≤ A * A ^ 14 := mul_le_mul_of_nonneg_right hkAZ (by positivity)
      calc (485 * k * A ^ 14 : ℤ) = 485 * (k * A ^ 14) := by ring
        _ ≤ 485 * (A * A ^ 14) := by linarith
        _ = 485 * A ^ 15 := by ring
    have h8 : (3 * m : ℤ) ≤ 485 * A ^ 15 := le_trans h6 h7
    have h9 : 3 * m ≤ 485 * A ^ 15 := by exact_mod_cast h8
    omega
  · have hle : A ≤ A ^ 15 := Nat.le_self_pow (by norm_num) A
    omega

/-- Repeated-stretch cycle exclusion, modulo only the two-logarithm lower bound. -/
theorem no_cycle_of_strong_cover_twoLog (a A G : ℕ) (hA : 1 ≤ A) (ha : 0 < a)
    (hcyc : shortcutStep^[A] a = a)
    (hk : 3 ^ oddCount A a < 2 ^ A)
    (hlog : 2 ^ A < 485 * A ^ 14 * (2 ^ A - 3 ^ oddCount A a))
    (hcover : ∀ n < A, ∃ p B r m C, Stretch (shortcutStep^[p] a) B r m C ∧ 1 ≤ m ∧
      ((2 : ℤ) ^ B - 3 ^ r) * ((shortcutStep^[p] a : ℕ) : ℤ) - C ≠ 0 ∧
      StrongStretch B r m (162 * A ^ 15) G ∧ p ≤ n ∧ n ≤ p + m * B + G) : False := by
  have hA15 : 1 ≤ A ^ 15 := Nat.one_le_pow 15 A hA
  exact no_cycle_of_strong_cover a A (162 * A ^ 15) G (by omega)
    (cycle_min_site_bound a A hA ha hcyc hk hlog) hcover

#print axioms cycle_product
#print axioms cycle_min_ineq
#print axioms bernoulli_nat
#print axioms cycle_min_site_bound
#print axioms no_cycle_of_strong_cover_twoLog

end CollatzConjecture.RepeatedStretchSites
