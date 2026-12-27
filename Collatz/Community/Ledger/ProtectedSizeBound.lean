import Mathlib
import Collatz.Community.Ledger.AffineWordIdentityEmber10
import Collatz.Community.Ledger.ProtectedFamilyCRT

namespace CollatzConjecture.ProtectedSizeBound

open CollatzConjecture.DriftDescentEmber10
open CollatzConjecture.AffineWordIdentityEmber10

/-- Protected at level `k` (conditions of
`CollatzConjecture.ProtectedFamilyCRT.protected_family`): `n + 1` is
divisible by `2 ^ (k + 1)` with quotient `t`, `3 ^ (k + 1)` divides `n`,
and `3 ^ k * t ≡ 1 (mod 4)`. -/
def Protected (k n : ℕ) : Prop :=
  ∃ t, n + 1 = 2 ^ (k + 1) * t ∧ 3 ^ (k + 1) ∣ n ∧ 3 ^ k * t % 4 = 1

theorem protected_exists (k : ℕ) : ∃ n, Protected k n := by
  obtain ⟨n, t, h1, h2, h3⟩ := CollatzConjecture.ProtectedFamilyCRT.protected_family k
  exact ⟨n, t, h1, h2, h3⟩

theorem exists_minimal_protected (k : ℕ) :
    ∃ n, Protected k n ∧ ∀ m, Protected k m → n ≤ m := by
  classical
  exact ⟨Nat.find (protected_exists k), Nat.find_spec (protected_exists k),
    fun m hm => Nat.find_min' (protected_exists k) hm⟩

theorem protected_pos {k n : ℕ} (h : Protected k n) : 0 < n := by
  obtain ⟨t, h1, -, hmod⟩ := h
  have ht : 0 < t := by
    rcases Nat.eq_zero_or_pos t with ht0 | htpos
    · rw [ht0] at hmod
      simp at hmod
    · exact htpos
  have h2k : 2 ≤ 2 ^ (k + 1) := by
    calc (2 : ℕ) = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hP : 2 ≤ 2 ^ (k + 1) * t := Nat.mul_le_mul h2k ht
  omega

theorem three_pow_succ_le_of_protected {k n : ℕ} (h : Protected k n) :
    3 ^ (k + 1) ≤ n := by
  obtain ⟨t, h1, hdvd, hmod⟩ := h
  have hn : 0 < n := protected_pos ⟨t, h1, hdvd, hmod⟩
  exact Nat.le_of_dvd hn hdvd

/-- Protected prefix formula: while `j ≤ k + 1`,
`T^[j] n + 1 = 3 ^ j * 2 ^ (k + 1 - j) * t`. -/
theorem prefix_formula {k n t : ℕ} (h1 : n + 1 = 2 ^ (k + 1) * t) :
    ∀ j ≤ k + 1, T^[j] n + 1 = 3 ^ j * 2 ^ (k + 1 - j) * t := by
  intro j
  induction j with
  | zero =>
    intro _
    simpa using h1
  | succ j ih =>
    intro hj
    have ih' := ih (by omega)
    have h2pow : 2 ^ (k + 1 - j) = 2 * 2 ^ (k - j) := by
      have e : k + 1 - j = (k - j) + 1 := by omega
      rw [e, pow_succ, mul_comm]
    set P := 3 ^ j * 2 ^ (k - j) * t with hP
    have h2ev : T^[j] n + 1 = 2 * P := by
      rw [hP, ih', h2pow]
      ring
    have hodd : (T^[j] n) % 2 = 1 := by omega
    have hstep : T^[j + 1] n = (3 * T^[j] n + 1) / 2 := by
      rw [Function.iterate_succ_apply']
      simp only [T, if_neg (show ¬ (T^[j] n) % 2 = 0 by omega)]
    have e2 : k + 1 - (j + 1) = k - j := by omega
    rw [hstep, e2]
    have e3 : 3 ^ (j + 1) * 2 ^ (k - j) * t = 3 * P := by
      rw [hP, pow_succ]
      ring
    rw [e3]
    omega

theorem odd_iterate_of_protected {k n : ℕ} (h : Protected k n) {j : ℕ}
    (hj : j ≤ k) : (T^[j] n) % 2 = 1 := by
  obtain ⟨t, h1, -, -⟩ := h
  have hform := prefix_formula h1 j (by omega)
  have h2pow : 2 ^ (k + 1 - j) = 2 * 2 ^ (k - j) := by
    have e : k + 1 - j = (k - j) + 1 := by omega
    rw [e, pow_succ, mul_comm]
  set P := 3 ^ j * 2 ^ (k - j) * t with hP
  have h2ev : T^[j] n + 1 = 2 * P := by
    rw [hP, hform, h2pow]
    ring
  omega

theorem even_iterate_succ_of_protected {k n : ℕ} (h : Protected k n) :
    (T^[k + 1] n) % 2 = 0 := by
  obtain ⟨t, h1, -, hmod⟩ := h
  have htodd : t % 2 = 1 := by
    have h1' : (3 ^ k * t) % 2 = 1 := by omega
    have h3k : (3 ^ k) % 2 = 1 :=
      Nat.odd_iff.mp (Odd.pow (show Odd (3 : ℕ) from ⟨1, rfl⟩))
    have hmul := Nat.mul_mod (3 ^ k) t 2
    rw [h3k] at hmul
    omega
  have hform := prefix_formula h1 (k + 1) le_rfl
  simp only [Nat.sub_self, pow_zero, mul_one] at hform
  have hu : (3 ^ (k + 1) * t) % 2 = 1 :=
    Nat.odd_iff.mp ((Odd.pow (show Odd (3 : ℕ) from ⟨1, rfl⟩)).mul
      (Nat.odd_iff.mpr htodd))
  omega

theorem odd_iterate_succ_succ_of_protected {k n : ℕ} (h : Protected k n) :
    (T^[k + 2] n) % 2 = 1 := by
  have hEven : (T^[k + 1] n) % 2 = 0 := even_iterate_succ_of_protected h
  obtain ⟨t, h1, -, hmod⟩ := h
  have hform := prefix_formula h1 (k + 1) le_rfl
  simp only [Nat.sub_self, pow_zero, mul_one] at hform
  have hu4 : (3 ^ (k + 1) * t) % 4 = 3 := by
    have e : 3 ^ (k + 1) * t = 3 * (3 ^ k * t) := by
      rw [pow_succ]
      ring
    rw [e, Nat.mul_mod, hmod]
  have hstep : T^[k + 2] n = (T^[k + 1] n) / 2 := by
    have e : k + 2 = (k + 1) + 1 := by omega
    rw [e, Function.iterate_succ_apply']
    simp only [T, if_pos hEven]
  rw [hstep]
  omega

theorem orbOdds_eq_of_all_odd (J : ℕ) : ∀ n : ℕ,
    (∀ i < J, (T^[i] n) % 2 = 1) → orbOdds J n = J := by
  induction J with
  | zero =>
    intro n _
    simp [orbOdds]
  | succ J ih =>
    intro n h
    have h0 : n % 2 = 1 := h 0 (by omega)
    have htail : ∀ i < J, (T^[i] (T n)) % 2 = 1 := by
      intro i hi
      have hi1 := h (i + 1) (by omega)
      rwa [Function.iterate_succ_apply] at hi1
    simp only [orbOdds, if_pos h0]
    rw [ih _ htail]
    omega

theorem orbOdds_add (a b : ℕ) (n : ℕ) :
    orbOdds (a + b) n = orbOdds a n + orbOdds b (T^[a] n) := by
  induction a generalizing n with
  | zero => simp [orbOdds]
  | succ a ih =>
    have e : a + 1 + b = (a + b) + 1 := by omega
    rw [e]
    simp only [orbOdds, Function.iterate_succ_apply]
    rw [ih]
    omega

theorem orbOdds_mono {a J : ℕ} (h : a ≤ J) (n : ℕ) :
    orbOdds a n ≤ orbOdds J n := by
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [orbOdds_add]
  omega

theorem orbOdds_ge_of_protected {k n J : ℕ} (h : Protected k n) (hJ : k + 1 ≤ J) :
    k + 1 ≤ orbOdds J n := by
  have hpre : orbOdds (k + 1) n = k + 1 :=
    orbOdds_eq_of_all_odd (k + 1) n (fun i hi => odd_iterate_of_protected h (by omega))
  have hmono := orbOdds_mono hJ n
  omega

theorem orbOdds_ge2_of_protected {k n J : ℕ} (h : Protected k n) (hJ : k + 3 ≤ J) :
    k + 2 ≤ orbOdds J n := by
  have hpre1 : orbOdds (k + 1) n = k + 1 :=
    orbOdds_eq_of_all_odd (k + 1) n (fun i hi => odd_iterate_of_protected h (by omega))
  have hpre3 : orbOdds (k + 3) n = k + 2 := by
    have e : k + 3 = (k + 1) + 2 := by omega
    have hev : (T^[k + 1] n) % 2 = 0 := even_iterate_succ_of_protected h
    have hodd2 : (T (T^[k + 1] n)) % 2 = 1 := by
      have h2 := odd_iterate_succ_succ_of_protected h
      have e2 : k + 2 = (k + 1) + 1 := by omega
      rw [e2, Function.iterate_succ_apply'] at h2
      exact h2
    have htwo : orbOdds 2 (T^[k + 1] n) = 1 := by
      simp only [orbOdds, if_neg (show ¬ (T^[k + 1] n) % 2 = 1 by omega),
        if_pos hodd2]
    rw [e, orbOdds_add, hpre1, htwo]
  have hmono := orbOdds_mono hJ n
  omega

theorem twelve_mul_pow_three_le {k : ℕ} (hk : 2 ≤ k) : 12 * 3 ^ k ≤ 16 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k _ ih =>
    rw [pow_succ, pow_succ]
    omega

/-- The prefix odd-count bound alone cannot yield hypothesis `hn`:
`D ≥ k + 2` would need `2 ^ (4 * k - 2) < 3 ^ (k + 1)`, which is false
for `k ≥ 2`. Unconditional `hn` needs a stronger orbit odd-count lower
bound (the open pseudorandomness input, cf. n-04e2708bd2). -/
theorem not_two_pow_lt_three_pow_succ (k : ℕ) (hk : 2 ≤ k) :
    ¬ 2 ^ (4 * k - 2) < 3 ^ (k + 1) := by
  have h1 : 12 * 3 ^ k ≤ 16 ^ k := twelve_mul_pow_three_le hk
  have h2 : (16 : ℕ) ^ k = 4 * 2 ^ (4 * k - 2) := by
    calc (16 : ℕ) ^ k = 2 ^ (4 * k) := by
          rw [show (16 : ℕ) = 2 ^ 4 by norm_num, ← pow_mul]
      _ = 2 ^ 2 * 2 ^ (4 * k - 2) := by
          rw [← pow_add]
          congr 1
          omega
      _ = 4 * 2 ^ (4 * k - 2) := by norm_num
  have h3 : 4 * 3 ^ (k + 1) ≤ 4 * 2 ^ (4 * k - 2) := by
    have e3 : 4 * 3 ^ (k + 1) = 12 * 3 ^ k := by
      rw [pow_succ]
      ring
    rw [e3, ← h2]
    exact h1
  omega

/-- Sufficient criterion for hypothesis `hn` of
`AffineWordIdentityEmber10.orbit_descent_of_drift` at protected `n`:
`hn` follows from `2 ^ (J - orbOdds J n) < 3 ^ (k + 1)`, since protected
`n` satisfies `3 ^ (k + 1) ≤ n`. -/
theorem hn_of_criterion {k n J : ℕ} (h : Protected k n)
    (hc : 2 ^ (J - orbOdds J n) < 3 ^ (k + 1)) :
    2 ^ (J - orbOdds J n) < n :=
  lt_of_lt_of_le hc (three_pow_succ_le_of_protected h)

/-- At `J = 5 * k`, hypothesis `hn` follows from any orbit odd-count
lower bound `Dlog ≤ orbOdds (5 * k) n` with `2 ^ (5 * k - Dlog) <
3 ^ (k + 1)`. The prefix bound `orbOdds ≥ k + 2` does not suffice for
`k ≥ 2` (`not_two_pow_lt_three_pow_succ`). -/
theorem hn_of_odd_lower {k n : ℕ} (h : Protected k n) {Dlog : ℕ}
    (hD : Dlog ≤ orbOdds (5 * k) n)
    (hc : 2 ^ (5 * k - Dlog) < 3 ^ (k + 1)) :
    2 ^ (5 * k - orbOdds (5 * k) n) < n := by
  apply hn_of_criterion h
  exact lt_of_le_of_lt
    (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le_sub_left hD _)) hc

/-- Protected descent from drift plus the size criterion: the remaining
inputs for `AffineWordIdentityEmber10.orbit_descent_of_drift` at a
protected start are exactly the drift bound and the criterion
`2 ^ (J - orbOdds J n) < 3 ^ (k + 1)`. -/
theorem protected_descent {k J n : ℕ} {δ : ℝ} (hJ : J = 5 * k)
    (h : Protected k n)
    (hdrift : (orbOdds J n : ℝ) * Real.log 3 - (J : ℝ) * Real.log 2
      ≤ -δ * (k : ℝ))
    (hδk : Real.log 2 ≤ δ * (k : ℝ))
    (hc : 2 ^ (J - orbOdds J n) < 3 ^ (k + 1)) :
    T^[J] n < n :=
  orbit_descent_of_drift hJ hdrift hδk (hn_of_criterion h hc)

end CollatzConjecture.ProtectedSizeBound
