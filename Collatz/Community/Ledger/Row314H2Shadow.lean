import Collatz.Community.Ledger.ReflectedPrefixTransport
import Mathlib.Dynamics.PeriodicPts.Defs

/-!
The two arms of the h=2 chart have exact signed shortcut prefixes.
The right arm sees the reflected period-eleven cycle from 25.
-/

namespace CollatzConjecture.Row314H2Shadow

open Function
open ReflectedCollatz (step oddCount)
open ReflectedPrefixTransport (paired_iterate)

private theorem prefix_factor {k N q : ℕ} (le : k ≤ N) :
    2 ^ k * (2 ^ (N - k) * q) = 2 ^ N * q := by
  rw [← Nat.mul_assoc, ← pow_add, Nat.add_sub_of_le le]

private theorem reflected_one (k : ℕ) : (step^[k]) 1 = 1 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply, ReflectedCollatz.step_one, ih]

private theorem reflected_one_odds (k : ℕ) : oddCount k 1 = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [oddCount, ReflectedCollatz.step_one, ih]

theorem left_shadow {N k t q : ℕ} (eq : t + 1 = 2 ^ N * q) (le : k ≤ N) :
    (shortcutStep^[k]) t + 1 = 3 ^ k * (2 ^ (N - k) * q) := by
  have start : t + 1 = 2 ^ k * (2 ^ (N - k) * q) := eq.trans (prefix_factor le).symm
  simpa only [reflected_one, reflected_one_odds] using paired_iterate k (by decide : 0 < (1 : ℕ)) start

theorem right_shadow {N k t q : ℕ} (eq : t + 1 = 2 ^ N * q) (le : k ≤ N) :
    (shortcutStep^[k]) (27 * t + 2) + (step^[k]) 25 =
      3 ^ oddCount k 25 * (2 ^ (N - k) * (27 * q)) := by
  have start : (27 * t + 2) + 25 = 2 ^ k * (2 ^ (N - k) * (27 * q)) := calc
    _ = 27 * (t + 1) := by ring
    _ = 2 ^ N * (27 * q) := by rw [eq]; ring
    _ = _ := (prefix_factor le).symm
  exact paired_iterate k (by decide : 0 < (25 : ℕ)) start

private theorem reflected_period : IsPeriodicPt step 11 25 := by
  change (step^[11]) 25 = 25
  decide +kernel

private theorem reflected_mod (k : ℕ) :
    (step^[k]) 25 = (step^[k % 11]) 25 :=
  (reflected_period.iterate_mod_apply k).symm

private theorem reflected_mod9 (k : ℕ) :
    (step^[k]) 25 % 9 = 8 ↔ k % 11 = 10 := by
  rw [reflected_mod]
  have table : ∀ i : Fin 11, (step^[i.val]) 25 % 9 = 8 ↔ i.val = 10 := by decide +kernel
  exact table ⟨k % 11, Nat.mod_lt _ (by decide)⟩

private theorem reflected_not_eight_mod18 (k : ℕ) : (step^[k]) 25 % 18 ≠ 8 := by
  rw [reflected_mod]
  have table : ∀ i : Fin 11, (step^[i.val]) 25 % 18 ≠ 8 := by decide +kernel
  exact table ⟨k % 11, Nat.mod_lt _ (by decide)⟩

private theorem reflected_seventeen {k : ℕ} (phase : k % 11 = 10) :
    (step^[k]) 25 = 17 := by
  rw [reflected_mod, phase]
  decide +kernel

theorem no_even_unit_before_boundary {N k t q : ℕ}
    (eq : t + 1 = 2 ^ N * q) (early : k < N) :
    ¬(Even ((shortcutStep^[k]) t) ∧ ((shortcutStep^[k]) t) % 9 = 1) ∧
    ¬(Even ((shortcutStep^[k]) (27 * t + 2)) ∧ ((shortcutStep^[k]) (27 * t + 2)) % 9 = 1) := by
  obtain ⟨d, hd⟩ := dvd_pow_self 2 (show N - k ≠ 0 by omega)
  constructor
  · rintro ⟨even, _⟩
    have formula := left_shadow eq early.le
    have parity : 2 ∣ (shortcutStep^[k]) t + 1 := by
      refine ⟨3 ^ k * d * q, ?_⟩
      rw [formula, hd]
      ring
    rw [Nat.even_iff] at even
    have mod := Nat.mod_eq_zero_of_dvd parity
    omega
  · let y := (shortcutStep^[k]) (27 * t + 2)
    let c := (step^[k]) 25
    rintro ⟨even, unit⟩
    change Even y at even
    change y % 9 = 1 at unit
    have formula := right_shadow eq early.le
    have sum : 18 ∣ y + c := by
      refine ⟨3 ^ oddCount k 25 * d * (3 * q), ?_⟩
      change (shortcutStep^[k]) (27 * t + 2) + (step^[k]) 25 = _
      rw [formula, hd]
      ring
    have mod := Nat.mod_eq_zero_of_dvd sum
    have avoid : c % 18 ≠ 8 := reflected_not_eight_mod18 k
    rw [Nat.even_iff] at even
    omega

private theorem shadow_sum_boundary {N t q : ℕ} (eq : t + 1 = 2 ^ N * q) :
    (shortcutStep^[N]) (27 * t + 2) + (step^[N]) 25 = 27 * (3 ^ oddCount N 25 * q) := by
  have h := right_shadow eq (show N ≤ N from le_rfl)
  simpa only [Nat.sub_self, pow_zero, one_mul, Nat.mul_assoc, Nat.mul_left_comm] using h

theorem boundary_even_unit_iff {N t q : ℕ} (eq : t + 1 = 2 ^ N * q) (odd : Odd q) :
    (Even ((shortcutStep^[N]) (27 * t + 2)) ∧ ((shortcutStep^[N]) (27 * t + 2)) % 9 = 1) ↔
      N % 11 = 10 := by
  let y := (shortcutStep^[N]) (27 * t + 2)
  let c := (step^[N]) 25
  have formula : y + c = 27 * (3 ^ oddCount N 25 * q) := shadow_sum_boundary eq
  have sumMod : (y + c) % 9 = 0 := Nat.mod_eq_zero_of_dvd
    ⟨3 * (3 ^ oddCount N 25 * q), by rw [formula]; ring⟩
  constructor
  · rintro ⟨_, unit⟩
    change y % 9 = 1 at unit
    exact (reflected_mod9 N).mp (by change c % 9 = 8; omega)
  · intro phase
    have cEq : c = 17 := reflected_seventeen phase
    have sumOdd : Odd (y + c) := by
      rw [formula]
      exact (by decide : Odd (27 : ℕ)).mul ((by decide : Odd (3 : ℕ)).pow.mul odd)
    rw [Nat.odd_iff] at sumOdd
    refine ⟨Nat.even_iff.mpr ?_, ?_⟩
    · change y % 2 = 0
      omega
    · change y % 9 = 1
      omega

private theorem odds_add (j k x : ℕ) :
    oddCount (j + k) x = oddCount j x + oddCount k ((step^[j]) x) := by
  induction j generalizing x with
  | zero => simp [oddCount]
  | succ j ih =>
    rw [Nat.succ_add, oddCount, oddCount, iterate_succ_apply, ih]
    omega

private theorem odd_count_boundary (m : ℕ) : oddCount (10 + 11 * m) 25 = 6 + 7 * m := by
  induction m with
  | zero => decide +kernel
  | succ m ih =>
    rw [show 10 + 11 * (m + 1) = 11 + (10 + 11 * m) by omega, odds_add]
    rw [show (step^[11]) 25 = 25 by decide +kernel, show oddCount 11 25 = 7 by decide +kernel, ih]
    omega

theorem boundary_shadow {m t q : ℕ} (eq : t + 1 = 2 ^ (10 + 11 * m) * q) :
    (shortcutStep^[10 + 11 * m]) (27 * t + 2) + 17 = 3 ^ (9 + 7 * m) * q := by
  rw [← reflected_seventeen (show (10 + 11 * m) % 11 = 10 by omega), shadow_sum_boundary eq,
    odd_count_boundary, show 9 + 7 * m = 3 + (6 + 7 * m) by omega]
  simp only [pow_add]
  norm_num
  ring

theorem clock_ten {N t q : ℕ} (eq : t + 1 = 2 ^ N * q) (late : 10 ≤ N) :
    let y := (shortcutStep^[10]) (27 * t + 2)
    1024 * y = 19683 * t + 2275 ∧ y % 9 = 1 := by
  let y := (shortcutStep^[10]) (27 * t + 2)
  have shadow : y + 17 = 19683 * (2 ^ (N - 10) * q) := by
    have formula := right_shadow eq late
    rw [show (step^[10]) 25 = 17 by decide +kernel,
      show oddCount 10 25 = 6 by decide +kernel] at formula
    change y + 17 = _
    convert formula using 1
    ring
  have times : 1024 * (y + 17) = 19683 * (t + 1) := by
    rw [shadow, eq, show (2 : ℕ) ^ N = 1024 * 2 ^ (N - 10) by
      change (2 : ℕ) ^ N = 2 ^ 10 * 2 ^ (N - 10)
      rw [← pow_add, Nat.add_sub_of_le late]]
    ring
  have unit : (y + 17) % 9 = 0 := Nat.mod_eq_zero_of_dvd
    ⟨2187 * (2 ^ (N - 10) * q), by rw [shadow]; ring⟩
  exact ⟨by omega, by omega⟩

theorem clock_ten_row {N t q : ℕ} (eq : t + 1 = 2 ^ N * q) (late : 16 ≤ N) :
    ((shortcutStep^[10]) (27 * t + 2)) % 576 = 559 := by
  let y := (shortcutStep^[10]) (27 * t + 2)
  have shadow : y + 17 = 19683 * (2 ^ (N - 10) * q) := by
    have formula := right_shadow eq (show 10 ≤ N from by omega)
    rw [show (step^[10]) 25 = 17 by decide +kernel,
      show oddCount 10 25 = 6 by decide +kernel] at formula
    change y + 17 = _
    convert formula using 1
    ring
  obtain ⟨d, hd⟩ := (show 64 ∣ (2 : ℕ) ^ (N - 10) by
    simpa using Nat.pow_dvd_pow 2 (show 6 ≤ N - 10 by omega))
  have mod : (y + 17) % 576 = 0 := Nat.mod_eq_zero_of_dvd
    ⟨2187 * d * q, by rw [shadow, hd]; ring⟩
  change y % 576 = 559
  omega

#print axioms no_even_unit_before_boundary
#print axioms boundary_even_unit_iff
#print axioms boundary_shadow
#print axioms clock_ten
#print axioms clock_ten_row
end CollatzConjecture.Row314H2Shadow
