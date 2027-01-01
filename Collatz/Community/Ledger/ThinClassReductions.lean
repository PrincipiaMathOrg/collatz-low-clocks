import Mathlib
import Collatz.Ledger.BasinDensityBridge
import Collatz.Community.Ledger.ShortcutBasics

/-! # Thin classes of starts that decide the conjecture (Sander 1990, Redero 2026)

Two reductions of `∀ n > 0, ReachesOne n` to a thin set of odd starts.

* `sander_thin_class` (J. W. Sander, *On the (3N+1)-conjecture*, Acta Arith. 55 (1990), Theorem 1):
  if for one `m` every odd `b ≡ (4^m - 1)/3 (mod 2^(2m-1))` reaches `1`, every odd start does.
  The proof is the lift `b ↦ 4 b + 1`, which keeps the next odd orbit point
  (`iterate_three_four_mul_add_one`): `m` lifts send any odd `b` into the class.
* `redero_odd_multiples_of_three` (J. Redero, Zenodo 2026, Corollary 2.2, unrefereed): if every
  odd multiple of `3` reaches `1`, every start does. An odd `n` prime to `3` has an odd
  predecessor `b = (2^k n - 1)/3` divisible by `3`, with `2^k n ≡ 1 (mod 9)`.

Both use that `ReachesOne` is invariant along shortcut steps (`reachesOne_step_iff`,
`reachesOne_iterate_iff`, restating `ShortcutBasics`) and that odd starts suffice
(`reachesOne_of_odd`).
-/

namespace CollatzConjecture.ThinClassReductions

open CollatzConjecture

/-- Reaching `1` is invariant under one shortcut step. -/
theorem reachesOne_step_iff (x : ℕ) : ReachesOne (shortcutStep x) ↔ ReachesOne x :=
  (reachesOne_shortcutStep x).symm

/-- Reaching `1` is invariant along the shortcut orbit. -/
theorem reachesOne_iterate_iff (k x : ℕ) : ReachesOne (shortcutStep^[k] x) ↔ ReachesOne x :=
  (reachesOne_shortcutIterate k x).symm

/-- Odd starts suffice. -/
theorem reachesOne_of_odd (h : ∀ b, 0 < b → Odd b → ReachesOne b) :
    ∀ n, 0 < n → ReachesOne n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rcases Nat.even_or_odd n with he | ho
    · have h0 : n % 2 = 0 := Nat.even_iff.mp he
      have h2 := two_mul_shortcutStep_of_mod_two_eq_zero h0
      exact (reachesOne_step_iff n).mp (ih _ (by omega) (by omega))
    · exact h n hn ho

/-- `T^k (2^k n) = n`. -/
theorem iterate_two_pow_mul : ∀ k n : ℕ, shortcutStep^[k] (2 ^ k * n) = n :=
  shortcutIterate_two_pow_mul

/-- For odd `b`, the starts `4 b + 1` and `b` share their next odd orbit point:
`T^3 (4 b + 1) = T b`. -/
theorem iterate_three_four_mul_add_one {b : ℕ} (hb : b % 2 = 1) :
    shortcutStep^[3] (4 * b + 1) = shortcutStep b := by
  have h1 : 2 * shortcutStep (4 * b + 1) = 3 * (4 * b + 1) + 1 :=
    two_mul_shortcutStep_of_mod_two_eq_one (by omega)
  have h1' : shortcutStep (4 * b + 1) = 6 * b + 2 := by omega
  have h2 : 2 * shortcutStep (6 * b + 2) = 6 * b + 2 :=
    two_mul_shortcutStep_of_mod_two_eq_zero (by omega)
  have h2' : shortcutStep (6 * b + 2) = 3 * b + 1 := by omega
  have h3 : 2 * shortcutStep (3 * b + 1) = 3 * b + 1 :=
    two_mul_shortcutStep_of_mod_two_eq_zero (by omega)
  have h4 := two_mul_shortcutStep_of_mod_two_eq_one hb
  show shortcutStep (shortcutStep (shortcutStep (4 * b + 1))) = shortcutStep b
  rw [h1', h2']
  omega

/-- `4^m ≡ 1 (mod 3)`. -/
theorem exists_third (m : ℕ) : ∃ c, 3 * c + 1 = 4 ^ m := by
  induction m with
  | zero => exact ⟨0, by norm_num⟩
  | succ m ih =>
    obtain ⟨c, hc⟩ := ih
    exact ⟨4 * c + 1, by rw [pow_succ]; omega⟩

/-- `m` lifts `b ↦ 4 b + 1` of an odd `b` reach `1` exactly when `b` does. -/
theorem reachesOne_lift : ∀ (m b c : ℕ), b % 2 = 1 → 3 * c + 1 = 4 ^ m →
    (ReachesOne (4 ^ m * b + c) ↔ ReachesOne b) := by
  intro m
  induction m with
  | zero =>
    intro b c _ hc
    have h0 : c = 0 := by rw [pow_zero] at hc; omega
    subst h0
    simp
  | succ m ih =>
    intro b c hb hc
    have hP : 0 < 4 ^ m := by positivity
    rw [pow_succ] at hc
    have hrw : 4 ^ (m + 1) * b + c = 4 ^ m * (4 * b + 1) + (c - 4 ^ m) := by
      rw [pow_succ]
      have h1 : 4 ^ m * (4 * b + 1) = 4 ^ m * 4 * b + 4 ^ m := by ring
      omega
    rw [hrw, ih (4 * b + 1) (c - 4 ^ m) (by omega) (by omega),
      ← reachesOne_iterate_iff 3 (4 * b + 1), iterate_three_four_mul_add_one hb,
      reachesOne_step_iff]

/-- **Sander 1990, Theorem 1.** If for one `m` every odd `b ≡ (2^(2m) - 1)/3 (mod 2^(2m-1))`
reaches `1`, then every odd start reaches `1`. -/
theorem sander_thin_class (m : ℕ)
    (h : ∀ b, 0 < b → Odd b →
      b % 2 ^ (2 * m - 1) = ((2 ^ (2 * m) - 1) / 3) % 2 ^ (2 * m - 1) → ReachesOne b) :
    ∀ b, 0 < b → Odd b → ReachesOne b := by
  intro b _ hodd
  have hb2 : b % 2 = 1 := Nat.odd_iff.mp hodd
  obtain ⟨c, hc⟩ := exists_third m
  have h4 : (4 : ℕ) ^ m = 2 ^ (2 * m) := by rw [pow_mul]; norm_num
  have hD : (4 : ℕ) ^ m = 2 ^ (2 * m - 1) * 2 ^ (2 * m - (2 * m - 1)) := by
    rw [h4, ← pow_add]
    congr 1
    omega
  have hres : (4 ^ m * b + c) % 2 ^ (2 * m - 1) = c % 2 ^ (2 * m - 1) := by
    rw [hD, Nat.mul_assoc, Nat.mul_add_mod]
  have hc' : (2 ^ (2 * m) - 1) / 3 = c := by rw [← h4]; omega
  have hoddx : (4 ^ m * b + c) % 2 = 1 := by
    cases m with
    | zero =>
      have h0 : c = 0 := by rw [pow_zero] at hc; omega
      rw [h0, pow_zero]
      omega
    | succ m =>
      have he : 4 ^ (m + 1) * b = 2 * (2 * (4 ^ m * b)) := by ring
      have hc2 : 3 * c + 1 = 2 * (2 * 4 ^ m) := by rw [hc]; ring
      omega
  have hx := h (4 ^ m * b + c) (by omega) (Nat.odd_iff.mpr hoddx) (by rw [hres, hc'])
  exact (reachesOne_lift m b c hb2 hc).mp hx

/-- Sander's thin class decides the whole conjecture. -/
theorem collatz_of_sander_thin_class (m : ℕ)
    (h : ∀ b, 0 < b → Odd b →
      b % 2 ^ (2 * m - 1) = ((2 ^ (2 * m) - 1) / 3) % 2 ^ (2 * m - 1) → ReachesOne b) :
    ∀ n, 0 < n → ReachesOne n :=
  reachesOne_of_odd (sander_thin_class m h)

/-! ## Odd multiples of three -/

/-- An odd `n` prime to `3` has an odd predecessor divisible by `3`: `3 b + 1 = 2^(k+1) n`
with `3 ∣ b`. -/
theorem exists_pred_multiple_of_three {n : ℕ} (h3 : ¬ 3 ∣ n) :
    ∃ k b, 3 * b + 1 = 2 ^ (k + 1) * n ∧ 3 ∣ b := by
  have h9 : n % 9 = 1 ∨ n % 9 = 2 ∨ n % 9 = 4 ∨ n % 9 = 5 ∨ n % 9 = 7 ∨ n % 9 = 8 := by omega
  rcases h9 with h9 | h9 | h9 | h9 | h9 | h9
  · refine ⟨5, (64 * n - 1) / 3, ?_, by omega⟩
    rw [show (2 : ℕ) ^ (5 + 1) = 64 by norm_num]
    omega
  · refine ⟨4, (32 * n - 1) / 3, ?_, by omega⟩
    rw [show (2 : ℕ) ^ (4 + 1) = 32 by norm_num]
    omega
  · refine ⟨3, (16 * n - 1) / 3, ?_, by omega⟩
    rw [show (2 : ℕ) ^ (3 + 1) = 16 by norm_num]
    omega
  · refine ⟨0, (2 * n - 1) / 3, ?_, by omega⟩
    rw [show (2 : ℕ) ^ (0 + 1) = 2 by norm_num]
    omega
  · refine ⟨1, (4 * n - 1) / 3, ?_, by omega⟩
    rw [show (2 : ℕ) ^ (1 + 1) = 4 by norm_num]
    omega
  · refine ⟨2, (8 * n - 1) / 3, ?_, by omega⟩
    rw [show (2 : ℕ) ^ (2 + 1) = 8 by norm_num]
    omega

/-- **Redero 2026, Corollary 2.2.** If every odd multiple of `3` reaches `1`, then every
positive integer reaches `1`. -/
theorem redero_odd_multiples_of_three (h : ∀ x, Odd x → 3 ∣ x → ReachesOne x) :
    ∀ n, 0 < n → ReachesOne n := by
  apply reachesOne_of_odd
  intro n _ hodd
  by_cases h3 : 3 ∣ n
  · exact h n hodd h3
  obtain ⟨k, b, hb, hb3⟩ := exists_pred_multiple_of_three h3
  have he : 2 ^ (k + 1) * n = 2 * (2 ^ k * n) := by ring
  have hbo : b % 2 = 1 := by omega
  have h2 := two_mul_shortcutStep_of_mod_two_eq_one hbo
  have hs : shortcutStep b = 2 ^ k * n := by omega
  have hit : shortcutStep^[k + 1] b = n := by
    rw [Function.iterate_succ_apply, hs, iterate_two_pow_mul]
  have hr := (reachesOne_iterate_iff (k + 1) b).mpr (h b (Nat.odd_iff.mpr hbo) hb3)
  rwa [hit] at hr

end CollatzConjecture.ThinClassReductions
