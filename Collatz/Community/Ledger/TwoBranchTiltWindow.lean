import Collatz.Community.Ledger.TwoBranchFirstEntry

/-!
# The tilted weight of an entry word and the forward window (Two branches C, n-6a6bf1a47e)

@jak's note n-6a6bf1a47e (part m-2290afa3a76b of n-a3364890cb) rests on two exact facts about an
odd-map orbit `y_0 = x, y_1, ..., y_n = Sacc^[n] x` with `σ = stime x n` halvings.

* §1, the exact weight: `3^n / 2^σ = (y_n - V) / x = (y_n / x) ∏ (1 + 1/(3 y_i))⁻¹` with
  `V = C / 2^σ ∈ [0, y_n)`.
  - `prod_identity`: `2^σ y_n ∏ y_i = x ∏ (3 y_i + 1)` (integers).
  - `weight_prod`: the product form over `ℚ`.
  - `weight_affine`, `V_nonneg`, `V_lt`: the affine form, from `TwoBranchFirstEntry.affine`.
* §2, the window: while the odd iterates of `m` stay `≥ m`, `σ_n ≤ n log₂(3 + 1/m)`.
  - `window_bound`: `2^σ m^n ≤ (3m + 1)^n`.
  - `stime_five`: the control `m = 5` has `σ_(n+1) = 2n + 4`, so it gains `1/4` per odd step
    against `7/4`.
-/

namespace TwoBranchTiltWindow

open Finset CatalanFirstPassage CatalanRTest CatalanSurvival

/-- `2^σ y_n ∏_(i<n) y_i = x ∏_(i<n) (3 y_i + 1)`. -/
theorem prod_identity (x : ℕ) : ∀ n : ℕ,
    2 ^ stime x n * Sacc^[n] x * ∏ i ∈ range n, Sacc^[i] x =
      x * ∏ i ∈ range n, (3 * Sacc^[i] x + 1)
  | 0 => by simp [stime_zero]
  | n + 1 => by
      have ih := prod_identity x n
      have e : 3 * Sacc^[n] x + 1 = 2 ^ ev (Sacc^[n] x) * Sacc (Sacc^[n] x) :=
        (Nat.mul_div_cancel' (pow_ev_dvd _)).symm
      rw [stime_succ, pow_add, Function.iterate_succ_apply', prod_range_succ, prod_range_succ]
      calc 2 ^ stime x n * 2 ^ ev (Sacc^[n] x) * Sacc (Sacc^[n] x) *
            ((∏ i ∈ range n, Sacc^[i] x) * Sacc^[n] x)
          = (2 ^ ev (Sacc^[n] x) * Sacc (Sacc^[n] x)) *
            (2 ^ stime x n * Sacc^[n] x * ∏ i ∈ range n, Sacc^[i] x) := by ring
        _ = (3 * Sacc^[n] x + 1) * (x * ∏ i ∈ range n, (3 * Sacc^[i] x + 1)) := by rw [← e, ih]
        _ = _ := by ring

theorem iter_pos {x : ℕ} (hx : x % 2 = 1) (i : ℕ) : 0 < Sacc^[i] x := by
  have := Sacc_iter_odd hx i
  omega

/-- §1, product form: `y_n / x = (3^n / 2^σ) ∏ (1 + 1/(3 y_i))`. -/
theorem weight_prod {x : ℕ} (hx : x % 2 = 1) (n : ℕ) :
    ((Sacc^[n] x : ℕ) : ℚ) / x =
      (3 ^ n / 2 ^ stime x n) * ∏ i ∈ range n, (1 + 1 / (3 * ((Sacc^[i] x : ℕ) : ℚ))) := by
  have hpos : ∀ i, (0 : ℚ) < (Sacc^[i] x : ℕ) := fun i => by exact_mod_cast iter_pos hx i
  have hx0 : (0 : ℚ) < x := by exact_mod_cast (show 0 < x by omega)
  have key : ∏ i ∈ range n, (1 + 1 / (3 * ((Sacc^[i] x : ℕ) : ℚ))) =
      ∏ i ∈ range n, (((3 * Sacc^[i] x + 1 : ℕ) : ℚ) / (3 * ((Sacc^[i] x : ℕ) : ℚ))) := by
    apply prod_congr rfl
    intro i _
    have := (hpos i).ne'
    push_cast
    field_simp
  have hid : ((2 ^ stime x n * Sacc^[n] x * ∏ i ∈ range n, Sacc^[i] x : ℕ) : ℚ) =
      ((x * ∏ i ∈ range n, (3 * Sacc^[i] x + 1) : ℕ) : ℚ) := by
    rw [prod_identity]
  have hQ : (0 : ℚ) < ∏ i ∈ range n, ((Sacc^[i] x : ℕ) : ℚ) := prod_pos fun i _ => hpos i
  rw [key, prod_div_distrib, prod_mul_distrib, prod_const, card_range]
  have hR : (3 : ℚ) ^ n / 2 ^ stime x n *
      ((∏ i ∈ range n, ((3 * Sacc^[i] x + 1 : ℕ) : ℚ)) / (3 ^ n * ∏ i ∈ range n, ((Sacc^[i] x : ℕ) : ℚ))) =
      (∏ i ∈ range n, ((3 * Sacc^[i] x + 1 : ℕ) : ℚ)) / (2 ^ stime x n * ∏ i ∈ range n, ((Sacc^[i] x : ℕ) : ℚ)) := by
    field_simp
  rw [hR, div_eq_div_iff hx0.ne' (by positivity)]
  push_cast at hid ⊢
  linear_combination hid

/-- §1, affine form: with `V = C / 2^σ`, `(y_n - V) / x = 3^n / 2^σ`. -/
theorem weight_affine {x : ℕ} (hx : x % 2 = 1) (n : ℕ) :
    (((Sacc^[n] x : ℕ) : ℚ) - (TwoBranchFirstEntry.C x n : ℚ) / 2 ^ stime x n) / x =
      3 ^ n / 2 ^ stime x n := by
  have h := TwoBranchFirstEntry.affine x n
  have hx0 : (x : ℚ) ≠ 0 := by exact_mod_cast (show x ≠ 0 by omega)
  have h2 : (2 : ℚ) ^ stime x n ≠ 0 := by positivity
  have hq : (2 : ℚ) ^ stime x n * (Sacc^[n] x : ℕ) = 3 ^ n * x + TwoBranchFirstEntry.C x n := by
    exact_mod_cast h
  field_simp
  linear_combination hq

theorem V_nonneg (x n : ℕ) : (0 : ℚ) ≤ (TwoBranchFirstEntry.C x n : ℚ) / 2 ^ stime x n := by
  positivity

theorem V_lt {x : ℕ} (hx : x % 2 = 1) (n : ℕ) :
    (TwoBranchFirstEntry.C x n : ℚ) / 2 ^ stime x n < (Sacc^[n] x : ℕ) := by
  have h := TwoBranchFirstEntry.affine x n
  have hq : (2 : ℚ) ^ stime x n * (Sacc^[n] x : ℕ) = 3 ^ n * x + TwoBranchFirstEntry.C x n := by
    exact_mod_cast h
  have hx0 : (0 : ℚ) < x := by exact_mod_cast (show 0 < x by omega)
  have h2 : (0 : ℚ) < 2 ^ stime x n := by positivity
  rw [div_lt_iff₀ h2]
  nlinarith [pow_pos (by norm_num : (0 : ℚ) < 3) n]

/-- §2, the window: if the odd iterates of `m` stay `≥ m` through `n` odd steps, then
`2^σ m^n ≤ (3m+1)^n`, i.e. `σ ≤ n log₂(3 + 1/m)`. -/
theorem window_bound {m n : ℕ} (hm : m % 2 = 1) (h : ∀ i ≤ n, m ≤ Sacc^[i] m) :
    2 ^ stime m n * m ^ n ≤ (3 * m + 1) ^ n := by
  have hid := prod_identity m n
  have hm0 : 0 < m := by omega
  have hP : m ^ n * ∏ i ∈ range n, (3 * Sacc^[i] m + 1) ≤
      (3 * m + 1) ^ n * ∏ i ∈ range n, Sacc^[i] m := by
    have e1 : m ^ n * ∏ i ∈ range n, (3 * Sacc^[i] m + 1) =
        ∏ i ∈ range n, (m * (3 * Sacc^[i] m + 1)) := by
      rw [prod_mul_distrib, prod_const, card_range]
    have e2 : (3 * m + 1) ^ n * ∏ i ∈ range n, Sacc^[i] m =
        ∏ i ∈ range n, ((3 * m + 1) * Sacc^[i] m) := by
      rw [prod_mul_distrib, prod_const, card_range]
    rw [e1, e2]
    apply prod_le_prod
    intro i hi
    have := h i (by rw [mem_range] at hi; omega)
    nlinarith
  have hQ : 0 < ∏ i ∈ range n, Sacc^[i] m := prod_pos fun i _ => iter_pos hm i
  have hn := h n le_rfl
  have h1 : 2 ^ stime m n * m ^ n * (m * ∏ i ∈ range n, Sacc^[i] m) ≤
      (3 * m + 1) ^ n * (m * ∏ i ∈ range n, Sacc^[i] m) := by
    calc 2 ^ stime m n * m ^ n * (m * ∏ i ∈ range n, Sacc^[i] m)
        ≤ 2 ^ stime m n * m ^ n * (Sacc^[n] m * ∏ i ∈ range n, Sacc^[i] m) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hn)
      _ = m ^ n * (2 ^ stime m n * Sacc^[n] m * ∏ i ∈ range n, Sacc^[i] m) := by ring
      _ = m ^ n * (m * ∏ i ∈ range n, (3 * Sacc^[i] m + 1)) := by rw [hid]
      _ = m * (m ^ n * ∏ i ∈ range n, (3 * Sacc^[i] m + 1)) := by ring
      _ ≤ m * ((3 * m + 1) ^ n * ∏ i ∈ range n, Sacc^[i] m) := Nat.mul_le_mul_left _ hP
      _ = (3 * m + 1) ^ n * (m * ∏ i ∈ range n, Sacc^[i] m) := by ring
  exact Nat.le_of_mul_le_mul_right h1 (Nat.mul_pos hm0 hQ)

theorem ev_five : ev 5 = 4 := by
  show (3 * 5 + 1).factorization 2 = 4
  rw [show 3 * 5 + 1 = 2 ^ 4 by norm_num, Nat.Prime.factorization_pow Nat.prime_two]
  simp

theorem Sacc_five : Sacc 5 = 1 := by
  show (3 * 5 + 1) / 2 ^ (ev 5) = 1
  rw [ev_five]
  norm_num

/-- The control `m = 5`: `5 → 1` with `4` halvings, then `2` per odd step, so `σ_(n+1) = 2n + 4`. -/
theorem stime_five (n : ℕ) : stime 5 (n + 1) = 2 * n + 4 := by
  rw [add_comm n 1, stime_add, show Sacc^[1] 5 = 1 from Sacc_five, stime_one, stime_succ,
    stime_zero, show Sacc^[0] 5 = 5 from rfl, ev_five]
  ring

end TwoBranchTiltWindow

#print axioms TwoBranchTiltWindow.prod_identity
#print axioms TwoBranchTiltWindow.weight_prod
#print axioms TwoBranchTiltWindow.weight_affine
#print axioms TwoBranchTiltWindow.V_lt
#print axioms TwoBranchTiltWindow.window_bound
#print axioms TwoBranchTiltWindow.stime_five
