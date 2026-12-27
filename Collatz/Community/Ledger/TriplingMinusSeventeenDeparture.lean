import Mathlib
import Collatz.Community.Ledger.TriplingSecondOddRunCutoff
import Collatz.Community.Ledger.TriplingEighteenStepMerge

/-! # The `-17` departure formula for the (3;0,3) upper arm

Discharges the departure hypothesis `hE`-shape of
`TriplingSecondOddRunCutoff.second_oddRun_cutoff` / `paid_exit`:
* `iterate_add_shift`: for `k ≤ e`,
  `zStep^[k] (x + 2^e m) = zStep^[k] x + 3^(zOdd k x) 2^(e-k) m`;
* `departure`: `zStep^[11n+r] (-17 + 2^(11n+r) m) = phaseX r + 3^(7n + phaseA r) m`;
* `departure_nat` / `upper_departure`: for `v + 17 = 2^(11n+r) m` (e.g. `v = 5167 + 7776 j`),
  `shortcutStep^[11n+r] v = x_r + 3^U m` (as integers), and it is positive. -/

namespace CollatzConjecture
namespace TriplingMinusSeventeenDeparture

open Function TriplingSecondOddRunCutoff

/-- Number of odd states among the first `k` states `x, zStep x, …`. -/
def zOdd : ℕ → ℤ → ℕ
  | 0, _ => 0
  | k+1, x => (if x % 2 = 0 then 0 else 1) + zOdd k (zStep x)

theorem zStep_add (x y : ℤ) :
    zStep (x + 2*y) = zStep x + 3^(if x % 2 = 0 then 0 else 1) * y := by
  have hp : (x + 2*y) % 2 = x % 2 := by omega
  unfold zStep
  rw [hp]
  split_ifs <;> simp only [pow_zero, pow_one, one_mul] <;> omega

/-- The general affine shift: `k ≤ e` steps of `zStep` on `x + 2^e m`. -/
theorem iterate_add_shift (k : ℕ) : ∀ (x : ℤ) (e : ℕ) (m : ℤ), k ≤ e →
    zStep^[k] (x + 2^e*m) = zStep^[k] x + 3^(zOdd k x) * 2^(e-k) * m := by
  induction k with
  | zero => intro x e m _; simp [zOdd]
  | succ k ih =>
    intro x e m hk
    obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
    rw [iterate_succ_apply, iterate_succ_apply]
    have h1 : x + 2^(e'+1)*m = x + 2*(2^e'*m) := by ring
    rw [h1, zStep_add,
      show (3:ℤ)^(if x % 2 = 0 then 0 else 1) * (2^e'*m) =
        2^e' * (3^(if x % 2 = 0 then 0 else 1) * m) by ring]
    rw [ih (zStep x) e' _ (by omega)]
    simp only [zOdd, pow_add]
    rw [show e' + 1 - (k+1) = e' - k by omega]
    ring

theorem zOdd_add (a : ℕ) : ∀ (b : ℕ) (x : ℤ),
    zOdd (a + b) x = zOdd a x + zOdd b (zStep^[a] x) := by
  induction a with
  | zero => intro b x; simp [zOdd]
  | succ a ih =>
    intro b x
    rw [show a + 1 + b = (a + b) + 1 by omega]
    simp only [zOdd]
    rw [ih, iterate_succ_apply]
    ring

theorem cycle_iter (n : ℕ) : zStep^[11*n] (-17) = -17 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 11*(n+1) = 11 + 11*n by ring, iterate_add_apply, ih, cycle_closes]

theorem zOdd_lap : zOdd 11 (-17) = 7 := by decide

theorem zOdd_cycle (n : ℕ) : zOdd (11*n) (-17) = 7*n := by
  induction n with
  | zero => simp [zOdd]
  | succ n ih =>
    rw [show 11*(n+1) = 11*n + 11 by ring, zOdd_add, ih, cycle_iter, zOdd_lap]
    ring

theorem zOdd_phase (r : Fin 11) : zOdd r (-17) = phaseA r := by
  fin_cases r <;> decide

/-- **The `-17` departure formula** on the integers. -/
theorem departure (n : ℕ) (r : Fin 11) (m : ℤ) :
    zStep^[11*n + r] (-17 + 2^(11*n + r) * m) = phaseX r + 3^(7*n + phaseA r) * m := by
  rw [iterate_add_shift (11*n + r) (-17) (11*n + r) m le_rfl, Nat.sub_self, pow_zero, mul_one,
    zOdd_add, zOdd_cycle, cycle_iter, zOdd_phase, Nat.add_comm (11*n) r, iterate_add_apply,
    cycle_iter, phaseX_iterate]

theorem cast_step (x : ℕ) : ((shortcutStep x : ℕ) : ℤ) = zStep x := by
  rw [TriplingEighteenStepMerge.sstep]
  unfold zStep
  split_ifs <;> omega

theorem cast_iter (k : ℕ) : ∀ x : ℕ, ((shortcutStep^[k] x : ℕ) : ℤ) = zStep^[k] (x : ℤ) := by
  induction k with
  | zero => intro x; simp
  | succ k ih =>
    intro x
    rw [iterate_succ_apply, iterate_succ_apply, ih, cast_step]

theorem step_pos {x : ℕ} (hx : 0 < x) : 0 < shortcutStep x := by
  rw [TriplingEighteenStepMerge.sstep]
  split_ifs <;> omega

theorem iter_pos (k : ℕ) : ∀ x : ℕ, 0 < x → 0 < shortcutStep^[k] x := by
  induction k with
  | zero => intro x hx; simpa using hx
  | succ k ih =>
    intro x hx
    rw [iterate_succ_apply]
    exact ih _ (step_pos hx)

/-- **Natural-number departure.** If `v + 17 = 2^(11n+r) m` then
`shortcutStep^[11n+r] v = x_r + 3^(7n + a_r) m` as integers. -/
theorem departure_nat (n : ℕ) (r : Fin 11) {v m : ℕ} (hv : v + 17 = 2^(11*n + r) * m) :
    ((shortcutStep^[11*n + r] v : ℕ) : ℤ) = phaseX r + 3^(7*n + phaseA r) * m := by
  rw [cast_iter]
  have hvz : (v : ℤ) = -17 + 2^(11*n + r) * (m : ℤ) := by
    have h := congrArg (fun z : ℕ => (z : ℤ)) hv
    push_cast at h
    linarith
  rw [hvz, departure]

/-- **The actual (3;0,3) height-four upper arm**: `v = 5167 + 7776 j`, `v + 17 = 2^e m`
with `e = 11n + r`. The first upper departure is `D = x_r + 3^U m > 0`. -/
theorem upper_departure (n j : ℕ) (r : Fin 11) {m : ℕ}
    (hv : 5167 + 7776*j + 17 = 2^(11*n + r) * m) :
    0 < shortcutStep^[11*n + r] (5167 + 7776*j) ∧
    ((shortcutStep^[11*n + r] (5167 + 7776*j) : ℕ) : ℤ) = phaseX r + 3^(7*n + phaseA r) * m :=
  ⟨iter_pos _ _ (by omega), departure_nat n r hv⟩

#print axioms iterate_add_shift
#print axioms departure
#print axioms departure_nat
#print axioms upper_departure
end TriplingMinusSeventeenDeparture
end CollatzConjecture
