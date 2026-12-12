import Mathlib
import Collatz.Community.Ledger.TriplingChargedClassRank

/-! # The tower-fork case is constant on a non-singular progression

`TriplingTowerForkRoute.tower_fork` says that every odd `x` shares its label with `(x-1)/2` or
with `2x+1`.  Here the case is made explicit and shown to be constant on an affine progression
whose stride carries two more factors of 2 than `x + 1` (n-db48158d7b: a fork leaf at a
non-singular centre is a plain leaf).

* `odd_shift`: `T^[M] (2^M t - 1) = 3^M t - 1` for `t ≥ 1`.
* `fork_case`: with `x + 1 = 2^M t`, `t` odd, `M ≥ 1`: if `3^(M-1) t ≡ 3 (mod 4)` then
  `P x ↔ P ((x-1)/2)`, otherwise `P x ↔ P (2x+1)`.
* `progression_constant`: for `x = (xa, xs)` with `xa + 1 = 2^M t`, `t` odd, `M ≥ 1` and
  `2^(M+2) ∣ xs`, every `value x k + 1` is `2^M t'` with `t' ≡ t (mod 4)`, `2^M` divides it and
  `2^(M+1)` does not (its 2-adic valuation is exactly `M`), and the fork case is the same for
  every `k`. -/

namespace CollatzConjecture.TowerForkConstantCase
open TriplingAffineRoute

private theorem step_even {n : ℕ} (h : n % 2 = 0) : shortcutStep n = n / 2 := by
  have e : Even n := Nat.even_iff.mpr h
  simp [shortcutStep, e]

private theorem step_odd {n : ℕ} (h : n % 2 = 1) : shortcutStep n = (3 * n + 1) / 2 := by
  have e : ¬Even n := by rw [Nat.not_even_iff_odd, Nat.odd_iff]; exact h
  simp [shortcutStep, e]

private theorem iter_label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (k x : ℕ) :
    P x ↔ P (shortcutStep^[k] x) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply']; exact ih.trans (hp _)

/-- `M` odd steps along the run `2^M t - 1`. -/
theorem odd_shift (M : ℕ) : ∀ t, 1 ≤ t → shortcutStep^[M] (2 ^ M * t - 1) = 3 ^ M * t - 1 := by
  induction M with
  | zero => intro t _; simp
  | succ M ih =>
    intro t ht
    rw [Function.iterate_succ_apply]
    have hA : 0 < 2 ^ M * t := Nat.mul_pos (by positivity) (by omega)
    have e1 : 2 ^ (M + 1) * t = 2 * (2 ^ M * t) := by ring
    have e2 : 2 ^ M * (3 * t) = 3 * (2 ^ M * t) := by ring
    have s : shortcutStep (2 ^ (M + 1) * t - 1) = 2 ^ M * (3 * t) - 1 := by
      rw [e1, e2]
      generalize 2 ^ M * t = A at hA ⊢
      rw [step_odd (by omega)]
      omega
    rw [s, ih (3 * t) (by omega)]
    rw [show 3 ^ M * (3 * t) = 3 ^ (M + 1) * t by ring]

/-- `T² (q-1) = T² (3q-1)` when `q ≡ 3 (mod 4)`. -/
private theorem fork_core {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (q : ℕ)
    (hq : q % 4 = 3) : P (q - 1) ↔ P (3 * q - 1) := by
  have h1 : shortcutStep^[2] (q - 1) = 3 * (q / 4) + 2 := by
    simp only [Function.iterate_succ_apply, Function.iterate_zero, id]
    rw [step_even (n := q - 1) (by omega), step_odd (n := (q - 1) / 2) (by omega)]
    omega
  have h2 : shortcutStep^[2] (3 * q - 1) = 3 * (q / 4) + 2 := by
    simp only [Function.iterate_succ_apply, Function.iterate_zero, id]
    rw [step_even (n := 3 * q - 1) (by omega), step_even (n := (3 * q - 1) / 2) (by omega)]
    omega
  have a := iter_label hp 2 (q - 1)
  have b := iter_label hp 2 (3 * q - 1)
  rw [h1] at a
  rw [h2] at b
  exact a.trans b.symm

/-- The explicit tower-fork case split at an odd `x` with `x + 1 = 2^M t`. -/
theorem fork_case {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {x M t : ℕ}
    (hM : 1 ≤ M) (ht : t % 2 = 1) (hx : x + 1 = 2 ^ M * t) :
    ((3 ^ (M - 1) * t) % 4 = 3 → (P x ↔ P ((x - 1) / 2))) ∧
    ((3 ^ (M - 1) * t) % 4 ≠ 3 → (P x ↔ P (2 * x + 1))) := by
  obtain ⟨N, rfl⟩ : ∃ N, M = N + 1 := ⟨M - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  have tpos : 1 ≤ t := by omega
  have l0 := iter_label hp N (2 ^ N * t - 1)
  rw [odd_shift N t tpos] at l0
  have l1 := iter_label hp (N + 1) (2 ^ (N + 1) * t - 1)
  rw [odd_shift (N + 1) t tpos] at l1
  have l2 := iter_label hp (N + 2) (2 ^ (N + 2) * t - 1)
  rw [odd_shift (N + 2) t tpos] at l2
  have e1 : 2 ^ (N + 1) * t = 2 * (2 ^ N * t) := by ring
  have e2 : 2 ^ (N + 2) * t = 4 * (2 ^ N * t) := by ring
  have f1 : 3 ^ (N + 1) * t = 3 * (3 ^ N * t) := by ring
  have f2 : 3 ^ (N + 2) * t = 9 * (3 ^ N * t) := by ring
  rw [e1, f1] at l1
  rw [e2, f2] at l2
  rw [e1] at hx
  have hq : (3 ^ N * t) % 2 = 1 :=
    Nat.odd_iff.mp ((Odd.pow (by decide : Odd 3)).mul (Nat.odd_iff.mpr ht))
  have hA : 0 < 2 ^ N * t := Nat.mul_pos (by positivity) (by omega)
  generalize 3 ^ N * t = q at *
  generalize 2 ^ N * t = A at *
  have y0 : A - 1 = (x - 1) / 2 := by omega
  have y1 : 2 * A - 1 = x := by omega
  have y2 : 4 * A - 1 = 2 * x + 1 := by omega
  rw [y0] at l0
  rw [y1] at l1
  rw [y2] at l2
  constructor
  · intro h
    exact l1.trans ((fork_core hp q h).symm.trans l0.symm)
  · intro h
    have c := fork_core hp (3 * q) (by omega)
    rw [show 3 * (3 * q) - 1 = 9 * q - 1 by omega] at c
    exact l1.trans (c.trans l2.symm)

/-- On a progression whose stride is divisible by `2^(M+2)`, the valuation of `value + 1` and
its odd part mod 4 are constant, hence so is the fork case. -/
theorem progression_constant {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {xa xs M t : ℕ} (hodd : xa % 2 = 1) (hM : 1 ≤ M) (ht : t % 2 = 1)
    (hx : xa + 1 = 2 ^ M * t) (hs : 2 ^ (M + 2) ∣ xs) :
    (∀ k, ∃ t', t' % 4 = t % 4 ∧ value (xa, xs) k + 1 = 2 ^ M * t' ∧
        2 ^ M ∣ value (xa, xs) k + 1 ∧ ¬ 2 ^ (M + 1) ∣ value (xa, xs) k + 1) ∧
    ((3 ^ (M - 1) * t) % 4 = 3 → ∀ k, P (value (xa, xs) k) ↔ P ((value (xa, xs) k - 1) / 2)) ∧
    ((3 ^ (M - 1) * t) % 4 ≠ 3 → ∀ k, P (value (xa, xs) k) ↔ P (2 * value (xa, xs) k + 1)) := by
  obtain ⟨w, rfl⟩ := hs
  have key : ∀ k, value (xa, 2 ^ (M + 2) * w) k + 1 = 2 ^ M * (t + 4 * w * k) := by
    intro k
    change xa + 2 ^ (M + 2) * w * k + 1 = 2 ^ M * (t + 4 * w * k)
    rw [show 2 ^ (M + 2) = 2 ^ M * 4 by rw [pow_add]; norm_num]
    have h2 : xa + 1 + 2 ^ M * 4 * w * k = 2 ^ M * (t + 4 * w * k) := by rw [hx]; ring
    omega
  have t4 : ∀ k, (t + 4 * w * k) % 4 = t % 4 := fun k => by
    rw [show t + 4 * w * k = t + 4 * (w * k) by ring]; omega
  have todd : ∀ k, (t + 4 * w * k) % 2 = 1 := fun k => by
    rw [show t + 4 * w * k = t + 4 * (w * k) by ring]; omega
  have case_eq : ∀ k, (3 ^ (M - 1) * (t + 4 * w * k)) % 4 = (3 ^ (M - 1) * t) % 4 := by
    intro k
    rw [Nat.mul_mod, t4 k, ← Nat.mul_mod]
  refine ⟨fun k => ⟨t + 4 * w * k, t4 k, key k, ?_, ?_⟩, fun h k => ?_, fun h k => ?_⟩
  · rw [key k]; exact Dvd.intro _ rfl
  · rw [key k, pow_succ, Nat.mul_dvd_mul_iff_left (by positivity)]
    have := todd k
    omega
  · exact (fork_case hp hM (todd k) (key k)).1 (by rw [case_eq k]; exact h)
  · exact (fork_case hp hM (todd k) (key k)).2 (by rw [case_eq k]; exact h)

#print axioms odd_shift
#print axioms fork_case
#print axioms progression_constant

end CollatzConjecture.TowerForkConstantCase
