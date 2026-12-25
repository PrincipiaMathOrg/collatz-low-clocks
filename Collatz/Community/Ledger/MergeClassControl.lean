import Mathlib

/-!
# Control for the merging theorem: no residue class merges in 3x+d across a gap prime to p ∣ d

For `d` odd let `step d` be the shortcut map of `3x + d`. In the case `d = 1` whole residue classes of
adjacent starts merge (`AdjacentMergeFraction.merge_fraction`). Here: if a prime `p ≠ 3` divides `d`
but not the gap `u`, then for no `k, r` do the two pairs `(r, r + u)` and `(r + 2^k, r + 2^k + u)` both
agree at time `k` (`no_class_merges`). In particular no class of adjacent starts merges for `3x + 5`
(`five_no_class_merges`). So any proof that adjacent `3x + 1` starts merge by residue classes has to
use the value of `d`. Single coincidences between two orbits are not excluded.

This is the exact form of the 3x+5 control in the note n-97c83adc70.
-/

namespace CollatzConjecture.MergeClassControl

def step (d x : ℕ) : ℕ := if Even x then x / 2 else (3 * x + d) / 2

theorem iterate_formula (d : ℕ) (hd : Odd d) (k : ℕ) : ∀ r, ∃ a C : ℕ, ∀ n,
    2 ^ k * (step d)^[k] (2 ^ k * n + r) = 3 ^ a * (2 ^ k * n + r) + d * C := by
  induction k with
  | zero => exact fun r => ⟨0, 0, fun n => by simp⟩
  | succ k ih =>
    intro r
    obtain ⟨a, C, h⟩ := ih (step d r)
    rcases Nat.even_or_odd r with e | e
    · refine ⟨a, 2 * C, fun n => ?_⟩
      have e' : Even (2 ^ (k + 1) * n + r) := by
        rw [pow_succ]; exact (((even_two.mul_left _).mul_right n)).add e
      obtain ⟨m, rfl⟩ := e
      have s : step d (m + m) = m := by simp only [step, if_pos (Even.add_self m)]; omega
      have s' : step d (2 ^ (k + 1) * n + (m + m)) = 2 ^ k * n + m := by
        simp only [step, if_pos e']
        rw [show 2 ^ (k + 1) * n + (m + m) = 2 * (2 ^ k * n + m) by ring,
          Nat.mul_div_cancel_left _ two_pos]
      have := h n
      rw [s] at this
      rw [Function.iterate_succ_apply, s', pow_succ, mul_comm (2 ^ k) 2, mul_assoc, this]
      ring
    · refine ⟨a + 1, 3 ^ a + 2 * C, fun n => ?_⟩
      have e' : ¬ Even (2 ^ (k + 1) * n + r) := by
        rw [Nat.not_even_iff_odd, pow_succ]; exact (((even_two.mul_left _).mul_right n)).add_odd e
      obtain ⟨m, hm⟩ : Even (3 * r + d) := ((by decide : Odd 3).mul e).add_odd hd
      have s : step d r = m := by
        simp only [step, if_neg (Nat.not_even_iff_odd.mpr e)]; omega
      have s' : step d (2 ^ (k + 1) * n + r) = 2 ^ k * (3 * n) + m := by
        simp only [step, if_neg e']
        rw [show 3 * (2 ^ (k + 1) * n + r) + d = 2 ^ (k + 1) * (3 * n) + (3 * r + d) by ring, hm,
          show 2 ^ (k + 1) * (3 * n) + (m + m) = 2 * (2 ^ k * (3 * n) + m) by ring,
          Nat.mul_div_cancel_left _ two_pos]
      have := h (3 * n)
      rw [s] at this
      rw [Function.iterate_succ_apply, s', pow_succ, mul_comm (2 ^ k) 2, mul_assoc, this]
      calc 2 * (3 ^ a * (2 ^ k * (3 * n) + m) + d * C)
          = 3 ^ a * (2 * 2 ^ k * (3 * n) + (m + m)) + d * (2 * C) := by ring
        _ = _ := by rw [← hm]; ring

theorem no_class_merges {d p u : ℕ} (hd : Odd d) (hp : p.Prime) (h3 : p ≠ 3) (hpd : p ∣ d)
    (hu : ¬ p ∣ u) (k r : ℕ) :
    ¬ ((step d)^[k] r = (step d)^[k] (r + u) ∧
      (step d)^[k] (r + 2 ^ k) = (step d)^[k] (r + 2 ^ k + u)) := by
  rintro ⟨h0, h1⟩
  obtain ⟨a, C, ha⟩ := iterate_formula d hd k r
  obtain ⟨b, C', hb⟩ := iterate_formula d hd k (r + u)
  have a0 := ha 0
  have b0 := hb 0
  have a1 := ha 1
  have b1 := hb 1
  simp only [mul_zero, zero_add, mul_one] at a0 b0 a1 b1
  rw [show 2 ^ k + r = r + 2 ^ k by ring] at a1
  rw [show 2 ^ k + (r + u) = r + 2 ^ k + u by ring] at b1
  rw [h0] at a0
  rw [h1] at a1
  have e0 := a0.symm.trans b0
  have e1 := a1.symm.trans b1
  have ab : 3 ^ a = 3 ^ b := by
    have : 3 ^ a * 2 ^ k = 3 ^ b * 2 ^ k := by
      have x1 : 3 ^ a * (r + 2 ^ k) = 3 ^ a * r + 3 ^ a * 2 ^ k := by ring
      have x2 : 3 ^ b * (r + 2 ^ k + u) = 3 ^ b * (r + u) + 3 ^ b * 2 ^ k := by ring
      omega
    exact Nat.eq_of_mul_eq_mul_right (by positivity) this
  rw [ab, mul_add] at e0
  have e : d * C = 3 ^ b * u + d * C' := by omega
  have dv : p ∣ 3 ^ b * u := (Nat.dvd_add_left (hpd.mul_right C')).mp (e ▸ hpd.mul_right C)
  rcases hp.dvd_mul.mp dv with h | h
  · exact h3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (hp.dvd_of_dvd_pow h))
  · exact hu h

theorem five_no_class_merges (k r : ℕ) :
    ¬ ((step 5)^[k] r = (step 5)^[k] (r + 1) ∧
      (step 5)^[k] (r + 2 ^ k) = (step 5)^[k] (r + 2 ^ k + 1)) :=
  no_class_merges (p := 5) (by decide) (by norm_num) (by norm_num) dvd_rfl (by norm_num) k r

end CollatzConjecture.MergeClassControl
