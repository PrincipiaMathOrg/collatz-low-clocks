import Collatz.Community.Ledger.CrandallHarmonicCycle

/-!
# No element of a positive shortcut Collatz cycle is divisible by 3

If `x > 0`, `k ≥ 1` and `T^[k] x = x`, then `3 ∤ T^[j] x` for every `j`. Hence every odd
cycle element is `1` or `5` mod `6` (the bonus of part lean-e49e97dad1de).

Proof: an odd step gives `2 T y = 3y + 1`, which is not divisible by 3, so a multiple of 3 can
only be reached by an even step from its double, also a multiple of 3. Going back around the
cycle, every element would be a multiple of 3, every step even, and then `T^[k] x ≤ x/2 < x`.
-/

namespace CollatzConjecture.CycleNoThree

open Finset CollatzConjecture.CrandallHarmonicCycle

theorem back {y : ℕ} (h : 3 ∣ shortcutStep y) : 3 ∣ y ∧ y % 2 = 0 := by
  unfold shortcutStep at h
  split_ifs at h with ho
  · exfalso; omega
  · omega

theorem back_iter {x i : ℕ} (d : ℕ) (h : 3 ∣ shortcutStep^[i + d] x) : 3 ∣ shortcutStep^[i] x := by
  induction d with
  | zero => simpa using h
  | succ d ih =>
    apply ih
    have : shortcutStep^[i + (d + 1)] x = shortcutStep (shortcutStep^[i + d] x) := by
      rw [← Nat.add_assoc, Function.iterate_succ_apply']
    rw [this] at h
    exact (back h).1

theorem periodic {x k : ℕ} (hc : shortcutStep^[k] x = x) (t i : ℕ) :
    shortcutStep^[i + k * t] x = shortcutStep^[i] x := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [show i + k * (t + 1) = (i + k * t) + k by ring, Function.iterate_add_apply, hc, ih]

theorem not_three_dvd {x k : ℕ} (hx : 0 < x) (hk : 0 < k) (hc : shortcutStep^[k] x = x) (j : ℕ) :
    ¬ 3 ∣ shortcutStep^[j] x := by
  intro hj
  have hall : ∀ i, 3 ∣ shortcutStep^[i] x := by
    intro i
    -- descend from position `j + k * i ≥ i`, which carries the value of position `j`
    have hge : i ≤ j + k * i := by nlinarith
    have hv : shortcutStep^[j + k * i] x = shortcutStep^[j] x := periodic hc i j
    have h' : 3 ∣ shortcutStep^[i + (j + k * i - i)] x := by
      rw [show i + (j + k * i - i) = j + k * i by omega, hv]; exact hj
    exact back_iter _ h'
  have heven : ∀ i, shortcutStep^[i] x % 2 = 0 := by
    intro i
    have h := hall (i + 1)
    rw [Function.iterate_succ_apply'] at h
    exact (back h).2
  have hdec : ∀ i, shortcutStep^[i + 1] x = shortcutStep^[i] x / 2 := by
    intro i
    rw [Function.iterate_succ_apply']
    have := heven i
    generalize shortcutStep^[i] x = y at this ⊢
    unfold shortcutStep
    rw [if_neg (by omega)]
  have hmono : ∀ i, shortcutStep^[i + 1] x ≤ shortcutStep^[1] x := by
    intro i
    induction i with
    | zero => simp
    | succ i ih => rw [hdec (i + 1)]; exact le_trans (Nat.div_le_self _ _) ih
  have h1 : shortcutStep^[1] x < x := by
    rw [show (1 : ℕ) = 0 + 1 from rfl, hdec 0]; simp; omega
  have := hmono (k - 1)
  rw [show k - 1 + 1 = k by omega, hc] at this
  omega

/-- Every odd element of a positive shortcut cycle is `1` or `5` mod `6`. -/
theorem odd_mod_six {x k n : ℕ} (hx : 0 < x) (hk : 0 < k) (hc : shortcutStep^[k] x = x)
    (hn : n ∈ oddSet x k) : n % 6 = 1 ∨ n % 6 = 5 := by
  unfold oddSet at hn
  obtain ⟨j, hj, rfl⟩ := mem_image.mp hn
  have ho := (mem_filter.mp hj).2
  have h3 := not_three_dvd hx hk hc j
  omega

/-- Non-vacuity: the trivial cycle's odd element `1` is `1 mod 6`. -/
example : (1 : ℕ) ∈ oddSet 1 2 := by decide

end CollatzConjecture.CycleNoThree
