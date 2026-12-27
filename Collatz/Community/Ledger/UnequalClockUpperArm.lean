import Mathlib
import Collatz.Community.Ledger.UnequalClockRigidity

/-!
# Upper arm of the unbounded halving family (n-4ee0ace044 §1) and the small-start exclusion

With `v = 2^h w`, `v ≡ 2 (mod 3)` and `2^r ∣ X = 3^(h+2) w - 1`, the upper arm from
`9B - 1 = (16v-5)/3` runs `(16v-5)/3 → 8v-2 → 4v-1 = 2^(h+2) w - 1 → … (h+2 odds) … → X`,
then `r` halvings, so `T^[h+4+r] ((16v-5)/3) = X / 2^r` (`upper_arm`).
Combined with `UnequalClockRigidity.rigidity`, any grid start that meets the upper arm by
clock `≤ r` has `x + 1 ≥ 2^(h+1) w = 2v` (`meeting_ge`), so no start `0 < x ≤ B < v`
meets it.
-/

namespace CollatzConjecture.UnequalClockUpperArm

open CollatzConjecture.UnequalClockRigidity

theorem odd_chain (n : ℕ) : ∀ m : ℕ, 0 < m → T^[n] (2 ^ n * m - 1) = 3 ^ n * m - 1 := by
  induction n with
  | zero => intro m _; simp
  | succ n ih =>
    intro m hm
    rw [Function.iterate_succ_apply]
    have hP : 1 ≤ 2 ^ n * m := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have e1 : 2 ^ (n + 1) * m = 2 * (2 ^ n * m) := by ring
    have e2 : 2 ^ n * (3 * m) = 3 * (2 ^ n * m) := by ring
    have hT : T (2 ^ (n + 1) * m - 1) = 2 ^ n * (3 * m) - 1 := by
      rw [e1, e2]; unfold T; split_ifs <;> omega
    rw [hT, ih (3 * m) (by omega)]
    congr 1; ring

theorem halve (l : ℕ) : ∀ y : ℕ, T^[l] (2 ^ l * y) = y := by
  induction l with
  | zero => intro y; simp
  | succ l ih =>
    intro y
    rw [Function.iterate_succ_apply]
    have hT : T (2 ^ (l + 1) * y) = 2 ^ l * y := by
      have e1 : 2 ^ (l + 1) * y = 2 * (2 ^ l * y) := by ring
      rw [e1]; unfold T; split_ifs <;> omega
    rw [hT, ih]

/-- **Upper arm.** `T^[h+4+r] ((16v-5)/3) = (3^(h+2) w - 1) / 2^r` for `v = 2^h w`. -/
theorem upper_arm {h w r : ℕ} (hw : 0 < w) (h3 : 2 ^ h * w % 3 = 2)
    (hd : 2 ^ r ∣ 3 ^ (h + 2) * w - 1) :
    T^[h + 4 + r] ((16 * (2 ^ h * w) - 5) / 3) = (3 ^ (h + 2) * w - 1) / 2 ^ r := by
  obtain ⟨q, hq⟩ := hd
  have hv : 1 ≤ 2 ^ h * w := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have e1 : T ((16 * (2 ^ h * w) - 5) / 3) = 8 * (2 ^ h * w) - 2 := by
    unfold T; split_ifs <;> omega
  have e4 : 2 ^ (h + 2) * w = 4 * (2 ^ h * w) := by ring
  have e2 : T (8 * (2 ^ h * w) - 2) = 2 ^ (h + 2) * w - 1 := by
    rw [e4]; unfold T; split_ifs <;> omega
  have hsplit : h + 4 + r = r + ((h + 2) + 2) := by omega
  have s2 : T^[2] ((16 * (2 ^ h * w) - 5) / 3) = 2 ^ (h + 2) * w - 1 := by
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_zero_apply,
      e1, e2]
  rw [hsplit, Function.iterate_add_apply (m := r), Function.iterate_add_apply (m := h + 2) (n := 2), s2,
    odd_chain (h + 2) w hw, hq, halve, Nat.mul_div_cancel_left _ (by positivity)]

/-- **Small starts excluded.** A grid start meeting the upper arm by clock `i ≤ r` satisfies
`2^(h+1) w ≤ x + 1`; in particular no `0 < x ≤ B` with `B < 2^h w` meets it. -/
theorem meeting_ge {h r d w i x : ℕ} {A c : ℤ}
    (hr : 18 * 196609 * 3 ^ h ≤ 2 ^ (h + r)) (hrh : r < h)
    (hd : d % 2 = 1) (hw : 7 * d * 3 ^ r < w) (h3 : ¬ 3 ∣ w)
    (hgrid : (d : ℤ) * x = A * w + c) (hc : |c| ≤ d) (hi : i ≤ r)
    (harm : T^[i] x + 2 = 2 ^ (h + 3) * w ∨
            3 * T^[i] x + 5 = 2 ^ (h + 4) * w ∨
            (∃ t ≤ h + 2, T^[i] x + 1 = 2 ^ (h + 2 - t) * 3 ^ t * w) ∨
            (∃ l ≤ r, 2 ^ l * T^[i] x + 1 = 3 ^ (h + 2) * w)) :
    2 ^ (h + 1) * w ≤ x + 1 := by
  obtain ⟨a, b, hx, hab⟩ := rigidity hr hrh hd hw h3 hgrid hc hi harm
  have h1 : 2 ^ (h + 1) ≤ 2 ^ (a + b) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2 : 2 ^ (a + b) ≤ 2 ^ a * 3 ^ b := by
    rw [pow_add]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by norm_num) b)
  rw [hx]
  exact Nat.mul_le_mul_right _ (h1.trans h2)

end CollatzConjecture.UnequalClockUpperArm
