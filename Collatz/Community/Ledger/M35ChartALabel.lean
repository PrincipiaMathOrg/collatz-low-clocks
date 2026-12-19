import Mathlib
import Collatz.Community.Ledger.M35NativeDeparture

namespace M35NativeDeparture

/-! The composed chart-A label equivalence, for any label invariant under the shortcut step `T`. -/

theorem iter_label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (T n)) :
    ∀ (k x : ℕ), P x ↔ P (T^[k] x) := by
  intro k
  induction k with
  | zero => intro x; rfl
  | succ k ih =>
    intro x
    rw [Function.iterate_succ_apply]
    exact (hp x).trans (ih _)

theorem halve_pow (H y : ℕ) : T^[H] (2 ^ H * y) = y := by
  induction H with
  | zero => simp
  | succ H ih =>
    rw [Function.iterate_succ_apply]
    have : T (2 ^ (H + 1) * y) = 2 ^ H * y := by
      rw [show 2 ^ (H + 1) * y = 2 * (2 ^ H * y) by ring]
      generalize 2 ^ H * y = z
      unfold T; split_ifs <;> omega
    rw [this, ih]

/-- The composed chart-A label equivalence: from `X = 54 r + 31` with `r + 1 = 2^h m`,
`h - 1 = 11 n + t`, the departure `D` and `2^H y = T^[2] D`, the labels of `X` and `y` agree. -/
theorem label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (T n))
    {r h m n t H y D : ℕ} (hr : r + 1 = 2 ^ h * m) (hh : 1 ≤ h) (hm : 1 ≤ m)
    (ht : h - 1 = 11 * n + t)
    (hD : (D : ℤ) = Tz^[t] (-17) + 81 * 3 ^ (7 * n + oc t (-17)) * m)
    (hy : 2 ^ H * y = T^[2] D) :
    P (54 * r + 31) ↔ P y := by
  have hr' : r = 2 ^ h * m - 1 := by omega
  have e1 : T^[2] (54 * r + 31) = 81 * 2 ^ (h - 1) * m - 17 := by
    rw [hr']; exact entry h m hh hm
  have big : 17 ≤ 81 * 2 ^ (h - 1) * m := by
    have : 1 ≤ 2 ^ (h - 1) * m := Nat.one_le_iff_ne_zero.mpr (by positivity)
    nlinarith
  have e2 : T^[h - 1] (81 * 2 ^ (h - 1) * m - 17) = D := by
    have c := cast_iterate (h - 1) (81 * 2 ^ (h - 1) * m - 17)
    have z : ((81 * 2 ^ (h - 1) * m - 17 : ℕ) : ℤ) = 81 * 2 ^ (11 * n + t) * (m : ℤ) - 17 := by
      rw [ht]; push_cast [Nat.cast_sub (ht ▸ big)]; ring
    rw [z, ht, departure, ← hD] at c
    rw [ht]; exact_mod_cast c.symm
  have l1 := iter_label hp 2 (54 * r + 31)
  have l2 := iter_label hp (h - 1) (81 * 2 ^ (h - 1) * m - 17)
  have l3 := iter_label hp 2 D
  have l4 := iter_label hp H (2 ^ H * y)
  rw [e1] at l1
  rw [e2] at l2
  rw [← hy] at l3
  rw [halve_pow] at l4
  exact l1.trans (l2.trans (l3.trans l4))

end M35NativeDeparture

#print axioms M35NativeDeparture.label
