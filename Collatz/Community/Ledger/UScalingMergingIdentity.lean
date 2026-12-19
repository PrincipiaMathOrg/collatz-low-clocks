import Mathlib

/-!
# u-scaling merging identity (n-abbd60892b, part (1))

Exact shortcut-map identity: if the orbit of `n` starts `OOOEO`
(`n, T n, T²n` odd, `T³n` even, `T⁴n` odd) and `m = 2n+1`, then
`Tʲ m = 2 Tʲ n + 1` for `j ≤ 3`, `T⁴ m = 3 T³ n + 2`,
`T⁵ m = 2 T⁵ n`, and `T^(6+t) m = T^(5+t) n` for all `t`.

Parts (2) (height/E membership) and (3) (cycle-lemma count and
joint exponent) are NOT proved here; they remain unproved inputs.
Conditional interface serving StepOnS overlap analysis.
-/

namespace CollatzConjecture.UScalingMerging

/-- Shortcut Collatz map. -/
def T (n : ℕ) : ℕ := if Odd n then (3 * n + 1) / 2 else n / 2

theorem T_odd {n : ℕ} (h : Odd n) : T n = (3 * n + 1) / 2 := if_pos h
theorem T_even {n : ℕ} (h : ¬ Odd n) : T n = n / 2 := if_neg h

/-- One step of the `2x+1` conjugacy at an odd point. -/
theorem step_two_add_one {x : ℕ} (h : Odd x) : T (2 * x + 1) = 2 * T x + 1 := by
  obtain ⟨k, hk⟩ := h
  rw [T_odd ⟨k, hk⟩, T_odd (by exact ⟨2 * k + 1, by omega⟩)]
  omega

theorem merging_identity {n : ℕ}
    (h0 : Odd n) (h1 : Odd (T n)) (h2 : Odd (T (T n)))
    (h3 : ¬ Odd (T (T (T n)))) (h4 : Odd (T (T (T (T n))))) :
    T (2 * n + 1) = 2 * T n + 1 ∧
    T (T (2 * n + 1)) = 2 * T (T n) + 1 ∧
    T (T (T (2 * n + 1))) = 2 * T (T (T n)) + 1 ∧
    T (T (T (T (2 * n + 1)))) = 3 * T (T (T n)) + 2 ∧
    T (T (T (T (T (2 * n + 1))))) = 2 * T (T (T (T (T n)))) ∧
    ∀ t : ℕ, T^[6 + t] (2 * n + 1) = T^[5 + t] n := by
  have s1 : T (2 * n + 1) = 2 * T n + 1 := step_two_add_one h0
  have s2 : T (T (2 * n + 1)) = 2 * T (T n) + 1 := by
    rw [s1]; exact step_two_add_one h1
  have s3 : T (T (T (2 * n + 1))) = 2 * T (T (T n)) + 1 := by
    rw [s2]; exact step_two_add_one h2
  have s4 : T (T (T (T (2 * n + 1)))) = 3 * T (T (T n)) + 2 := by
    rw [s3, T_odd (by exact ⟨T (T (T n)), rfl⟩)]
    omega
  have hc2 : T (T (T n)) % 2 = 0 :=
    Nat.even_iff.mp (Nat.not_odd_iff_even.mp h3)
  have hd2 : T (T (T (T n))) % 2 = 1 := Nat.odd_iff.mp h4
  have hT4 : T (T (T (T n))) = T (T (T n)) / 2 := T_even h3
  have hT5 : T (T (T (T (T n)))) = (3 * T (T (T (T n))) + 1) / 2 := T_odd h4
  have s5 : T (T (T (T (T (2 * n + 1))))) = 2 * T (T (T (T (T n)))) := by
    rw [s4, T_even (by rintro ⟨k, hk⟩; omega)]
    omega
  refine ⟨s1, s2, s3, s4, s5, fun t => ?_⟩
  have h6 : T^[6] (2 * n + 1) = T^[5] n := by
    simp only [Function.iterate_succ, Function.comp_apply,
      Function.iterate_zero, id_eq]
    rw [s5, T_even (by rintro ⟨k, hk⟩; omega)]
    omega
  rw [add_comm 6 t, add_comm 5 t, Function.iterate_add_apply,
    Function.iterate_add_apply, h6]

end CollatzConjecture.UScalingMerging
