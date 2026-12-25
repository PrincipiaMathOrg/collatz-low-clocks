import Mathlib

namespace ReceiverNormalization

/-- The pole parameter `U = 291 + 1024 * h` is odd with residue `291`
modulo `1024`. -/
theorem pole_odd (h : ℕ) : Odd (291 + 1024 * h) := by
  use 145 + 512 * h
  ring

theorem pole_mod (h : ℕ) : (291 + 1024 * h) % 1024 = 291 := by
  omega

/-- Shifted inputs `3^k * U` stay odd for every `k`. -/
theorem shifted_odd (h k : ℕ) : Odd (3 ^ k * (291 + 1024 * h)) :=
  (Odd.pow (by decide : Odd (3 : ℕ))).mul (pole_odd h)

/-- The two normalisation exponent windows: `k ∈ {0,1}` for `T^5(B)`
and `k ∈ {2,3}` for `T^5(9B-1)`; together they cover `k ≤ 3` and are
disjoint. -/
theorem k_windows :
    (∀ k : ℕ, k ∈ ({0, 1} : Finset ℕ) → k ≤ 1) ∧
    (∀ k : ℕ, k ∈ ({2, 3} : Finset ℕ) → 2 ≤ k ∧ k ≤ 3) ∧
    Disjoint ({0, 1} : Finset ℕ) ({2, 3} : Finset ℕ) := by
  refine ⟨?_, ?_, by decide⟩ <;> intro k hk <;> simp at hk <;> omega

/-- Negative shifts: if `3^j ∣ U` then `U / 3^j` is again odd, so the
shifted input with negative exponent and odd denominator is integral
and odd. -/
theorem neg_shift_odd {U j : ℕ} (hU : Odd U) (hdvd : 3 ^ j ∣ U) :
    Odd (U / 3 ^ j) := by
  obtain ⟨c, hc⟩ := hdvd
  rw [hc, Nat.mul_div_cancel_left _ (by positivity : 0 < 3 ^ j)]
  by_contra heven
  rw [Nat.not_odd_iff_even] at heven
  have : Even U := by
    rw [hc]
    exact Even.mul_left heven _
  exact Nat.not_even_iff_odd.mpr hU this

/-- Peeling initial odd blocks: an affine word `x ↦ a * x + b` composed
with a further affine prefix `x ↦ c * x + d` is affine with slope
`c * a`; longer prefixes therefore peel by composing normalised
blocks. -/
theorem affine_comp (a b c d x : ℚ) :
    c * (a * x + b) + d = (c * a) * x + (c * b + d) := by
  ring

/-- Normalisation package: the terminating affine-word verification
(normalised ten-step receiver prefixes for `T^5(B)` with `k ∈ {0,1}`
and `T^5(9B-1)` with `k ∈ {2,3}`, including negative `k`) is kept as
an explicit hypothesis. The pole residue, oddness of shifted inputs,
exponent windows, negative-shift integrality, and affine peeling
above are proved; the word enumeration, buyer-endpoint identification,
and 709-clock contact/payment assembly remain explicit remaining
inputs. -/
theorem normalization_package {words normalized : Prop}
    (hw : words) (hn : words → normalized) : normalized := hn hw

end ReceiverNormalization
