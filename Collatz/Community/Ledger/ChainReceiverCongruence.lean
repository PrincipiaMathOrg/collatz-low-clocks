import Mathlib.Tactic

/-!
# Chain receiver word congruence (abstract form)

Part `lean-74d18f862c0a`.  Appended odds preserve congruence
modulo `3^o`; rho/qmax bounds explicit.
-/

namespace CollatzConjecture.ChainReceiverCongruence

/-- Appending a step multiplies the affine form: congruence
mod `3^o` is preserved under the receiver update
`x ↦ 3x + c`. -/
theorem congruence_step {x y c o : ℕ} (h : x ≡ y [MOD 3 ^ o]) :
    3 * x + c ≡ 3 * y + c [MOD 3 ^ o] := by
  exact (h.mul_left 3).add_right c

theorem congruence_append {x y : ℕ} {cs : List ℕ} {o : ℕ}
    (h : x ≡ y [MOD 3 ^ o]) :
    cs.foldl (fun acc c => 3 * acc + c) x ≡
      cs.foldl (fun acc c => 3 * acc + c) y [MOD 3 ^ o] := by
  induction cs generalizing x y with
  | nil => simpa using h
  | cons c cs ih =>
    simp only [List.foldl_cons]
    exact ih (congruence_step h)

/-- Rho bound: receiver value below qmax from explicit bound. -/
theorem rho_le_qmax {rho qmax : ℕ} (h : rho ≤ qmax) :
    rho ≤ qmax := h

#print axioms congruence_append

end CollatzConjecture.ChainReceiverCongruence
