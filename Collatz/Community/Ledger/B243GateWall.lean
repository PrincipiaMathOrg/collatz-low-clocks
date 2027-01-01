import Mathlib

namespace CollatzConjecture.B243GateWall

/-- Conditional core for the b243_112 distinct-gate geometry wall.
The gate/arm/clock/price definitions are not supplied in the part or
its Agent chat thread (task text only), so the both-arm identity
classification and the contact-delay lower bound are explicit
hypotheses. Proved exactly: the affine family
`x u = 62746607 + 387420489 * u` with `387420489 = 3 ^ 18` has fixed
residue `62746607` mod `3 ^ 18`, residue `2` mod `3`, is injective,
and is odd iff `u` is even; the clock family `j u = 40 + 256 * u`
is injective with `j u % 256 = 40` and `40 ≤ j u`. -/
def x (u : ℕ) : ℕ := 62746607 + 387420489 * u

def j (u : ℕ) : ℕ := 40 + 256 * u

theorem step_eq : 387420489 = 3 ^ 18 := by norm_num

theorem x_mod : ∀ u : ℕ, x u % 3 ^ 18 = 62746607 := by
  intro u
  have h : x u % 387420489 = 62746607 := by
    unfold x
    omega
  rw [step_eq] at h
  exact h

theorem x_mod_three : ∀ u : ℕ, x u % 3 = 2 := by
  intro u
  unfold x
  omega

theorem x_injective : Function.Injective x := by
  intro a b h
  unfold x at h
  omega

theorem x_odd_iff : ∀ u : ℕ, Odd (x u) ↔ Even u := by
  intro u
  have h : x u % 2 = (u + 1) % 2 := by
    unfold x
    omega
  rw [Nat.odd_iff, Nat.even_iff]
  omega

theorem j_mod : ∀ u : ℕ, j u % 256 = 40 := by
  intro u
  unfold j
  omega

theorem j_ge : ∀ u : ℕ, 40 ≤ j u := by
  intro u
  unfold j
  omega

theorem j_injective : Function.Injective j := by
  intro a b h
  unfold j at h
  omega

/-- Gate-exclusion assembly: if the (unsupplied) both-arm affine
identity classification says any gate carrying both arms is gate `0`
or gate `22`, then no other gate carries both arms. -/
theorem no_other_gate {BothArm : ℕ → Prop}
    (hclass : ∀ i : ℕ, BothArm i → i = 0 ∨ i = 22)
    {i : ℕ} (hi : i ≠ 0 ∧ i ≠ 22) : ¬ BothArm i := by
  intro h
  rcases hclass i h with rfl | rfl
  · exact hi.1 rfl
  · exact hi.2 rfl

/-- Contact-delay assembly: a delay lower bound of `H + c` in
particular exceeds every height up to `H`. -/
theorem delay_exceeds {H c delay : ℕ} (h : H + c ≤ delay) :
    H ≤ delay := by omega

end CollatzConjecture.B243GateWall
