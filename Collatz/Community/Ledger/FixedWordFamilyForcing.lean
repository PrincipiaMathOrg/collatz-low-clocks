import Mathlib

/-!
# Fixed-word family helper contacts: coefficient forcing + counterexample

Part `lean-9ce32fa0509c`, from thinking-h note `n-b2fe3a1a28`.

The note claims that if fixed words `P` (length `l`, `a` odd steps,
intercept numerator `bP`) and `Q` (length `l'`, `a'` odd steps, `bQ`)
have both contacts equal to a nonconstant affine family `Z(u)`,

  `3^a * x(u) + bP = 2^l * Z(u)`,
  `3^a' * (9 * x(u) - 1) + bQ = 2^l' * Z(u)`,

then `a = a' + 2`, `l = l'`, `a' = 1`, `a = 3`, `P` odds `{0,2,3}`,
`Q` odd `{5}`.

Exact recomputation shows the uniqueness conclusion is **false under
the stated hypotheses**: the correct constant relation is
`bQ = bP + 3^a'`, not `bQ = 3^(a'-1) * bP + 3^a'`.  Counterexample:
`a = 4`, `a' = 2`, `l = l' = 7`, `P` odds `{0,2,3,4}` giving
`bP = 27 + 9*2^2 + 3*2^3 + 2^4 = 103`, `Q` odds `{4,6}` giving
`bQ = 3*2^4 + 2^6 = 112`; then `81x + 103 = 128Z` and
`9*(9x-1) + 112 = 81x + 103` are identical, e.g. the family
`x = 73 + 128u`, `Z = 47 + 81u`.

What is true, and proved here, is the coefficient forcing
`a = a' + 2`, `l = l'`, `bQ = bP + 3^a'`.  The missing hypothesis
needed for uniqueness is parity-word realizability of `P` and `Q`
along the family, which is not part of the stated abstract lemma.
-/

namespace CollatzConjecture.FixedWordFamily

theorem family_coeff_forcing (a a' l l' : ℕ)
    (bP bQ x0 dx z0 dz : ℤ) (hdx : dx ≠ 0)
    (hP : ∀ u : ℤ, (3 : ℤ) ^ a * (x0 + dx * u) + bP
      = (2 : ℤ) ^ l * (z0 + dz * u))
    (hQ : ∀ u : ℤ, (3 : ℤ) ^ a' * (9 * (x0 + dx * u) - 1) + bQ
      = (2 : ℤ) ^ l' * (z0 + dz * u)) :
    a = a' + 2 ∧ l = l' ∧ bQ = bP + (3 : ℤ) ^ a' := by
  have hslopeP : (3 : ℤ) ^ a * dx = (2 : ℤ) ^ l * dz := by
    have h0 := hP 0
    have h1 := hP 1
    simp at h0 h1
    linarith
  have hslopeQ : 9 * (3 : ℤ) ^ a' * dx = (2 : ℤ) ^ l' * dz := by
    have h0 := hQ 0
    have h1 := hQ 1
    simp at h0 h1
    linarith
  have hdz : dz ≠ 0 := by
    intro h
    rw [h, mul_zero] at hslopeP
    exact hdx (by
      have : (3 : ℤ) ^ a ≠ 0 := by positivity
      exact (mul_eq_zero.mp hslopeP).resolve_left this)
  have hcross : 9 * (3 : ℤ) ^ a' * (2 : ℤ) ^ l
      = (3 : ℤ) ^ a * (2 : ℤ) ^ l' := by
    apply mul_right_cancel₀ hdz
    calc 9 * (3 : ℤ) ^ a' * (2 : ℤ) ^ l * dz
        = 9 * (3 : ℤ) ^ a' * ((2 : ℤ) ^ l * dz) := by ring
      _ = 9 * (3 : ℤ) ^ a' * ((3 : ℤ) ^ a * dx) := by rw [← hslopeP]
      _ = (3 : ℤ) ^ a * (9 * (3 : ℤ) ^ a' * dx) := by ring
      _ = (3 : ℤ) ^ a * ((2 : ℤ) ^ l' * dz) := by rw [hslopeQ]
      _ = (3 : ℤ) ^ a * (2 : ℤ) ^ l' * dz := by ring
  have hcrossN : 3 ^ (a' + 2) * 2 ^ l = 3 ^ a * 2 ^ l' := by
    have h : ((3 ^ (a' + 2) * 2 ^ l : ℕ) : ℤ)
        = ((3 ^ a * 2 ^ l' : ℕ) : ℤ) := by
      push_cast
      rw [pow_add]
      linarith [hcross]
    exact_mod_cast h
  have ha : a = a' + 2 := by
    have h := congrArg (fun n : ℕ => n.factorization 3) hcrossN
    have h33 : Nat.factorization 3 3 = 1 :=
      Nat.Prime.factorization_self (by norm_num)
    have h23 : Nat.factorization 2 3 = 0 :=
      Nat.factorization_eq_zero_of_not_dvd (by norm_num)
    simp [Nat.factorization_mul, Nat.factorization_pow, h33, h23] at h
    omega
  have hl : l = l' := by
    have h := congrArg (fun n : ℕ => n.factorization 2) hcrossN
    have h22 : Nat.factorization 2 2 = 1 :=
      Nat.Prime.factorization_self (by norm_num)
    have h32 : Nat.factorization 3 2 = 0 :=
      Nat.factorization_eq_zero_of_not_dvd (by norm_num)
    simp [Nat.factorization_mul, Nat.factorization_pow, h22, h32] at h
    omega
  refine ⟨ha, hl, ?_⟩
  have h0P := hP 0
  have h0Q := hQ 0
  simp at h0P h0Q
  rw [ha, hl, pow_add] at h0P
  linarith

/-- The uniqueness conclusion `a' = 1` does not follow from the stated
hypotheses: explicit counterexample with `a' = 2`. -/
theorem uniqueness_needs_realizability :
    ∃ a a' l l' : ℕ, ∃ bP bQ x0 dx z0 dz : ℤ,
      dx ≠ 0 ∧
      (∀ u : ℤ, (3 : ℤ) ^ a * (x0 + dx * u) + bP
        = (2 : ℤ) ^ l * (z0 + dz * u)) ∧
      (∀ u : ℤ, (3 : ℤ) ^ a' * (9 * (x0 + dx * u) - 1) + bQ
        = (2 : ℤ) ^ l' * (z0 + dz * u)) ∧
      a' ≠ 1 ∧
      bP = 27 + 9 * 2 ^ 2 + 3 * 2 ^ 3 + 2 ^ 4 ∧
      bQ = 3 * 2 ^ 4 + 2 ^ 6 := by
  refine ⟨4, 2, 7, 7, 103, 112, 73, 128, 47, 81,
    by norm_num, fun u => by ring, fun u => by ring,
    by norm_num, by norm_num, by norm_num⟩

#print axioms family_coeff_forcing
#print axioms uniqueness_needs_realizability

end CollatzConjecture.FixedWordFamily
