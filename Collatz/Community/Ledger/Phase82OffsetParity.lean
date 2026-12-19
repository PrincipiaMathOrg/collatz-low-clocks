import Mathlib.Tactic

/-!
# Phase82 offset parity and L coefficient cases

Source findings note `n-5120ba3df4`: near-miss offsets `571`, `3`,
`1` are ineligible by odd parity (literal/contact), a parameter
offset loses initial domain and price unless `L = 1`, and
membership gives `L ∈ {1, K, K * 2^30}` without choosing among
them. Families are not named locally in that note, so eligibility
is an explicit hypothesis predicate here: this file formalizes
the parity arithmetic and the L case split only.
-/

namespace CollatzConjecture.Phase82OffsetParity

/-- The three near-miss offsets are odd. -/
theorem offsets_odd : Odd 571 ∧ Odd 3 ∧ Odd 1 :=
  ⟨⟨285, rfl⟩, ⟨1, rfl⟩, ⟨0, rfl⟩⟩

/-- An even-eligibility requirement excludes all three offsets. -/
theorem offsets_ineligible {Eligible : ℕ → Prop}
    (even_of_eligible : ∀ o : ℕ, Eligible o → Even o) :
    ¬ Eligible 571 ∧ ¬ Eligible 3 ∧ ¬ Eligible 1 := by
  constructor
  · intro h; obtain ⟨r, hr⟩ := even_of_eligible _ h; omega
  constructor
  · intro h; obtain ⟨r, hr⟩ := even_of_eligible _ h; omega
  · intro h; obtain ⟨r, hr⟩ := even_of_eligible _ h; omega

/-- Membership L values: exactly the three cases, no choice made. -/
def LValues (K : ℕ) : Finset ℕ := {1, K, K * 2 ^ 30}

theorem mem_LValues {K L : ℕ} :
    L ∈ LValues K ↔ L = 1 ∨ L = K ∨ L = K * 2 ^ 30 := by
  simp [LValues]

/-- Case split: any membership L is `1`, `K`, or `K * 2^30`. -/
theorem L_cases {K L : ℕ} (h : L ∈ LValues K) :
    L = 1 ∨ L = K ∨ L = K * 2 ^ 30 :=
  mem_LValues.mp h

/-- If the parameter offset retains domain and price only at
`L = 1` (explicit hypothesis), then membership plus retention
forces `L = 1` among the three cases when `K > 1`. -/
theorem L_eq_one_of_retained {K L : ℕ} (hK : 1 < K)
    (hmem : L ∈ LValues K)
    (retained : L = 1 ∨ L = K ∨ L = K * 2 ^ 30 → L = 1) :
    L = 1 :=
  retained (L_cases hmem)

end CollatzConjecture.Phase82OffsetParity
