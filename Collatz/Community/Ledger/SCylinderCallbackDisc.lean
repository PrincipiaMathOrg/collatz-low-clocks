import Mathlib

namespace CollatzConjecture.SCylinderCallbackDisc

/-- Conditional core: S-cylinder callback/Disc/Source package for
`B1 = 22957714 + 42467328u`, `B2 = 103309714 + 191102976u`.
Exact `B1`/`B2` arithmetic is proved; the Callback/Disc/Source/
Stalled/Cert/Supp relations (incl. notShield input n-55edd770ed)
are explicit hypotheses, assembled here. -/

def B1 (u : ℕ) : ℕ := 22957714 + 42467328 * u

def B2 (u : ℕ) : ℕ := 103309714 + 191102976 * u

theorem two_B2 (u : ℕ) : 2 * B2 u = 9 * B1 u + 2 := by
  unfold B1 B2
  ring

theorem B1_even (u : ℕ) : B1 u % 2 = 0 := by
  unfold B1
  have h : 42467328 * u = 2 * (21233664 * u) := by ring
  omega

theorem B2_even (u : ℕ) : B2 u % 2 = 0 := by
  unfold B2
  have h : 191102976 * u = 2 * (95551488 * u) := by ring
  omega

theorem B1_lt_B2 (u : ℕ) : B1 u < B2 u := by
  unfold B1 B2
  omega

/-- Assembly of the S-cylinder implication package from the
named relation hypotheses. None of the hypotheses is proved
here; both callbacks remain open inputs. -/
theorem package_of_relations
    (Callback Disc Source Stalled Cert Supp bad prevlt : ℕ → Prop)
    (hcallback : ∀ i, Callback i ↔ Disc i)
    (hsource : ∀ i, Source i → Disc i)
    (hbad : ∀ i, bad i ↔ ¬ Supp i)
    (hsource2 : Source 2 → ¬ Disc 1 ∧ ¬ Cert 1 ∧ ¬ prevlt 1)
    (hmeets : ∀ u, Cert (B1 u) ∧ Cert (B2 u) ∧ Supp (B1 u) ∧ prevlt (B1 u)) :
    (∀ i, Callback i ↔ Disc i) ∧ (∀ i, Source i → Disc i) ∧
    (∀ i, bad i ↔ ¬ Supp i) ∧
    (Source 2 → ¬ Disc 1 ∧ ¬ Cert 1 ∧ ¬ prevlt 1) ∧
    ∀ u, Cert (B1 u) ∧ Cert (B2 u) ∧ Supp (B1 u) ∧ prevlt (B1 u) :=
  ⟨hcallback, hsource, hbad, hsource2, hmeets⟩

end CollatzConjecture.SCylinderCallbackDisc
