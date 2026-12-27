import Collatz.Community.Ledger.EllProfilePsiCore

namespace CatalogueVariance

/-- Abstract core for the catalogue variance sup certificate:
the stated bound `5.377e-3` is the exact rational
`5377 / 1000000`, strictly below `1/100` and above `1/200`;
a finite catalogue whose every variance entry is at most the
bound has uniform bound `5377 / 1000000`, and the Aj resonance
finite checks package conditionally. The enumeration
certificate itself, the Aj definitions, and any pointwise
transfer from the average to every orbit remain unproved;
per the critic steer this averaged lane is parked. -/
theorem bound_exact :
    (5377 : ℚ) / 1000000 < 1 / 100 ∧
    (1 : ℚ) / 200 < 5377 / 1000000 ∧
    (5377 : ℚ) / 1000000 = 5377 / 10 ^ 6 := by
  norm_num

theorem sup_package
    {ι : Type} {var : ι → ℚ}
    (h : ∀ i : ι, var i ≤ 5377 / 1000000) :
    ∀ i : ι, var i ≤ 5377 / 1000000 ∧ var i < 1 / 100 := by
  intro i
  exact ⟨h i, lt_of_le_of_lt (h i) (by norm_num)⟩

theorem resonance_package
    {ι : Type} {var : ι → ℚ} {Res : ι → Prop}
    (hvar : ∀ i : ι, var i ≤ 5377 / 1000000)
    (hres : ∀ i : ι, Res i) :
    (∀ i : ι, var i < 1 / 100) ∧ ∀ i : ι, Res i :=
  ⟨fun i => (sup_package hvar i).2, hres⟩

theorem package
    {ι : Type} {var : ι → ℚ}
    (h : ∀ i : ι, var i ≤ 5377 / 1000000) :
    (∀ i : ι, var i < 1 / 100) ∧ (5377 : ℚ) / 1000000 < 1 / 100 :=
  ⟨fun i => (sup_package h i).2, by norm_num⟩

end CatalogueVariance
