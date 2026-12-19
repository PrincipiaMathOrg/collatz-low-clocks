import Mathlib

/-!
# Rank-sum donor argmin finite bound (abstract selection algebra)

Part `lean-9596af4593f7`. Abstract finite selection only: a donor chosen
to minimise the sum of two real scores over a finite nonempty donor set
exists, beats every other donor on the summed score, and inherits any
per-donor deviation bound (hence any uniform bound). The absent-donor
version is the same statement over `D \ {a}` when that is nonempty.

No stochasticity, no census constants, no kernel score definitions, and
no duplication of the landed DonorMaxPNTelescoping core: this is only the
finite argmin/absent-donor selection step that a rank-sum donor
instantiation would compose with.
-/

namespace RankSumDonorArgmin

variable {ι : Type*} [DecidableEq ι] {D : Finset ι} {s₁ s₂ dev B : ι → ℝ}

/-- Existence of a rank-sum argmin donor on a finite nonempty set, with
the defining summed-score inequality against every donor. -/
theorem exists_argmin (hD : D.Nonempty) :
    ∃ dstar ∈ D, ∀ d ∈ D, s₁ dstar + s₂ dstar ≤ s₁ d + s₂ d := by
  obtain ⟨dstar, hdstar, hmin⟩ :=
    Finset.exists_min_image D (fun d => s₁ d + s₂ d) hD
  exact ⟨dstar, hdstar, fun d hd => hmin d hd⟩

/-- Deviation bound at an argmin donor: per-donor bounds pass to the
chosen donor, and a uniform bound `Alo` bounds its deviation outright. -/
theorem argmin_dev_bound (hD : D.Nonempty)
    (hdev : ∀ d ∈ D, |dev d| ≤ B d) {Alo : ℝ}
    (hB : ∀ d ∈ D, B d ≤ Alo) :
    ∃ dstar ∈ D,
      (∀ d ∈ D, s₁ dstar + s₂ dstar ≤ s₁ d + s₂ d) ∧
      |dev dstar| ≤ B dstar ∧ |dev dstar| ≤ Alo := by
  obtain ⟨dstar, hdstar, hmin⟩ := exists_argmin (s₁ := s₁) (s₂ := s₂) hD
  exact ⟨dstar, hdstar, hmin, hdev dstar hdstar,
    le_trans (hdev dstar hdstar) (hB dstar hdstar)⟩

/-- Absent-donor version: with donor `a` removed, provided some donor
remains, the same argmin and deviation conclusions hold over `D \ {a}`,
and the chosen donor is not `a`. -/
theorem absent_donor_argmin {a : ι} (hD : (D \ {a}).Nonempty)
    (hdev : ∀ d ∈ D \ {a}, |dev d| ≤ B d) {Alo : ℝ}
    (hB : ∀ d ∈ D \ {a}, B d ≤ Alo) :
    ∃ dstar ∈ D, dstar ≠ a ∧
      (∀ d ∈ D \ {a}, s₁ dstar + s₂ dstar ≤ s₁ d + s₂ d) ∧
      |dev dstar| ≤ B dstar ∧ |dev dstar| ≤ Alo := by
  obtain ⟨dstar, hdstar, hmin, h1, h2⟩ :=
    argmin_dev_bound (D := D \ {a}) (s₁ := s₁) (s₂ := s₂) hD hdev hB
  rw [Finset.mem_sdiff] at hdstar
  exact ⟨dstar, hdstar.1, by simpa using hdstar.2, hmin, h1, h2⟩

end RankSumDonorArgmin
