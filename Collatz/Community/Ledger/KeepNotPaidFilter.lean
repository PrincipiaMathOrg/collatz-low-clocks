import Collatz.Community.Ledger.EPeakDcThresholdsExt322

-- Keep finite catalogue vs notPaid orbit filter survival criterion.
-- Abstract interface core: the seven filters are explicit predicates
-- (landed Keep/Paid/Local identification is a caller hypothesis, NOT
-- claimed here). Keep is congruence-periodic under the stated
-- hypothesis; notPaid is not determined by the congruence class.
-- RemainingOffRay payment and both open steps remain open.
-- Collatz not proved.

namespace CollatzConjecture.KeepNotPaidFilter

structure Filters where
  keepSubclass : ℕ → Prop
  residual : ℕ → Prop
  pick : ℕ → Prop
  terminalCap : ℕ → Prop
  costlyPrice : ℕ → Prop
  notPaid : ℕ → Prop
  notLocal : ℕ → Prop

/-- A Mark line contributes a Source parent at parameter `h` only
through the conjunction of all seven filters. -/
def Contributes (F : Filters) (h : ℕ) : Prop :=
  F.keepSubclass h ∧ F.residual h ∧ F.pick h ∧ F.terminalCap h ∧
    F.costlyPrice h ∧ F.notPaid h ∧ F.notLocal h

theorem contributes_iff (F : Filters) (h : ℕ) :
    Contributes F h ↔
      F.keepSubclass h ∧ F.residual h ∧ F.pick h ∧ F.terminalCap h ∧
        F.costlyPrice h ∧ F.notPaid h ∧ F.notLocal h :=
  Iff.rfl

theorem keep_of_contributes {F : Filters} {h : ℕ}
    (hc : Contributes F h) : F.keepSubclass h := hc.1

theorem notPaid_of_contributes {F : Filters} {h : ℕ}
    (hc : Contributes F h) : F.notPaid h := hc.2.2.2.2.2.1

theorem not_contributes_of_not_keep {F : Filters} {h : ℕ}
    (hfail : ¬ F.keepSubclass h) : ¬ Contributes F h :=
  fun hc => hfail hc.1

theorem not_contributes_of_paid {F : Filters} {h : ℕ}
    (hpaid : ¬ F.notPaid h) : ¬ Contributes F h :=
  fun hc => hpaid hc.2.2.2.2.2.1

theorem not_contributes_of_local {F : Filters} {h : ℕ}
    (hloc : ¬ F.notLocal h) : ¬ Contributes F h :=
  fun hc => hloc hc.2.2.2.2.2.2

/-- Keep as a finite congruence: under the caller hypothesis that the
Keep-subclass predicate depends only on `h % M`, it is `M`-periodic. -/
theorem keep_periodic {F : Filters} {M : ℕ}
    (hkeep : ∀ h : ℕ, F.keepSubclass h ↔ F.keepSubclass (h % M))
    (h : ℕ) : F.keepSubclass (h + M) ↔ F.keepSubclass h := by
  rw [hkeep (h + M), hkeep h, Nat.add_mod_right]

/-- The full contribution predicate is not determined by the Keep
congruence class alone: two parameters in the same class, both
passing every filter except possibly notPaid, with notPaid holding
at one and failing at the other, give contribution at exactly one.
This is the finite-catalogue vs orbit-filter distinction. -/
theorem notPaid_not_congruence_determined {F : Filters} {M h₁ h₂ : ℕ}
    (hmod : h₁ % M = h₂ % M)
    (hkeep : ∀ h : ℕ, F.keepSubclass h ↔ F.keepSubclass (h % M))
    (h₁all : Contributes F h₁)
    (h₂paid : ¬ F.notPaid h₂) :
    F.keepSubclass h₁ ∧ F.keepSubclass h₂ ∧
      Contributes F h₁ ∧ ¬ Contributes F h₂ := by
  refine ⟨h₁all.1, ?_, h₁all, not_contributes_of_paid h₂paid⟩
  rw [hkeep h₂, ← hmod, ← hkeep h₁]
  exact h₁all.1

end CollatzConjecture.KeepNotPaidFilter
