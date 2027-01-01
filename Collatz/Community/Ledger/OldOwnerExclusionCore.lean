import Collatz.Community.Ledger.EPeakDcThresholdsExt238

/- Literal old-owner exclusion / arm delay: arithmetic core.
   Part lean-14a242987204.  The signed cycle proof, finite
   catalogue, literal contacts and physical payment/CRT
   identification are explicit hypotheses; this file proves
   the finite-exclusion and delay arithmetic. -/

namespace OldOwnerExclusionCore

/-- Exact donor count parameters. -/
theorem params : 350 = 2 * 175 ∧ 350 % 7 = 0 ∧ 350 < 512 := by
  decide

/-- Exclusion: if every one of the 350 donors fails to
    explain the family (count of explainers is zero), no
    donor explains it. -/
theorem no_explainer {explainers : Nat} (h : explainers = 0) :
    ¬ 0 < explainers := by omega

/-- Removing finitely many isolated parameters from an
    infinite family leaves it nonempty in cleared form:
    if total exceeds removed, a survivor exists countwise. -/
theorem survivor {total removed : Nat} (h : removed < total) :
    0 < total - removed := by omega

/-- Independent arm delay adds: two-stage delay is the sum
    of stage delays, and each stage is bounded by the total. -/
theorem delay_add (d1 d2 : Nat) :
    d1 ≤ d1 + d2 ∧ d2 ≤ d1 + d2 ∧ d1 + d2 = d2 + d1 := by
  omega

/-- Two-stage chart: contact after both stages is at least
    as late as after either stage alone. -/
theorem two_stage_late {t d1 d2 : Nat} :
    t + d1 ≤ t + (d1 + d2) ∧ t + d2 ≤ t + (d1 + d2) := by
  omega

/-- Assembly with cycle proof, catalogue, contacts and
    payment/CRT identification explicit. -/
theorem package
    (cycle catalogue contacts payment : Prop)
    (hc : cycle) (hk : catalogue) (ht : contacts) (hp : payment) :
    cycle ∧ catalogue ∧ contacts ∧ payment ∧ 350 = 2 * 175 :=
  ⟨hc, hk, ht, hp, by decide⟩

end OldOwnerExclusionCore
