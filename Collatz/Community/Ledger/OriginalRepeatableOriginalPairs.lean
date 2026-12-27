import Collatz.Community.Ledger.OriginalRepeatingMeetingTerminal
import Collatz.Community.Ledger.OriginalRepeatingMeetingExact
import Collatz.Community.Ledger.OriginalRepeatingMeetingTariff
import Collatz.Community.Ledger.OriginalMixedReducedInduction
import Collatz.Community.Ledger.WidePaidSeparation
import Collatz.Community.Ledger.TriplingFullHorizonResidual

/-! # A repeatable direct solution among the remaining original pairs

The binary meeting class is disjoint from the earlier translated
families and the three removed positions in the separated chains. Every
finite return depth has arbitrarily large terminals in that remaining
fourth residual. Direct agreement removes the whole new class from
the finite gate search as well as the induction targets.
-/
namespace CollatzConjecture.OriginalRepeatableOriginalPairs

open Function
open OriginalRepeatingMeetingChart (Phase seed clock period meeting)
open OriginalRepeatingMeetingChains (Run)
open OriginalRowZeroDistinctDefects (Branch chart)
open OriginalPrimitiveTwoContacts (B C D b₀ c₀ d₀)
open OriginalSinglePairReduction (Q Invariant upper)
open OriginalRemainingPairAlternative (Total Complete)
open OriginalGateSubstitution (remainingGates)
open OneFamilyChainEndToEnd (V)
open OneFamilyResidual (StepOn)
open TriplingFullHorizonResidual (Residual4)
open TriplingMersenneSupport (S)
open private residues from Collatz.Community.Ledger.OriginalRowZeroChartComposition
open private of_meet from Collatz.Community.Ledger.OriginalSinglePairReduction
local notation "T" => shortcutStep
set_option Elab.async false
set_option exponentiation.threshold 1600

private theorem line (a s v : ℕ) (multiple : 2048 ∣ s) : a+s*v ≡ a [MOD 2048] := by
  simpa using (Nat.modEq_zero_iff_dvd.mpr (multiple.mul_right v)).add_left a

/-- Eleven binary digits suffice to rule out the preceding deletions. -/
theorem outside_of_residue {P : ℕ} (binary : P ≡ 826 [MOD 2048]) :
    ¬OriginalMixedReducedInduction.Removed P := by
  rintro (⟨b,v,rfl,_⟩|⟨v,E,_,p|p|p⟩)
  · have miss : ¬(chart b).b ≡ 826 [MOD 2048] := by cases b <;> decide +kernel
    exact miss ((residues b v).2.symm.trans binary)
  · subst P
    exact (by decide +kernel : ¬b₀ ≡ 826 [MOD 2048])
      ((line b₀ _ v (by decide +kernel : 2048 ∣ 2^45*3^16)).symm.trans binary)
  · subst P
    exact (by decide +kernel : ¬c₀ ≡ 826 [MOD 2048])
      ((line c₀ _ v (by decide +kernel : 2048 ∣ 2^56*3^9)).symm.trans binary)
  · subst P
    exact (by decide +kernel : ¬d₀ ≡ 826 [MOD 2048])
      ((line d₀ _ v (by decide +kernel : 2048 ∣ 2^67*9)).symm.trans binary)

theorem outside {P : ℕ} (ph : Phase P) : ¬OriginalMixedReducedInduction.Removed P :=
  outside_of_residue ((ph.of_dvd (by decide +kernel)).trans (by decide +kernel))

def Removed (x : ℕ) : Prop := OriginalMixedReducedInduction.Removed x ∨ Phase x
def Remaining (x : ℕ) : Prop := Residual4 x ∧ ¬Removed x

private theorem solved (x : ℕ) (old : Removed x) (A : ℕ→Prop) (inv : Invariant A)
    (below : TriplingAgreementBelowWith V A x) : Q A x := by
  rcases old with previous|direct
  · exact OriginalMixedReducedInduction.removed_step previous A inv below
  · exact of_meet inv ⟨clock,clock,meeting direct⟩

/-- The original induction can discard direct comparisons at all earlier
occurrences of this binary class. -/
theorem retained_gates : StepOn Residual4 ↔ ∀ A : ℕ→Prop, Invariant A → ∀ x : ℕ,
    0<x → S x → Remaining x → (∀ c∈remainingGates Removed x, Q A c) → Q A x :=
  OriginalGateSubstitution.reduced_step_iff solved Residual4

private theorem restricted : StepOn Residual4 ↔ StepOn Remaining := by
  constructor
  · exact fun old A inv x pos sparse rem below=>old A inv x pos sparse rem.1 below
  · intro rest A inv x pos sparse resid below
    by_cases known : Removed x
    · exact solved x known A inv below
    · exact rest A inv x pos sparse ⟨resid,known⟩ below

private theorem estimate : WidePaidDiophantine.CZRational23 :=
  WidePaidInfinitude.integer_estimate_of_CZ CorvajaZannier.rational23

theorem induction_iff : Total ↔ Complete Remaining :=
  OriginalRemainingPairAlternative.total_iff_complete (TriplingFullHorizonResidual.r4_iff_collatz.trans restricted)

/-- The terminal is a member of the previous open set and its original
contact has minimum total clock 602. Every preceding label is sparse
and belongs to the same binary phase by the definition of the run. -/
theorem cofinal (k L : ℕ) : ∃ P Z : ℕ, L < Z ∧ Run k P Z ∧ S Z ∧
    OriginalMixedReducedInduction.Remaining Z ∧ ¬Remaining Z ∧
    (∀ i j : ℕ, i+j ≤ 602 → (T^[i] Z=T^[j] (upper Z) ↔ i=301 ∧ j=301)) ∧
    (196609*Z ≤ P ↔ 4 ≤ k) := by
  obtain ⟨P,Z,big,run,res⟩:=OriginalRepeatingMeetingTerminal.cofinal estimate k (max L (2*3^(2*clock)))
  have last:=run.last
  have positive:=(le_max_right L _).trans_lt big
  exact ⟨P,Z,(le_max_left L _).trans_lt big,run,(OriginalRepeatingMeetingChains.label last).1,
    ⟨res,outside last.1.1⟩,fun rem=>rem.2 (.inr last.1.1),
    fun _ _ bound=>OriginalRepeatingMeetingExact.optimal last.1.1 positive bound,
    OriginalRepeatingMeetingTariff.price_iff run⟩

#print axioms outside
#print axioms retained_gates
#print axioms induction_iff
#print axioms cofinal
end CollatzConjecture.OriginalRepeatableOriginalPairs
