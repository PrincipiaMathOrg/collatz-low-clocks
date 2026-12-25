import Collatz.Community.Ledger.Rise170TableDischarge
import Collatz.Community.Ledger.ThreeRise76

/-! Substitute the existing MID05 row into the latest fixed170 consumer.
The original Paper206Prefix, inverse-cylinder, row-checker and all imported
authors retain their mathematics and credit. GPT-6.1-Sol.
This removes one rise-row premise, not Growth or finite convergence. -/
namespace CollatzConjecture.Rise170ThreeRise76
open Finset HeavyCyclic ActualTrueTrough HercherFloor
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
noncomputable section

def proved : List Paper206Prefix.Row :=
  (3,76,87) :: Rise170TableDischarge.proved

def RemainingRows (w : List ℕ) [NeZero (heavy w).card] : Prop :=
  ∀ R ∈ Paper206Prefix.grid206, R ∉ proved →
    ∀ (s : Fin (heavy w).card) (j : ℕ), height w s j ≤ R.2.1 →
      (∑ i ∈ range R.1, rise w s (j+i)) ≤ R.2.2

theorem old_remaining_of_remaining (w : List ℕ) [NeZero (heavy w).card]
    (ha : ∀ a ∈ w, 0<a) (hd : 0<cycleDenominator w)
    (hi : (cycleRoot w).den=1) (remaining : RemainingRows w) :
    Rise170TableDischarge.RemainingRows w := by
  intro R hR hold s j hh
  by_cases h76 : R = (3,76,87)
  · subst R
    exact ThreeRise76.of_height w ha hd hi s j hh
  · exact remaining R hR
      (by simpa only [proved,List.mem_cons,not_or] using And.intro h76 hold) s j hh

/-- The fixed170 theorem now needs114 residual rows instead of115.
The same actual Growth and F71 hypotheses are deliberately retained. -/
theorem at_least_170
    (verified : ∀ n : ℕ, 0<n → n<2^71 → ReachesOne n)
    (w : List ℕ) [NeZero (heavy w).card] (ha : ∀ a ∈ w, 0<a)
    (hd : 0<cycleDenominator w) (hi : (cycleRoot w).den=1)
    (hne : cycleRoot w≠1) (growth : Paper206Prefix.Growth w)
    (remaining : RemainingRows w) :
    170 ≤ w.countP (fun a => decide (2≤a)) :=
  Rise170TableDischarge.at_least_170 w ha hd hi verified hne growth
    (old_remaining_of_remaining w ha hd hi remaining)

theorem remaining_row_count :
    (Paper206Prefix.grid206.filter fun r => decide (r ∉ proved)).length=114 := by
  decide +kernel

#print axioms old_remaining_of_remaining
#print axioms at_least_170
#print axioms remaining_row_count
end
end CollatzConjecture.Rise170ThreeRise76
