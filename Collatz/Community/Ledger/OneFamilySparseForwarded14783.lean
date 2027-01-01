import Collatz.Community.Ledger.OneFamilySparseForwardedRay

namespace CollatzConjecture.OneFamilySparseForwarded14783
open OneFamilySparseForwardedRay
open OneFamilyChainEndToEnd (V)
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

def first : ℕ := 1984929365749573883863833979978
def period : ℕ := 2^4*3^61
def buyer (j : ℕ) := first+period*j
abbrev Hit (B : ℕ) := Selected B first 4 61

/-- Both physical senders at their own clocks, priced relative to the raw buyer. -/
def receipt : Certificate first period where
  positive := by decide +kernel
  lower := {
    sender := 7075863393454631436681215
    increment := 7253554917687775048237056
    senderClock := 80
    targetClock := 3
    positive := by decide +kernel
    price := by decide +kernel
    price_step := by decide +kernel
    sender_mod := by decide +kernel
    target_mod := by decide +kernel
    meet := by decide +kernel
    same_slope := by decide +kernel }
  upper := {
    sender := 9434484524606175248908287
    increment := 9671406556917033397649408
    senderClock := 82
    targetClock := 3
    positive := by decide +kernel
    price := by decide +kernel
    price_step := by decide +kernel
    sender_mod := by decide +kernel
    target_mod := by decide +kernel
    meet := by decide +kernel
    same_slope := by decide +kernel }

theorem original (j : ℕ) {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith V P (buyer j)) :
    TriplingOneFamilySparseRequests.Q P (buyer j) := receipt.original j inv below

theorem at_guarded : buyer 5=12158807351801462727294497948218 := by decide +kernel

theorem exact (B : ℕ) : Hit B ↔ ∃ j, B=buyer j := exact_support B first 4 61

theorem paid {B : ℕ} (hit : Hit B) {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith V P B) : TriplingOneFamilySparseRequests.Q P B :=
  coefficient_paid receipt hit inv below

#print axioms receipt
#print axioms original
#print axioms at_guarded
#print axioms exact
#print axioms paid
end CollatzConjecture.OneFamilySparseForwarded14783
