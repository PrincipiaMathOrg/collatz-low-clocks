import Collatz.Community.Ledger.OneFamilySparsePositiveClock

namespace CollatzConjecture.OneFamilySparsePositiveClockClient

open OneFamilySparsePositiveClock (buyer donor)
open OneFamilyChainEndToEnd (V)
open TriplingMersenneSupport (S paperRequests)
open TriplingOneFamilySparseRequests (Q)

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

theorem named_contacts (t : ℕ) :
    shortcutStep^[136] (9 * (5004055690642 + 2972033482752 *
      (3546077949256941060454201257694105 + 2^116*t)) - 1) = buyer t ∧
    shortcutStep^[139] (5004055690642 + 2972033482752 *
      (3546077949256941060454201257694105 + 2^116*t)) = shortcutStep^[3] (9 * buyer t - 1) :=
  OneFamilySparsePositiveClock.contacts t

theorem original_residual : OneFamilyResidual.StepOn
    (fun c => TriplingFullHorizonResidual.Residual4 c ∧
      ∃ t : ℕ, c = 10 + 144 * (144332552011989380689085012399465558762046112928614 + 3^108 * t)) :=
  OneFamilySparsePositiveClock.residual_step

private def q0 : TriplingOneFamilySparseRequests.RequestRay := ⟨615, 576, 154, 144⟩

theorem concrete_retained : S (buyer 26213) := by
  have member : q0 ∈ paperRequests :=
    List.mem_of_getElem? (show paperRequests[0]? = some q0 from rfl)
  change TriplingOneFamilySparseRequests.sparse Nat.size paperRequests
    (TriplingOneFamilySparseRequests.parent q0 88636570561723237616610584540830217259972762141419258106) = true
  apply TriplingOneFamilySparseRequests.sparse_of_request member (by decide) (by decide)
  decide +kernel

theorem concrete_purchase {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith V P 12763666160888146216791924173879551285436077748364373167418) : Q P 12763666160888146216791924173879551285436077748364373167418 :=
  OneFamilySparsePositiveClock.purchase 26213 inv concrete_retained below

end CollatzConjecture.OneFamilySparsePositiveClockClient
