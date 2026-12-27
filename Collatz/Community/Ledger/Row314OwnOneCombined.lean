import Collatz.Community.Ledger.Row314OwnOneSwapsWide
import Collatz.Community.Ledger.Row314OwnOneSynchronized

namespace CollatzConjecture.Row314OwnOneCombined
open ThreeLowPairRank (Q)
open ThreeHeightSixGateCertificates (value)
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed

/-- All existing guards and the widened crossed-arm exclusion. -/
def Guard (h : ℕ) : Prop :=
  Row314CommonRank.Guard h ∧ h%8 ≠ 5 ∧ h%16 ≠ 1 ∧ h%32 ≠ 9 ∧ h%32768 ≠ 20871 ∧
  ¬ Row314OwnOneSwapsWide.Covered h

def Remaining (L : ℕ) (P : ℕ → Prop) : Prop :=
  ∀ h, Guard h → ¬ Row314OwnOneSynchronized.Covered h →
    TriplingAgreementBelowWith (Row314OwnThreeFourFive.weight L) P (82+288*h) → Q P (82+288*h)

private theorem pack_guards (L : ℕ) (P : ℕ → Prop) :
    Row314OwnOneSwapsWide.Remaining L P ↔
      (∀ h, Guard h → TriplingAgreementBelowWith (Row314OwnThreeFourFive.weight L) P (82+288*h) → Q P (82+288*h)) := by
  constructor
  · intro openRows h guard below
    obtain ⟨live,h3,h4,h5,special,miss⟩ := guard
    exact openRows h live h3 h4 h5 special miss below
  · intro openRows h live h3 h4 h5 special miss below
    exact openRows h ⟨live,h3,h4,h5,special,miss⟩ below

theorem open_steps_iff_remaining {L : ℕ} (big : 2^77 < L) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining L ReachesOne :=
  (Row314OwnOneSwapsWide.open_steps_iff_remaining big).trans
    ((pack_guards L ReachesOne).trans (Row314OwnOneSynchronized.hosted_callback_iff invariant L Guard))

private def admits (B : ℕ) (r : Row314OwnOneSwaps.Receipt) : Prop :=
  r.caller.constant ≤ B ∧ (B-r.caller.constant)%r.caller.slope=0

private instance (B : ℕ) (r : Row314OwnOneSwaps.Receipt) : Decidable (admits B r) := by
  unfold admits
  infer_instance

theorem new_sample : Row314OwnOneSynchronized.Covered 73842 ∧ ¬ Row314OwnOneSwapsWide.Covered 73842 := by
  constructor
  · simpa only [Nat.mul_zero, Nat.add_zero] using Row314OwnOneSynchronized.first_family 0
  · rintro ⟨r,mem,t,eq⟩
    have noMatches : Row314OwnOneSwapsWide.receipts.all
        (fun r => decide (¬ admits 21266578 r)) = true := by decide +kernel
    have miss := of_decide_eq_true (List.all_eq_true.mp noMatches r mem)
    apply miss
    unfold admits
    change 21266578 = value r.caller t at eq
    rw [eq]
    change r.caller.constant ≤ r.caller.constant+r.caller.slope*t ∧
      (r.caller.constant+r.caller.slope*t-r.caller.constant)%r.caller.slope=0
    constructor
    · omega
    · rw [Nat.add_sub_cancel_left, Nat.mul_mod_right]

#print axioms open_steps_iff_remaining
#print axioms new_sample
end CollatzConjecture.Row314OwnOneCombined
