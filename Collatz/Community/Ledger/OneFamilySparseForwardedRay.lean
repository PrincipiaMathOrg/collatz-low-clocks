import Collatz.Community.Ledger.OneFamilySparse2828PairedCentres
import Collatz.Community.Ledger.Row314CofactorCharge

namespace CollatzConjecture.OneFamilySparseForwardedRay
open OneFamilyChainEndToEnd (V)
open TriplingOneFamilySparseRequests (Q)
open OneFamilyResidual (StepOn)
open TriplingFullHorizonResidual (Residual4)
open HeightOneJacobiChargeSeries (observed atCharge)

/-- A positive earlier sender at the raw buyer's tariff meeting one forwarded endpoint
on a whole arithmetic progression, including its first buyer. -/
structure Port (b d target stride : ℕ) where
  sender : ℕ
  increment : ℕ
  senderClock : ℕ
  targetClock : ℕ
  positive : 0 < sender
  price : 196609*sender < b
  price_step : 196609*increment ≤ d
  sender_mod : 2^senderClock ∣ increment
  target_mod : 2^targetClock ∣ stride
  meet : shortcutStep^[senderClock] sender = shortcutStep^[targetClock] target
  same_slope : shortcutSlope senderClock sender*(increment/2^senderClock) =
    shortcutSlope targetClock target*(stride/2^targetClock)

private theorem affine (a d h j : ℕ) (hd : 2^h ∣ d) :
    shortcutStep^[h] (a+d*j)=shortcutStep^[h] a+shortcutSlope h a*(d/2^h)*j := by
  obtain ⟨s,rfl⟩ := hd
  rw [Nat.mul_assoc,shortcutIterate_add_pow,Nat.mul_div_cancel_left _ (Nat.pow_pos (by decide))]
  rw [Nat.mul_assoc]

private theorem along {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) :
    ∀ h x, P x ↔ P (shortcutStep^[h] x)
  | 0, _ => Iff.rfl
  | h+1, x => by rw [Function.iterate_succ_apply]; exact (inv x).trans (along inv h _)

theorem Port.pay {b d target stride : ℕ} (w : Port b d target stride) (j : ℕ)
    {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith V P (b+d*j)) : P (target+stride*j) ↔ P 1 := by
  have meet : shortcutStep^[w.senderClock] (w.sender+w.increment*j) =
      shortcutStep^[w.targetClock] (target+stride*j) := by
    rw [affine _ _ _ _ w.sender_mod,affine _ _ _ _ w.target_mod,w.meet,w.same_slope]
  have cash : 196609*(w.sender+w.increment*j) ≤ b+d*j := by
    rw [Nat.mul_add, ←Nat.mul_assoc]
    exact Nat.add_le_add (Nat.le_of_lt w.price) (Nat.mul_le_mul_right j w.price_step)
  have rank : b+d*j ≤ V (b+d*j) := by unfold V TriplingOneFamilySparseRequests.rank; split <;> omega
  have atOne := TriplingOneFamilySparseRequests.interval (fuel:=Nat.size)
    OneFamilyPaperSourceRule.sourceRule_paperRequests OneFamilyPaperRequestBounds.paper_ray_bounds
    inv below (lt_of_lt_of_le w.positive (Nat.le_add_right _ _)) (cash.trans rank)
  have lower := along inv w.senderClock (w.sender+w.increment*j)
  rw [meet] at lower
  exact (along inv w.targetClock _).trans (lower.symm.trans atOne)

/-- The two ports pay at the same original buyer and may use different clocks. -/
structure Certificate (b d : ℕ) where
  positive : 0<b
  lower : Port b d b d
  upper : Port b d (9*b-1) (9*d)

theorem Certificate.original {b d} (c : Certificate b d) (j : ℕ)
    {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith V P (b+d*j)) : Q P (b+d*j) := by
  have eqn : 9*(b+d*j)-1 = 9*b-1+(9*d)*j := by
    have := c.positive
    rw [Nat.mul_add, ←Nat.mul_assoc]; omega
  change P (b+d*j) ↔ P (9*(b+d*j)-1)
  rw [eqn]
  exact (c.lower.pay j inv below).trans (c.upper.pay j inv below).symm

def Selected (B b a e : ℕ) := observed (PowerSeries.coeff B (atCharge b)) (2^a*3^e)

theorem exact_support (B b a e : ℕ) : Selected B b a e ↔ ∃ j, B=b+(2^a*3^e)*j := by
  rw [Selected,HeightOneJacobiChargeSeries.observed_iff,HeightOneBuyerCoefficient.selected_iff]

theorem coefficient_paid {B b a e : ℕ} (c : Certificate b (2^a*3^e)) (hit : Selected B b a e)
    {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) (below : TriplingAgreementBelowWith V P B) : Q P B := by
  obtain ⟨j,rfl⟩ := (exact_support _ _ _ _).mp hit
  exact c.original j inv below

def Licensed (B : ℕ) := ∃ b a e, Nonempty (Certificate b (2^a*3^e)) ∧ Selected B b a e

theorem remaining_iff : StepOn Residual4 ↔ StepOn (fun B => Residual4 B ∧ ¬Licensed B) := by
  constructor
  · intro full P inv B pos live hr below
    exact full P inv B pos live hr.1 below
  · intro rest P inv B pos live hr below
    by_cases tag : Licensed B
    · obtain ⟨b,a,e,⟨c⟩,hit⟩ := tag
      exact coefficient_paid c hit inv below
    · exact rest P inv B pos live ⟨hr,tag⟩ below

#print axioms exact_support
#print axioms coefficient_paid
#print axioms remaining_iff
end CollatzConjecture.OneFamilySparseForwardedRay
