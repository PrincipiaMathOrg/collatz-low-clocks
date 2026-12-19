import Collatz.Community.Ledger.OneFamilyRequestStrideCensus
import Collatz.Community.Ledger.OneFamilyLateSignedUpper

namespace CollatzConjecture.OneFamilyRequestPortPurchase
open TriplingMersenneSupport (S paperRequests)
open TriplingOneFamilySparseRequests (RequestRay source parent Q)
open OneFamilyChainEndToEnd (V label_iterate)
open OneFamilyRequestStrideCensus (full_rate)

/-- A forward visit to an affordable state, or a meeting with the already funded issuer. -/
def Port (B N X : ℕ) : Prop :=
  (∃ i j : ℕ, shortcutStep^[i] X = shortcutStep^[j] N) ∨
  (∃ i : ℕ, 0 < shortcutStep^[i] X ∧ 196609*shortcutStep^[i] X ≤ B)

private theorem cash {P : ℕ → Prop} {B z : ℕ} (hit : S B)
    (inv : ∀ n, P n ↔ P (shortcutStep n)) (below : TriplingAgreementBelowWith V P B)
    (pos : 0 < z) (cost : 196609*z ≤ B) : P z ↔ P 1 :=
  TriplingOneFamilySparseRequests.interval OneFamilyPaperSourceRule.sourceRule_paperRequests
    OneFamilyPaperRequestBounds.paper_ray_bounds inv below pos
    (cost.trans_eq (TriplingOneFamilySparseRequests.rank_at_sparse (K := 196609) hit).symm)

private theorem priced {N B w : ℕ} (rate : 27*N < 128*B)
    (band : 3^40*(w+1) ≤ 3*N+1) : 0 < 2^40*(w+1)-1 ∧ 3*196609*(2^40*(w+1)-1) < B := by
  change 12157665459056928801*(w+1) ≤ 3*N+1 at band
  change 0 < 1099511627776*(w+1)-1 ∧ 589827*(1099511627776*(w+1)-1) < B
  omega

/-- Original price and original interval at an arbitrary paper row, using its source as receiver. -/
theorem source_paid {r : RequestRay} (mem : r ∈ paperRequests) {t h e d z w : ℕ}
    (head : shortcutStep^[h] (source r t)+1 = 2^e*z)
    (tail : 3^e*z = 2^d*(2^76-6329+2^76*w)+1)
    (band : 3^40*(w+1) ≤ 3*source r t+1)
    {P : ℕ → Prop} (hit : S (parent r t)) (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith V P (parent r t)) : P (source r t) ↔ P 1 := by
  obtain ⟨pos,cost⟩ := priced (full_rate mem t) band
  have eq := OneFamilyLateSignedUpper.frontier_meeting head tail
  have budget : 196609*(2^40*(w+1)-1) ≤ parent r t :=
    (Nat.le_mul_of_pos_left _ (by decide : 0 < 3)).trans (by simpa only [Nat.mul_assoc] using cost.le)
  exact (label_iterate inv (76+(d+(e+h))) (source r t)).trans
    ((Iff.of_eq (congrArg P eq)).trans ((label_iterate inv 40 _).symm.trans
      (cash hit inv below pos budget)))

/-- Both raw ports may use different funded alternatives at the same original wallet. -/
theorem compare {P : ℕ → Prop} {N B : ℕ} (hit : S B)
    (inv : ∀ n, P n ↔ P (shortcutStep n)) (below : TriplingAgreementBelowWith V P B)
    (funded : P N ↔ P 1) (lower : Port B N B) (upper : Port B N (9*B-1)) : Q P B := by
  have pay {x : ℕ} : Port B N x → (P x ↔ P 1) := by
    rintro (⟨i,j,eq⟩ | ⟨i,pos,cost⟩)
    · exact (label_iterate inv i x).trans ((Iff.of_eq (congrArg P eq)).trans
        ((label_iterate inv j N).symm.trans funded))
    · exact (label_iterate inv i x).trans (cash hit inv below pos cost)
  exact (pay lower).trans (pay upper).symm

/-- A finite certificate on one of the genuine table rows. -/
def Certified (B : ℕ) : Prop :=
  ∃ r ∈ paperRequests, ∃ t h e d z w : ℕ, parent r t = B ∧
    shortcutStep^[h] (source r t)+1 = 2^e*z ∧
    3^e*z = 2^d*(2^76-6329+2^76*w)+1 ∧ 3^40*(w+1) ≤ 3*source r t+1 ∧
    Port B (source r t) B ∧ Port B (source r t) (9*B-1)

theorem step_on : OneFamilyResidual.StepOn Certified := by
  intro P inv B _ hit chart below
  obtain ⟨r,mem,t,h,e,d,z,w,rfl,head,tail,band,lo,hi⟩ := chart
  exact compare hit inv below (source_paid mem head tail band hit inv below) lo hi

end CollatzConjecture.OneFamilyRequestPortPurchase
