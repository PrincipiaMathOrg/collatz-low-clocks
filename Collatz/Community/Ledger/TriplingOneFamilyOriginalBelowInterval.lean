import Collatz.Community.Ledger.TriplingClockTwoNineVerified

/-! A small interval paid by one original Below hypothesis.

The accepted Nine interval is applied at the synthetic identity rank and
synthetic parent 38*x+1.  Only admitted comparison parents are transported
from this synthetic Below to the SAME original Below(V,P,B).  No source-local
one-family certificate, replacement rank, or new induction parent is assumed.
-/

namespace CollatzConjecture.TriplingOneFamilyOriginalBelowInterval

/-- Identity prices every permitted affine helper at its numerical value. -/
theorem identity_prices (marks : List (ℕ × ℕ)) :
    TriplingChargedClassRank.Prices marks id := by
  intro _ _ _
  exact le_rfl

/-- The only price cap needed is on positive admitted comparison parents. -/
def AdmittedPriceCap (V : ℕ → ℕ) (L : ℕ) : Prop :=
  ∀ c, 0<c → c%9=1 → V c≤L*c

/-- Transport an entire synthetic identity Below using the original parent B.
The target comparison keeps its positive/admitted restrictions unchanged. -/
theorem synthetic_below {P : ℕ → Prop} {V : ℕ → ℕ} {L B N : ℕ}
    (cap : AdmittedPriceCap V L)
    (below : TriplingAgreementBelowWith V P B) (paid : L*N<V B) :
    TriplingAgreementBelowWith id P (N+1) := by
  intro c positive admitted smaller
  apply below c positive admitted
  have bound : c≤N := by change c<N+1 at smaller; omega
  exact (cap c positive admitted).trans_lt
    ((Nat.mul_le_mul_left L bound).trans_lt paid)

/-- The accepted M9 interval at id supplies P x from the original V budget.
The hypothesis is strict and includes the complete factor 38*L. -/
theorem interval_of_original_budget {P : ℕ → Prop} {V : ℕ → ℕ} {L B x : ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n))
    (cap : AdmittedPriceCap V L)
    (below : TriplingAgreementBelowWith V P B)
    (positive : 0<x) (paid : 38*L*x<V B) : P x ↔ P 1 := by
  have fee : L*(38*x)<V B := by simpa only [Nat.mul_left_comm,Nat.mul_assoc] using paid
  have synthetic := synthetic_below cap below fee
  exact TriplingClockTwoNineVerified.interval (V:=id) hp
    (identity_prices TriplingClockTwoNine.marks) synthetic positive
    (by change 38*x<38*x+1; omega)

/-- A numerical budget below B suffices whenever B≤V(B), still with the
original Below at B.  No admissibility assumption on B itself is needed. -/
theorem interval_of_original_parent {P : ℕ → Prop} {V : ℕ → ℕ} {L B x : ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n))
    (cap : AdmittedPriceCap V L) (floor : B≤V B)
    (below : TriplingAgreementBelowWith V P B)
    (positive : 0<x) (paid : 38*L*x<B) : P x ↔ P 1 :=
  interval_of_original_budget hp cap below positive (paid.trans_le floor)

/-- The advertised one-family interval price, with L=9*196609. -/
theorem one_family_interval {P : ℕ → Prop} {V : ℕ → ℕ} {B x : ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n))
    (cap : ∀ c, V c≤1769481*c) (floor : B≤V B)
    (below : TriplingAgreementBelowWith V P B)
    (positive : 0<x) (paid : 38*1769481*x<B) : P x ↔ P 1 :=
  interval_of_original_parent hp (fun c _ _ => cap c) floor below positive paid

/-- Receiver-facing interval callback.  The original Below appears once. -/
theorem one_family_low {P : ℕ → Prop} {V : ℕ → ℕ} {B : ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n))
    (cap : ∀ c, V c≤1769481*c) (floor : B≤V B)
    (below : TriplingAgreementBelowWith V P B) :
    ∀ x, 0<x → 38*1769481*x<B → (P x ↔ P 1) :=
  fun _ positive paid => one_family_interval hp cap floor below positive paid

#print axioms identity_prices
#print axioms synthetic_below
#print axioms interval_of_original_budget
#print axioms interval_of_original_parent
#print axioms one_family_interval
#print axioms one_family_low

end CollatzConjecture.TriplingOneFamilyOriginalBelowInterval
