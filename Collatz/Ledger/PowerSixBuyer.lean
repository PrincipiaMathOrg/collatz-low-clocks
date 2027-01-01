import Collatz.Ledger.PowerSixBand
import Collatz.Ledger.PowerNineComponent
import Collatz.Ledger.Row314CommonSparse
import Collatz.Community.Ledger.OneFamilyPaperSourceRule
import Collatz.Community.Ledger.OneFamilyPaperRequestBounds

/-!
# Sixfold comparisons priced at each of three actual callers

Choose the short table or any of the three fixed-class tables afresh at
each caller. Each test uses its own rank's interval. No comparison between
the well-founded orders is assumed.
-/
namespace CollatzConjecture.PowerSixBuyer
open PowerSixBand (ListAt WitnessAt First Pending first)
open PowerPairTransfer (Inv)
open PowerThirtySecondRank (Demand rank)
open PowerHeightSlice (buyer)
open Row314CommonRank (Below)
open Row314CriticalTransfer (Valid)
open Row314CommonSparse (Needed cost)
open Row314CriticalOriginal (L)
open OneFamilyChainEndToEnd (V S_mod_nine)
open TriplingMersenneSupport (S)
open ThreeLowPairRank (Q)
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed
set_option maxRecDepth 65000
set_option maxHeartbeats 92000000
set_option exponentiation.threshold 8192

variable {m n u c B M b k : ℕ} {P : ℕ → Prop}

def Within (b k M c u : ℕ) :=
  0 < u ∧ u ≤ c*M ∧ Pending c u ∧
    ∀ i, b < k*shortcutStep^[i] (6*u+1) ∧ u ≤ c*shortcutStep^[i] (6*u+1)

def Menu (P : ℕ → Prop) (b k M : ℕ) :=
  (∀ u, u%2=1 → Within b k M 8 u → P u → P (6*u+1)) ∨
  (∃ r < 3, ∀ u, u%6=2*r+1 → Within b k M 512 u → P u → P (6*u+1))

theorem within (p : b < k*m) (t : m ≤ M) (w : WitnessAt P c m u) :
    Within b k M c u :=
  ⟨w.low, w.price.trans (Nat.mul_le_mul_left _ t),w.pending,fun i =>
    ⟨p.trans_le (Nat.mul_le_mul_left _ (w.persist i)),
      w.price.trans (Nat.mul_le_mul_left _ (w.persist i))⟩⟩

theorem unpaid (h : ListAt P m) (p : b < k*m) (t : m ≤ M) : ¬Menu P b k M := by
  rintro (l|⟨r,a,d⟩)
  · obtain ⟨u,g,f⟩:=h.cheap
    exact f.no (l u g (within p t f) f.yes)
  obtain ⟨u,g,f⟩:=h.classes r a
  exact f.no (d u g (within p t f) f.yes)

theorem raw (inv : Inv P) (one : P 1) (pos : 0 < B) (bad : ¬Q P B) :
    ∃ m ≤ 9*B-1, ListAt P m := by
  by_cases a : P B
  · obtain ⟨m,t,h⟩:=first one (show 0 < 9*B-1 by omega)
      (fun z => bad (iff_of_true a z))
    exact ⟨m,t,h.gather inv⟩
  obtain ⟨m,t,h⟩:=first one pos a
  exact ⟨m,by omega,h.gather inv⟩

theorem at_three (inv : Inv P) (one : P 1) (d : Demand (buyer n))
    (low : Below rank P (buyer n)) (bad : ¬Q P (buyer n)) :
    ∃ m, ListAt P m ∧ buyer n < 2^4700*m ∧ m ≤ 8084+19683*n ∧
      (¬P (899+2187*n) → m ≤ 899+2187*n) := by
  have f : ¬(P (899+2187*n) ↔ P (8084+19683*n)) :=
    fun z => bad ((PowerThirtySecondRank.normalize inv n).mpr z)
  have g : ∃ m ≤ 8084+19683*n, First P m := by
    by_cases a : P (899+2187*n)
    · exact first one (by omega) (fun z => f (iff_of_true a z))
    obtain ⟨m,h,t⟩:=first one (by omega) a
    exact ⟨m,by omega,t⟩
  obtain ⟨m,t,h⟩:=g
  have hi:=h.high
  refine ⟨m,h.gather inv,PowerNineComponent.bound inv one (by omega) h.missing d low,t,?_⟩
  intro l
  by_contra! e
  exact l (h.earlier _ (by omega) e)

theorem short_three (inv : Inv P) (one : P 1) (d : Demand (buyer n))
    (low : Below rank P (buyer n)) (bad : ¬Q P (buyer n)) :
    ∃ u, u%2=1 ∧ Within (buyer n) (2^4700) (8084+19683*n) 8 u ∧
      u < 9*buyer n ∧ (¬P (899+2187*n) → u < buyer n) ∧ P u ∧ ¬P (6*u+1) := by
  obtain ⟨m,q,p,t,g⟩:=at_three inv one d low bad
  obtain ⟨u,a,h⟩:=q.cheap
  have b:=h.price
  refine ⟨u,a,within p t h,?_,?_,h.yes,h.no⟩
  · unfold buyer
    omega
  intro z
  have:=g z
  unfold buyer
  omega

theorem at_common (inv : Inv P) (one : P 1) (pos : 0 < B)
    (low : Below cost P B) (bad : ¬Q P B) :
    ∃ m ≤ 9*B-1, ListAt P m ∧ cost B < (1917*(L*1729))*m := by
  obtain ⟨m,t,h⟩:=raw inv one pos bad
  have a:=h.high
  refine ⟨m,t,h,?_⟩
  by_contra! z
  rw [Nat.mul_assoc, Nat.mul_assoc] at z
  exact h.missing ((Row314CommonSparse.interval inv low (by omega) z).mpr one)

theorem at_one (inv : Inv P) (one : P 1) (pos : 0 < B) (s : S B)
    (low : TriplingAgreementBelowWith V P B) (bad : ¬Q P B) :
    ∃ m ≤ 9*B-1, ListAt P m ∧ B < 196609*m := by
  obtain ⟨m,t,h⟩:=raw inv one pos bad
  have a:=h.high
  refine ⟨m,t,h,?_⟩
  by_contra! z
  have cash : 196609*m ≤ V B := by
    have e : V B = B := TriplingOneFamilySparseRequests.rank_at_sparse s
    rwa [e]
  exact h.missing ((TriplingOneFamilySparseRequests.interval
    OneFamilyPaperSourceRule.sourceRule_paperRequests
    OneFamilyPaperRequestBounds.paper_ray_bounds inv low (by omega) cash).mpr one)

theorem ready (h : NoNontrivialCycle ∧ NoDivergentOrbit) :
    Menu ReachesOne b k M :=
  .inl (fun _ _ _ _ => collatz_of_open_steps h.1 h.2 _ (by omega))

theorem three_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
    ∀ n, Demand (buyer n) → Below rank ReachesOne (buyer n) →
      Menu ReachesOne (buyer n) (2^4700) (8084+19683*n) := by
  refine ⟨fun h _ _ _ => ready h,?_⟩
  intro h
  apply PowerThirtySecondRank.open_steps_iff.mpr
  intro B d l
  have u:=PowerThirtySecondRank.residue (PowerThirtySecondRank.exact_demand.mpr d)
  obtain ⟨n,rfl⟩ : ∃ n, B=buyer n := ⟨B/18432,by unfold buyer;omega⟩
  by_contra z
  obtain ⟨m,q,p,t,_⟩:=at_three invariant ⟨0,rfl⟩ d l z
  exact unpaid q p t (h n d l)

theorem common_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
    ∀ B, Valid B → Needed B → Below cost ReachesOne B →
      Menu ReachesOne (cost B) (1917*(L*1729)) (9*B-1) := by
  refine ⟨fun h _ _ _ _ => ready h,?_⟩
  intro h
  apply Row314CommonSparse.open_steps_iff.mpr
  intro B v d l
  by_contra z
  obtain ⟨m,t,q,p⟩:=at_common invariant ⟨0,rfl⟩ v.1 l z
  exact unpaid q p t (h B v d l)

theorem one_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
    ∀ B, 0 < B → S B → TriplingAgreementBelowWith V ReachesOne B →
      Menu ReachesOne B 196609 (9*B-1) := by
  refine ⟨fun h _ _ _ _ => ready h,?_⟩
  intro h
  apply open_steps_of_collatz
  apply OneFamilyPaperSourceRule.reachesOne_of_S
  intro B p s
  apply OneFamilyPaperSourceRule.agreement_of_S invariant _ p (S_mod_nine s)
  intro b v q l
  by_contra z
  obtain ⟨m,t,a,d⟩:=at_one invariant ⟨0,rfl⟩ v q l z
  exact unpaid a d t (h b v q l)

#print axioms within
#print axioms unpaid
#print axioms raw
#print axioms at_three
#print axioms short_three
#print axioms at_common
#print axioms at_one
#print axioms ready
#print axioms three_iff
#print axioms common_iff
#print axioms one_iff
end CollatzConjecture.PowerSixBuyer
