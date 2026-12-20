import Collatz.Ledger.PowerSixFunds

/-!
# A single one-way obligation under the original buyer

Each earlier target and each earlier index already has the positive label.
A path through previous comparisons cannot improve on its first contact
with the paid set. Only direct bounded meetings need to be tested.
-/
namespace CollatzConjecture.PowerSixSingle
open PowerSixGraph (Meet meet Funds funds)
open PowerSixPrice (three sparse)
open PowerSixBand (First)
open PowerSixFunds (Bought buy floor slow)
open PowerSixTriple (forward source)
open PowerHitMoment (Quick)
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

variable {H : ℕ → ℕ} {h : ℕ}

def Screen (b k h u : ℕ) : Prop :=
  u%2=1 ∧ u%8≠3 ∧ ¬9 ∣ u+1 ∧ ¬Quick 2 (6*u+1) ∧
  (∀ i ≤ h, let z:=shortcutStep^[i] (6*u+1)
    b < k*z ∧ (6*u+1≤z ∨ (z%36=23 ∧ 9*u+1≤2*z))) ∧
  ∀ x, (Bought u x ∨ (0 < x ∧ k*x ≤ b)) → ¬Meet h (6*u+1) x

def Solve (H : ℕ → ℕ) (P : ℕ → Prop) (b k M : ℕ) : Prop :=
  ∀ u, 3*u≤M → PowerSixOrder.Below P u → Screen b k (H u) u → P (6*u+1)

theorem least (inv : Inv P) (f : First P m) :
    ∃ u, 3*u ≤ m ∧ u%2=1 ∧ PowerSixOrder.Below P u ∧ ¬P (6*u+1) := by
  classical
  obtain ⟨n,o,t,_,z⟩:=forward inv f
  have e : ∃ v, v%2=1 ∧ ¬P (6*v+1) := ⟨n,o,z⟩
  have r:=Nat.find_min' e (show n%2=1 ∧ ¬P (6*n+1) from ⟨o,z⟩)
  obtain ⟨a,b⟩:=Nat.find_spec e
  refine ⟨Nat.find e,by omega,a,?_,b⟩
  intro j p l
  refine iff_of_true (f.earlier _ (by omega) (by omega)) ?_
  by_contra h
  exact Nat.find_min e l ⟨p,h⟩

theorem screen (inv : Inv P) (one : P 1) (a : Funds P b k)
    (lo : PowerSixOrder.Below P u) (o : u%2=1) (no : ¬P (6*u+1)) :
    Screen b k h u := by
  refine ⟨o,fun e => no (PowerSixFunds.three_eight inv one lo e),
    fun e => no (PowerSixTriple.ninth inv one lo o e),slow inv one lo o no,?_,?_⟩
  · intro i _
    exact ⟨(PowerSixGraph.unavoidable inv one lo a (by omega) no i).1,
      PowerSixFunds.floor inv one lo no i⟩
  intro x s g
  apply no
  apply (meet inv g).mpr
  rcases s with j|⟨p,l⟩
  · exact buy inv one lo j
  by_contra z
  exact (a _ p z).not_ge l

theorem cut (inv : Inv P) (f : First P m) (p : b < k*m) (H : ℕ → ℕ) :
    ∃ u, 3*u ≤ m ∧ PowerSixOrder.Below P u ∧ Screen b k (H u) u ∧
       P u ∧ ¬P (6*u+1) := by
  have one:=f.earlier 1 (by decide) f.high
  obtain ⟨u,l,o,r,z⟩:=least inv f
  exact ⟨u,l,r,screen inv one (funds f p) r o z,source inv one r (by omega),z⟩

theorem below (inv : Inv P) (one : P 1) (d : Demand (buyer n))
    (low : Below rank P (buyer n)) (bad : ¬Q P (buyer n)) (H : ℕ → ℕ) :
    ∃ u, PowerSixOrder.Below P u ∧ Screen (buyer n) (2^4700) (H u) u ∧
      P u ∧ ¬P (6*u+1) ∧ 1024*u < 243*buyer n ∧
      (¬P (899+2187*n) → 512*u < 9*buyer n) := by
  obtain ⟨m,f,p,_,_⟩:=PowerSixBuyer.at_three inv one d low bad
  obtain ⟨v,w⟩:=three inv f.toFirst bad
  obtain ⟨u,t,l,s,y,z⟩:=cut inv f.toFirst p H
  refine ⟨u,l,s,y,z,?_,?_⟩
  · unfold buyer
    omega
  intro a
  have:=w a
  unfold buyer
  omega

theorem unmet (inv : Inv P) (f : First P m) (p : b < k*m)
    (t : m≤M) : ¬Solve H P b k M := by
  obtain ⟨u,s,l,g,_,z⟩:=cut inv f p H
  exact fun j => z (j u (s.trans t) l g)

theorem ready (h : NoNontrivialCycle ∧ NoDivergentOrbit) :
    Solve H ReachesOne b k M :=
  fun _ _ _ _ => collatz_of_open_steps h.1 h.2 _ (by omega)

theorem single_iff (H : ℕ → ℕ) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
      ∀ u, PowerSixOrder.Below ReachesOne u → Screen 0 1 (H u) u → ReachesOne (6*u+1) := by
  refine ⟨fun h _ _ _ => collatz_of_open_steps h.1 h.2 _ (by omega),?_⟩
  intro s
  by_contra z
  obtain ⟨m,a⟩:=PowerSixBand.force z
  have p:=a.high
  obtain ⟨u,_,l,g,_,q⟩:=cut invariant a.toFirst (show 0 < 1*m by omega) H
  exact q (s u l g)

theorem three_iff (H : ℕ → ℕ) : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
    ∀ n, Demand (buyer n) → Below rank ReachesOne (buyer n) →
      Solve H ReachesOne (buyer n) (2^4700) (5389+13122*n) := by
  refine ⟨fun h _ _ _ => ready h,?_⟩
  intro h
  apply PowerThirtySecondRank.open_steps_iff.mpr
  intro B d l
  have u:=PowerThirtySecondRank.residue (PowerThirtySecondRank.exact_demand.mpr d)
  obtain ⟨n,rfl⟩ : ∃ n, B=buyer n := ⟨B/18432,by unfold buyer;omega⟩
  by_contra z
  obtain ⟨m,q,p,_,_⟩:=PowerSixBuyer.at_three invariant ⟨0,rfl⟩ d l z
  exact unmet invariant q.toFirst p (three invariant q.toFirst z).1 (h n d l)

theorem common_iff (H : ℕ → ℕ) : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
    ∀ B, Valid B → Needed B → Below cost ReachesOne B →
      Solve H ReachesOne (cost B) (1917*(L*1729)) (4*B-1) := by
  refine ⟨fun h _ _ _ _ => ready h,?_⟩
  intro h
  apply Row314CommonSparse.open_steps_iff.mpr
  intro B v d l
  by_contra z
  obtain ⟨m,_,q,p⟩:=PowerSixBuyer.at_common invariant ⟨0,rfl⟩ v.1 l z
  exact unmet invariant q.toFirst p (sparse invariant q.toFirst v.1 z) (h B v d l)

theorem one_iff (H : ℕ → ℕ) : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
    ∀ B, 0 < B → S B → TriplingAgreementBelowWith V ReachesOne B →
      Solve H ReachesOne B 196609 (4*B-1) := by
  refine ⟨fun h _ _ _ _ => ready h,?_⟩
  intro h
  apply open_steps_of_collatz
  apply OneFamilyPaperSourceRule.reachesOne_of_S
  intro B p s
  apply OneFamilyPaperSourceRule.agreement_of_S invariant _ p (S_mod_nine s)
  intro b v q l
  by_contra z
  obtain ⟨m,_,a,d⟩:=PowerSixBuyer.at_one invariant ⟨0,rfl⟩ v q l z
  exact unmet invariant a.toFirst d (sparse invariant a.toFirst v z) (h b v q l)

#print axioms least
#print axioms screen
#print axioms cut
#print axioms below
#print axioms unmet
#print axioms ready
#print axioms single_iff
#print axioms three_iff
#print axioms common_iff
#print axioms one_iff
end CollatzConjecture.PowerSixSingle
