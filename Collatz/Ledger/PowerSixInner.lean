import Collatz.Ledger.PowerSixGraph

/-!
# Odd-index induction inside each of the three orders

The argument uses the cheapest actual sixfold disagreement, retaining
both the outer lower-rank hypothesis and all earlier odd comparisons.
The two clock and path bounds may be chosen separately at every index.
-/
namespace CollatzConjecture.PowerSixInner
open PowerSixGraph (Exposed exposed Funds funds)
open PowerSixPrice (three sparse)
open PowerSixBand (First)
open PowerSixShort (signed)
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

variable {H D : ℕ → ℕ}

def Bad (P : ℕ → Prop) (u : ℕ) := u%2=1 ∧ ¬(P u ↔ P (6*u+1))

def Boundary (P : ℕ → Prop) (b k h d u : ℕ) := ∀ t, u=54*t+17 →
  P (2*(48*t+15)+1) ∧ Exposed b k h d u u (48*t+15) ∧
    Exposed b k h d u (2*(48*t+15)+1) (6*(48*t+15)+1)

def Solve (H D : ℕ → ℕ) (P : ℕ → Prop) (b k M : ℕ) : Prop :=
  ∀ u, u%2=1 → 8*u≤9*M+1 → PowerSixOrder.Below P u →
    u%54≠35 → u%54≠53 →
    (Exposed b k (H u) (D u) u u (6*u+1) →
      Boundary P b k (H u) (D u) u → P u → P (6*u+1)) ∧
    (u%48=15 → P (2*u+1) → Exposed b k (H u) (D u) u (6*u+1) u →
      Exposed b k (H u) (D u) u (2*u+1) u → P (6*u+1) → P u)

theorem least (inv : Inv P) (f : First P m) :
    ∃ u, 8*u≤9*m+1 ∧ Bad P u ∧ PowerSixOrder.Below P u := by
  classical
  have e : ∃ u, Bad P u ∧ 8*u≤9*m+1 := by
    rcases signed inv f with ⟨u,o,a,_,_,y,z⟩|⟨r,_,_,_,y,z⟩
    · exact ⟨u,⟨o,fun w => z (w.mp y)⟩,a⟩
    exact ⟨m,⟨by omega,fun w => z (w.mpr y)⟩,by omega⟩
  obtain ⟨j,p⟩:=Nat.find_spec e
  refine ⟨Nat.find e,p,j,?_⟩
  intro v o l
  by_contra n
  exact Nat.find_min e l ⟨⟨o,n⟩,by omega⟩

theorem boundary (inv : Inv P) (one : P 1) (a : Funds P b k)
    (lo : PowerSixOrder.Below P u) (yes : P u) (no : ¬P (6*u+1))
    (h d : ℕ) : Boundary P b k h d u := by
  intro t e
  have r : u=18*(3*t)+17 := by omega
  have q : (16*(3*t)+15)=48*t+15 := by omega
  rw [r] at lo yes no ⊢
  obtain ⟨_,f,g,l⟩:=PowerSixOrder.boundary (t:=3*t) inv one lo no
  rw [q] at f g l
  exact ⟨g,exposed inv one lo a (by omega) (by omega) (by omega) yes f.missing,
    exposed inv one lo a (by omega) (by omega) (by omega) g l⟩

theorem unmet (inv : Inv P) (f : First P m) (p : b < k*m)
    (t : m≤M) : ¬Solve H D P b k M := by
  have y:=f.high
  have one:=f.earlier 1 (by decide) y
  have a:=funds f p
  obtain ⟨u,r,⟨o,n⟩,l⟩:=least inv f
  have j : ¬(u%54=35 ∨ u%54=53) :=
    fun c => n (PowerSixOrder.free inv one l c)
  intro solve
  have s:=solve u o (by omega) l (fun z => j (.inl z)) (fun z => j (.inr z))
  apply n
  apply PowerSixOrder.upgrade inv one l o
  constructor
  · intro good
    by_contra bad
    exact bad (s.1 (exposed inv one l a o (by omega) (by omega) good bad)
      (boundary inv one a l good bad _ _) good)
  intro x z good
  by_contra bad
  exact bad (s.2 x z (exposed inv one l a o (by omega) (by omega) good bad)
    (exposed inv one l a o (by omega) (by omega) z bad) good)

theorem ready (h : NoNontrivialCycle ∧ NoDivergentOrbit) :
    Solve H D ReachesOne b k M := by
  intro u p _ _ _ _
  exact ⟨fun _ _ _ => collatz_of_open_steps h.1 h.2 _ (by omega),
    fun _ _ _ _ _ => collatz_of_open_steps h.1 h.2 _ (by omega)⟩

theorem three_iff (H D : ℕ → ℕ) : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
    ∀ n, Demand (buyer n) → Below rank ReachesOne (buyer n) →
      Solve H D ReachesOne (buyer n) (2^4700) (5389+13122*n) := by
  refine ⟨fun h _ _ _ => ready h,?_⟩
  intro h
  apply PowerThirtySecondRank.open_steps_iff.mpr
  intro B d l
  have u:=PowerThirtySecondRank.residue (PowerThirtySecondRank.exact_demand.mpr d)
  obtain ⟨n,rfl⟩ : ∃ n, B=buyer n := ⟨B/18432,by unfold buyer;omega⟩
  by_contra z
  obtain ⟨m,q,p,_,_⟩:=PowerSixBuyer.at_three invariant ⟨0,rfl⟩ d l z
  exact unmet invariant q.toFirst p (three invariant q.toFirst z).1 (h n d l)

theorem common_iff (H D : ℕ → ℕ) : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
    ∀ B, Valid B → Needed B → Below cost ReachesOne B →
      Solve H D ReachesOne (cost B) (1917*(L*1729)) (4*B-1) := by
  refine ⟨fun h _ _ _ _ => ready h,?_⟩
  intro h
  apply Row314CommonSparse.open_steps_iff.mpr
  intro B v d l
  by_contra z
  obtain ⟨m,_,q,p⟩:=PowerSixBuyer.at_common invariant ⟨0,rfl⟩ v.1 l z
  exact unmet invariant q.toFirst p (sparse invariant q.toFirst v.1 z) (h B v d l)

theorem one_iff (H D : ℕ → ℕ) : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
    ∀ B, 0 < B → S B → TriplingAgreementBelowWith V ReachesOne B →
      Solve H D ReachesOne B 196609 (4*B-1) := by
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
#print axioms boundary
#print axioms unmet
#print axioms ready
#print axioms three_iff
#print axioms common_iff
#print axioms one_iff
end CollatzConjecture.PowerSixInner
