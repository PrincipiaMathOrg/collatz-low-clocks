import Collatz.Ledger.PowerSixShort

/-!
# A signed test below the physical three-profile buyer

Earlier odd inverse images improve the numerical envelopes. Their
comparison indices are below the buyer in the usual integer order.
Every use of a paid interval still takes the actual rank as input.
-/
namespace CollatzConjecture.PowerSixPrice
open PowerSixBand (First)
open PowerSixShort (turn signed Forward Reverse)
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

theorem normalize (inv : Inv P) (n : ℕ) :
    Q P (buyer n) ↔ (P (399+972*n) ↔ P (5389+13122*n)) := by
  have a:=turn inv (x:=399+972*n) (y:=599+1458*n) (by omega) (by omega)
  have b:=turn inv (x:=599+1458*n) (y:=899+2187*n) (by omega) (by omega)
  have c:=turn inv (x:=5389+13122*n) (y:=8084+19683*n) (by omega) (by omega)
  exact (PowerThirtySecondRank.normalize inv n).trans (iff_congr (a.trans b).symm c.symm)

theorem three (inv : Inv P) (h : First P m) (bad : ¬Q P (buyer n)) :
    m≤5389+13122*n ∧ (¬P (899+2187*n) → m≤399+972*n) := by
  constructor
  · by_contra! g
    apply bad
    exact (normalize inv n).mpr (iff_of_true (h.earlier _ (by omega) (by omega))
      (h.earlier _ (by omega) g))
  intro q
  by_contra! g
  have a:=turn inv (x:=399+972*n) (y:=599+1458*n) (by omega) (by omega)
  have b:=turn inv (x:=599+1458*n) (y:=899+2187*n) (by omega) (by omega)
  exact q ((a.trans b).mp (h.earlier _ (by omega) g))

theorem sparse (inv : Inv P) (h : First P m) (p : 0 < B) (bad : ¬Q P B) :
    m≤4*B-1 := by
  have a:=turn inv (x:=4*B-1) (y:=6*B-1) (by omega) (by omega)
  have b:=turn inv (x:=6*B-1) (y:=9*B-1) (by omega) (by omega)
  by_contra! e
  exact bad (iff_of_true (h.earlier _ p (by omega))
    ((a.trans b).mp (h.earlier _ (by omega) e)))

def At (P : ℕ → Prop) (m u : ℕ) : Prop := Forward P m u ∨ (u=m ∧ Reverse P m)

theorem cost_bound (g : At P m u) : 8*u≤9*m+1 := by
  rcases g with a|⟨e,_⟩
  · exact a.2.1
  omega

theorem below (inv : Inv P) (one : P 1) (d : Demand (buyer n))
    (low : Below rank P (buyer n)) (bad : ¬Q P (buyer n)) :
    ∃ m u, First P m ∧ buyer n < 2^4700*m ∧ At P m u ∧
      8192*u < 6561*buyer n ∧ (¬P (899+2187*n) → 4096*u < 243*buyer n) := by
  obtain ⟨m,h,p,_,_⟩:=PowerSixBuyer.at_three inv one d low bad
  obtain ⟨v,w⟩:=three inv h.toFirst bad
  have q : ∃ u, At P m u := by
    rcases signed inv h.toFirst with ⟨u,g⟩|g
    · exact ⟨u,.inl g⟩
    exact ⟨m,.inr ⟨rfl,g⟩⟩
  obtain ⟨u,f⟩:=q
  have z:=cost_bound f
  refine ⟨m,u,h.toFirst,p,f,?_,?_⟩
  · unfold buyer
    omega
  intro a
  have:=w a
  unfold buyer
  omega

def Need (b k M u x : ℕ) : Prop :=
  u%2=1 ∧ 8*u≤9*M+1 ∧ ¬Quick 7 x ∧
    ∀ i, b < k*shortcutStep^[i] x ∧ 8*u≤9*shortcutStep^[i] x+1

def Solve (P : ℕ → Prop) (b k M : ℕ) : Prop :=
  (∀ u, Need b k M u (6*u+1) → P u → P (6*u+1)) ∧
  (∀ u, u%48=15 → P (2*u+1) → Need b k M u u → P (6*u+1) → P u)

theorem unmet (inv : Inv P) (h : First P m) (p : b < k*m)
    (t : m ≤ M) : ¬Solve P b k M := by
  have inner {u x : ℕ} (o : u%2=1) (c : 8*u≤9*m+1) (q : ¬Quick 7 x)
      (a : ∀ i, m ≤ shortcutStep^[i] x) : Need b k M u x :=
    ⟨o,by omega,q,fun i =>
      ⟨p.trans_le (Nat.mul_le_mul_left k (a i)),by have:=a i;omega⟩⟩
  intro s
  rcases signed inv h with ⟨u,o,c,q,a,y,z⟩|⟨r,f,q,a,y,z⟩
  · exact z (s.1 _ (inner o c q a) y)
  exact z (s.2 _ r f (inner (by omega) (by omega) q a) y)

theorem ready (h : NoNontrivialCycle ∧ NoDivergentOrbit) :
    Solve ReachesOne b k M :=
  ⟨fun _ _ _ => collatz_of_open_steps h.1 h.2 _ (by omega),
    fun _ r _ _ _ => collatz_of_open_steps h.1 h.2 _ (by omega)⟩

theorem three_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
    ∀ n, Demand (buyer n) → Below rank ReachesOne (buyer n) →
      Solve ReachesOne (buyer n) (2^4700) (5389+13122*n) := by
  refine ⟨fun h _ _ _ => ready h,?_⟩
  intro h
  apply PowerThirtySecondRank.open_steps_iff.mpr
  intro B d l
  have u:=PowerThirtySecondRank.residue (PowerThirtySecondRank.exact_demand.mpr d)
  obtain ⟨n,rfl⟩ : ∃ n, B=buyer n := ⟨B/18432,by unfold buyer;omega⟩
  by_contra z
  obtain ⟨m,q,p,_,_⟩:=PowerSixBuyer.at_three invariant ⟨0,rfl⟩ d l z
  exact unmet invariant q.toFirst p (three invariant q.toFirst z).1 (h n d l)

theorem common_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
    ∀ B, Valid B → Needed B → Below cost ReachesOne B →
      Solve ReachesOne (cost B) (1917*(L*1729)) (4*B-1) := by
  refine ⟨fun h _ _ _ _ => ready h,?_⟩
  intro h
  apply Row314CommonSparse.open_steps_iff.mpr
  intro B v d l
  by_contra z
  obtain ⟨m,_,q,p⟩:=PowerSixBuyer.at_common invariant ⟨0,rfl⟩ v.1 l z
  exact unmet invariant q.toFirst p (sparse invariant q.toFirst v.1 z) (h B v d l)

theorem one_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
    ∀ B, 0 < B → S B → TriplingAgreementBelowWith V ReachesOne B →
      Solve ReachesOne B 196609 (4*B-1) := by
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

#print axioms normalize
#print axioms three
#print axioms sparse
#print axioms cost_bound
#print axioms below
#print axioms unmet
#print axioms ready
#print axioms three_iff
#print axioms common_iff
#print axioms one_iff
end CollatzConjecture.PowerSixPrice
