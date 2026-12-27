import Collatz.Ledger.PowerBridgeZero

/-!
# Paths through intermediate ordinary and cofactor comparisons

A path may switch cofactors any finite number of times. Its cost
is the largest ladder used. The component of an endpoint is itself
an invariant obeying every grant in the ladder.
-/
namespace CollatzConjecture.PowerBridgeChain
open PowerBridgePorts (Port Join budget)
open PowerCofactorJoins (A B left turn right first_iff third_iff)
open PowerDoorDrop (doorL doorT doorR Ladder ladder_down)
open PowerNormalizedDoors (Kind pair)
open PowerRightReserve (rank capL capT capR Tab discharge)
open Row314SmallerTransfers (Meets)
open Row314CriticalTransfer (Inv Active)
open Row314CommonRank (Below)
open ThreeLowPairRank (Q)
open private meet_labels from Collatz.Community.Ledger.Row314CommonRank
set_option maxHeartbeats 5100000
set_option maxRecDepth 60000

variable {N M x y z w u v d : ℕ} {D : Kind} {P : ℕ → Prop}

inductive Chain (N : ℕ) : ℕ → ℕ → Prop
  | ordinary {x y : ℕ} : Meets x y → Chain N x y
  | attach {x w : ℕ} : 0<w → Port N w x → Chain N x (A w)
  | symm {x y : ℕ} : Chain N x y → Chain N y x
  | trans {x y z : ℕ} : Chain N x y → Chain N y z → Chain N x z

theorem Chain.agree (i : Inv P) (l : Ladder P N) (c : Chain N x y) : P x ↔ P y := by
  induction c with
  | ordinary e => exact meet_labels i e
  | attach p g => exact PowerBridgePorts.connect i l p g
  | symm _ a => exact a.symm
  | trans _ _ a b => exact a.trans b

theorem Chain.refl (N x : ℕ) : Chain N x x := .ordinary ⟨0,0,rfl⟩

theorem Chain.component (c : Chain N x y) : Chain N z x ↔ Chain N z y :=
  ⟨fun a => a.trans c,fun b => b.trans c.symm⟩

theorem invariant (N z : ℕ) : Inv (Chain N z) :=
  fun _ => (Chain.ordinary ⟨1,0,rfl⟩).component

theorem home (p : 0<w) (b : w≤N) : Chain N (B w) (A w) := by
  refine .attach p (.five (k:=0) (m:=0) ?_ (by simpa using b))
  simp only [pow_zero,one_mul]
  exact ⟨0,0,rfl⟩

theorem double (p : 0<w) (b : 2*w≤N) : Chain N (B (2*w)) (A w) := by
  refine .attach p (.five (k:=1) (m:=0) ?_ (by simpa using b))
  rw [pow_zero,one_mul,pow_one]
  exact ⟨0,0,rfl⟩

theorem funded (N z : ℕ) : Ladder (Chain N z) N :=
  ⟨fun _ p b => (first_iff (invariant N z) p).mpr (home p b).component,
    fun _ p b => (third_iff (invariant N z) p).mpr (double p b).component⟩

theorem dual : Chain N x y ↔ ∀ P : ℕ → Prop, Inv P → Ladder P N → (P x ↔ P y) :=
  ⟨fun c _ i l => c.agree i l,fun f =>
    (f _ (invariant N x) (funded N x)).mp (Chain.refl N x)⟩

theorem Chain.more (c : Chain N x y) (b : N≤M) : Chain M x y :=
  dual.mpr (fun _ i l => c.agree i (ladder_down l b))

theorem joined (a : Join N x y) : Chain N x y := by
  obtain ⟨w,p,r,s⟩:=a
  exact (Chain.attach p r).trans (Chain.attach p s).symm

theorem normalized (p : 0<u) (b : u≤N) : Chain N (3^42*u-5) (3^40*u-1) :=
  dual.mpr fun _ i l => (PowerNormalizedDoors.beta i p).symm.trans
    (((home p b).agree i l).trans (PowerNormalizedDoors.alpha i p))

/-- Every edge used in the ladder under these ceilings is strictly earlier. -/
def room : Kind → ℕ → ℕ
  | .L,u => (8*u-1)/9
  | .T,u => 2*u-1
  | .R,u => 4096*u-1

theorem enough (D : Kind) (p : 0<u) : budget D u≤room D u := by
  cases D <;> simp only [room,budget] <;> omega

theorem full (p : 0<u) (s : Tab P (D.buyer u)) : Ladder P (room D u) := by
  constructor
  · intro v a b
    apply s _ (doorL a)
    rw [capL a]
    cases D <;> simp only [Kind.buyer,room] at *
    · rw [capL p];unfold left;omega
    · rw [capT p];unfold left turn;omega
    rw [capR p];unfold left right;omega
  intro v a b
  apply s _ (doorT a)
  rw [capT a]
  cases D <;> simp only [Kind.buyer,room] at *
  · rw [capL p];unfold left turn;omega
  · rw [capT p];unfold turn;omega
  rw [capR p];unfold turn right;omega

def Test (d : ℕ) := ∃ D : Kind, ∃ u, d=D.buyer u ∧ 0<u ∧
  Chain (room D u) (D.x (3^D.depth*u)) (D.y (3^D.depth*u))

theorem earlier (h : PowerBridgePorts.Test d) : Test d := by
  obtain ⟨D,u,rfl,p,a⟩:=h
  exact ⟨D,u,rfl,p,(joined a).more (enough D p)⟩

theorem covered (h : Test d) (i : Inv P) (l : Below rank P d) : Q P d := by
  obtain ⟨D,u,rfl,p,c⟩:=h
  have m : PowerCofactorPaths.Door (D.buyer u) := by
    cases D
    · exact doorL p
    · exact doorT p
    exact doorR p
  exact discharge m (fun _ j s => (pair D j p).mpr (c.agree j (full p s))) i l

def Demand (d : ℕ) := PowerBridgePorts.Demand d ∧ ¬Test d

theorem exact_demand : Active rank d ↔ Demand d := by
  refine ⟨fun a => ⟨PowerBridgePorts.exact_demand.mp a,?_⟩,
    fun h => PowerBridgePorts.exact_demand.mpr h.1⟩
  obtain ⟨_,P,i,l,n⟩:=a
  exact fun t => n (covered t i l)

theorem open_steps_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
    ∀ d, Demand d → Below rank ReachesOne d → Q ReachesOne d := by
  rw [PowerBridgePorts.open_steps_iff]
  exact ⟨fun f d h => f d h.1,fun f d h =>
    f d (exact_demand.mp (PowerBridgePorts.exact_demand.mpr h))⟩

theorem joint_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
    ∀ d b, Demand d → PowerRightStage.Match d b → ∀ P : ℕ → Prop,
      Inv P → Below rank P d → Below PowerDoorFocus.rank P b → Q P d := by
  rw [PowerBridgePorts.joint_iff]
  exact ⟨fun f d b h => f d b h.1,fun f d b h =>
    f d b (exact_demand.mp (PowerBridgePorts.exact_demand.mpr h))⟩

#print axioms dual
#print axioms normalized
#print axioms full
#print axioms earlier
#print axioms covered
#print axioms exact_demand
#print axioms open_steps_iff
#print axioms joint_iff
end CollatzConjecture.PowerBridgeChain
