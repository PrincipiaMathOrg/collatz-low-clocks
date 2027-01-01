import Collatz.Community.Ledger.Row314PositiveFloor
import Collatz.Community.Ledger.Ray40OddAbsoluteBudget

namespace CollatzConjecture.Row314FloorAnchors
open Ray40IntervalGeometry (terminal buyer chart deep_endpoints large_buyer)
open Ray40OddAbsoluteBudget (c)
open Row314PositiveFloor (Pool anchored line merge weaken)
open Row314CriticalOriginal (old L original_buyer)
open Row314CriticalTransfer (Inv)
open Row314CertifiedBudgetRank (Supports)
open Row314FundedBasin (Path)
open Row314ExternalBudget (previous)
open ThreeLowPairRank (Q)
open Relation
open private price from Collatz.Community.Ledger.Row314FundedBasin
open private caller_equation from Collatz.Community.Ledger.Ray40OddAbsoluteBudget
set_option maxRecDepth 45000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 12000

variable {v k w M : ℕ}

def Roots (M v : ℕ) := Path old M (buyer v) 1 ∧ Path old M (9*buyer v-1) 1

theorem path {x y : ℕ}
    (act : ∀ P, Row314CriticalTransfer.Inv P → Pool P M → (P x ↔ P y)) :
    Path old M x y := by
  let E := TriplingReceiverUnionGraph.Edge (price old M) 0 (fun _ => True)
  have follow {a b : ℕ} (edge : E a b) : EqvGen E x a ↔ EqvGen E x b := by
    have go := EqvGen.rel _ _ edge
    exact ⟨fun p => EqvGen.trans _ _ _ p go,fun p => EqvGen.trans _ _ _ p (EqvGen.symm _ _ go)⟩
  apply (act (EqvGen E x) (fun n => follow (Or.inl rfl)) ?_).mp (EqvGen.refl x)
  intro d dp du lt
  exact follow (Or.inr ⟨trivial,dp,du,by simpa [price,dp.ne'] using lt,rfl⟩)

theorem roof (wp : 0 < w) (ok : 65 ≤ k) (addr : terminal v=1+4^k*w)
    (room : L*(3^(k+1)*w) ≤ M) (base : 2^2131*(2+3^65*w) ≤ M) : Roots M v := by
  obtain ⟨lo,hi⟩ := deep_endpoints (by omega : 0 < k) addr
  constructor
  · apply path
    intro P inv pool
    have step := line inv (33+2*k) (buyer v)
    rw [lo] at step
    exact step.trans (anchored inv pool wp ok (weaken (Nat.le_succ k) room) base).1
  apply path
  intro P inv pool
  have step := line inv (33+2*k) (9*buyer v-1)
  rw [hi] at step
  exact step.trans (anchored inv pool wp (by omega : 65 ≤ k+1) room base).2

theorem fit {a : ℕ} (wp : 0 < w)
    (price0 : a*w ≤ M) (bot : 2^2131*(2+3^65) ≤ a) :
    2^2131*(2+3^65*w) ≤ M := by
  have t : 2+3^65*w ≤ (2+3^65)*w := by rw [Nat.add_mul];omega
  have low := Nat.mul_le_mul_left (2^2131) t
  rw [← Nat.mul_assoc] at low
  exact low.trans ((Nat.mul_le_mul_right w bot).trans price0)

theorem tariff {a : ℕ} (price0 : a*w ≤ M) (bot : L*3^(k+1) ≤ a) :
    L*(3^(k+1)*w) ≤ M := by
  rw [← Nat.mul_assoc]
  exact (Nat.mul_le_mul_right w bot).trans price0

theorem original (res : terminal v%4^932=1) : Roots (old (buyer v)) v := by
  obtain ⟨w,wp,addr⟩ := chart 932 v res
  have fee : old (buyer v)=L*buyer v := by
    rw [show buyer v=Row314Ray40Price.buyer (1+8*v) by
      unfold buyer Row314Ray40Price.buyer;omega]
    exact original_buyer _
  have budget : (L*(5387*4^932))*w ≤ old (buyer v) := by
    rw [fee,Nat.mul_assoc L,Nat.mul_assoc 5387]
    exact Nat.mul_le_mul_left L ((Nat.mul_le_mul_left 5387
      (show 4^932*w ≤ terminal v by rw [addr];omega)).trans (large_buyer v).le)
  exact roof wp (by decide : 65 ≤ 932) addr
    (tariff budget (by decide +kernel)) (fit wp budget (by decide +kernel))

theorem physical_room (addr : terminal v=1+4^k*w) : (3*4^k)*w ≤ c v := by
  have le : 3*terminal v ≤ c v := by
    rw [Ray40OddAbsoluteBudget.helper_equation]
    unfold terminal
    omega
  rw [Nat.mul_assoc]
  exact (Nat.mul_le_mul_left 3 (show 4^k*w ≤ terminal v by rw [addr];omega)).trans le

theorem physical (res : terminal v%4^1117=1) : Roots (c v) v := by
  obtain ⟨w,wp,addr⟩ := chart 1117 v res
  have budget := physical_room addr
  exact roof wp (by decide : 65 ≤ 1117) addr
    (tariff budget (by decide +kernel)) (fit wp budget (by decide +kernel))

theorem certificate (res : terminal v%4^865=1) : Supports old (c v) (c v) := by
  obtain ⟨w,wp,addr⟩ := chart 865 v res
  have budget := physical_room addr
  have room : L*(3^(865+1)*w) ≤ c v := tariff budget (by decide +kernel)
  have min : L*(3^865*w) ≤ c v := weaken (Nat.le_succ _) room
  obtain ⟨lo,hi⟩ := deep_endpoints (by decide : 0 < 865) addr
  apply (Row314Ray40SmallOdd.support_iff old (c v) (1+8*v)).mp
  rw [caller_equation]
  intro P inv pool
  have a := line inv (33+2*865) (buyer v)
  have b := line inv (33+2*865) (9*buyer v-1)
  rw [lo] at a
  rw [hi] at b
  exact (a.trans (merge inv pool wp (by decide : 65 ≤ 865) (by decide : 76 ≤ 865+1) min room)).trans b.symm

theorem purchased (res : terminal v%4^865=1) :
    previous (c v)=c v ∧ previous (c v) < previous (buyer v) ∧
    Row314PrepaidFrontier.NewPurchase (buyer v) :=
  Ray40OddAbsoluteBudget.prepaid_fixed (certificate res)

#print axioms path
#print axioms roof
#print axioms original
#print axioms physical
#print axioms certificate
#print axioms purchased
end CollatzConjecture.Row314FloorAnchors
