import Collatz.Ledger.PowerTradedJoin

/-!
# The whole range of opposite signs on the right

For the normalized pair n-5, 3n-25 we cover every integer centre
between 1 and 8 on the wide tier. This includes the cases where
a negative one-cycle would exceed the previous allowance.
-/
namespace CollatzConjecture.PowerTradedRows
open PowerTradedPrice (Wide)
open PowerTradedContact (Room)
open PowerTradedJoin (Exit Test)
open PowerTradedRank (rank)
open PowerSignedLifts (Entry sufficient)
open PowerSignedEntry (Cycle)
open PowerBridgeChain (Chain)
open PowerMixedRight (positive)
open PowerCofactorJoins (A right)
open PowerCycleLifts (Ready)
open Row314CriticalTransfer (Inv)
open Row314CommonRank (Below)
open ThreeLowPairRank (Q)
set_option maxHeartbeats 4400000
set_option maxRecDepth 60000

variable {P : ℕ → Prop} {u b w H c : ℕ}

theorem small (p : 0<u) (s : Wide u) (q : 0<w) (a : 1≤b) (j : b≤4)
    (k : 73≤H) (e : 3^42*u=b+2^H*w) : Test (right u) := by
  have x : Cycle 1 1 1 := .inl ⟨rfl,rfl,rfl⟩
  have y:=PowerRightFive.cycle
  have g : Entry (5-b) 0 H ∧ Entry (3*(5-b)+10) 1 H := by
    rcases (show b=1 ∨ b=2 ∨ b=3 ∨ b=4 by omega) with rfl|rfl|rfl|rfl
    · exact ⟨sufficient (a:=2) x (by decide) (by omega) _,
        sufficient (a:=6) x (by decide) (by omega) _⟩
    · exact ⟨sufficient (a:=3) x (by decide) (by omega) _,
        sufficient (a:=5) y (by decide) (by omega) _⟩
    · exact ⟨sufficient (a:=1) x (by decide) (by omega) _,
        sufficient (a:=4) x (by decide) (by omega) _⟩
    exact ⟨sufficient (a:=0) x (by decide) (by omega) _,
      sufficient (a:=6) y (by decide) (by omega) _⟩
  have z:=(PowerSignedLifts.size g.1).2
  have f:=Nat.le_mul_of_pos_right (2^H) q
  apply PowerTradedJoin.all_entries p s q g.1 g.2
  rw [e]
  clear e
  omega

theorem turn_sign (p : 0<u) (s : Wide u) (q : 0<w) (a : 6≤b) (j : b≤8)
    (k : 420≤H) (e : 3^42*u=b+2^H*w) : Test (right u) := by
  have l : 2^H*w≤3^42*u := by rw [e];exact Nat.le_add_left _ _
  have f : 2^H*w≤3^42*(2^28*u) :=
    l.trans (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by positivity)))
  have d : Ready (b-5) 4 := by
    rcases (show b=6 ∨ b=7 ∨ b=8 by omega) with rfl|rfl|rfl <;> unfold Ready <;> decide +kernel
  have t:=positive (j:=4) (c:=b-5) (m:=1) (a:=0) (b:=0)
    q (by omega) f (by omega) d (by decide) rfl
  rw [one_mul] at t
  refine ⟨u,rfl,p,s,w,q,?_,?_⟩
  · rw [e,show b+2^H*w-5=b-5+2^H*w by clear e l f;omega]
    exact .path (.attach q t)
  have g : Entry (25-3*b) 1 H := by
    have x : Cycle 1 1 1 := .inl ⟨rfl,rfl,rfl⟩
    rcases (show b=6 ∨ b=7 ∨ b=8 by omega) with rfl|rfl|rfl
    · exact sufficient (a:=2) PowerRightFive.cycle (by decide) (by omega) _
    · exact sufficient (a:=2) x (by decide) (by omega) _
    exact sufficient (a:=0) x (by decide) (by omega) _
  have r : Room u H w := by unfold Room;omega
  refine .entry (Chain.refl _ _) g (by decide) ?_ ?_ r
  · intro _
    omega
  rw [pow_one,mul_left_comm (2^H) 3 w,e]
  have:=Nat.le_mul_of_pos_right (2^H) q
  have:=Nat.pow_le_pow_right (by decide : 0<2) k
  clear e l f
  omega

theorem row (p : 0<u) (s : Wide u) (q : 0<w) (a : 1≤b) (j : b≤8)
    (k : 420≤H) (e : 3^42*u=b+2^H*w) (i : Inv P) (l : Below rank P (right u)) :
    Q P (right u) := by
  rcases lt_trichotomy b 5 with h|rfl|h
  · exact PowerTradedJoin.covered (small p s q a (by omega) (by omega) e) i l
  · exact PowerTradedReplay.covered (PowerBridgeSwap.R p q k e) i l
  exact PowerTradedJoin.covered (turn_sign p s q h j k e) i l

#print axioms small
#print axioms turn_sign
#print axioms row
end CollatzConjecture.PowerTradedRows
