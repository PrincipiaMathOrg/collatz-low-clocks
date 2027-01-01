import Collatz.Community.Ledger.Row314Common13Original
import Collatz.Community.Ledger.Row314Shared54Source

namespace CollatzConjecture.Row314Common13SecondInterior
open Row314DirectAffineCoupons
open Row314Common13Original (issuer Span SignedRow rows markedBuyer)
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

structure Ticket where
  r : ℕ
  m : ℕ
  index : ℕ
  stride : ℕ
  clock : ℕ
  exchange : Bool
  deriving DecidableEq

def receiver (c : Ticket) : Form :=
  (372019762 + 1207959552*c.index, 1207959552*c.stride)

def verified (c : Ticket) : Bool :=
  decide (c.r<c.m ∧ c.r%81=13 ∧ c.m%81=0) &&
    valid (cut (39920627478251314,64925062108545024) c.r c.m)
      (receiver c) 40 c.clock 1 c.exchange

theorem wallet (n : ℕ) : stock (372019762+1207959552*n) = 372019762+1207959552*n := by
  apply Row314Shared54Coupons.priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inr
  apply Or.inl
  refine ⟨Row314JointInterior.b41472_12772,.b41472_12772Path,Row314JointInterior.b41472_12772[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
  change (372019762+1207959552*n)%1207959552 = 1579979314%1207959552
  omega

theorem span (c : Ticket) (ok : verified c = true) : Span c.r c.m := by
  obtain ⟨_,paths⟩ := Bool.and_eq_true_iff.mp ok
  have paid (n : ℕ) : stock (val (receiver c) n) ≤ 1 * val (receiver c) n := by
    have aff : val (receiver c) n = 372019762+1207959552*(c.index+c.stride*n) := by
      unfold val receiver; ring
    rw [aff,wallet,Nat.one_mul]
  intro n
  have claim := grant paid paths n
  rw [val_cut] at claim
  exact claim

#print axioms span
end CollatzConjecture.Row314Common13SecondInterior
