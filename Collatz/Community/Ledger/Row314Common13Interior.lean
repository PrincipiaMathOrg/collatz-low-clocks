import Collatz.Community.Ledger.Row314Common13Original
import Collatz.Community.Ledger.Row314Shared54Source

namespace CollatzConjecture.Row314Common13Interior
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
  (290319321394 + 309237645312*c.index, 309237645312*c.stride)

def verified (c : Ticket) : Bool :=
  decide (c.r<c.m ∧ c.r%81=13 ∧ c.m%81=0) &&
    valid (cut (39920627478251314,64925062108545024) c.r c.m)
      (receiver c) 40 c.clock 1 c.exchange

theorem wallet (n : ℕ) : stock (290319321394+309237645312*n) = 290319321394+309237645312*n := by
  apply Row314Shared54Coupons.priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inr
  apply Or.inl
  refine ⟨Row314JointInterior.b13824_12978,.b13824_12978Path,Row314JointInterior.b13824_12978[5]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
  change (290319321394+309237645312*n)%309237645312 = 908794612018%309237645312
  omega

theorem span (c : Ticket) (ok : verified c = true) : Span c.r c.m := by
  obtain ⟨_,paths⟩ := Bool.and_eq_true_iff.mp ok
  have paid (n : ℕ) : stock (val (receiver c) n) ≤ 1 * val (receiver c) n := by
    have aff : val (receiver c) n = 290319321394+309237645312*(c.index+c.stride*n) := by
      unfold val receiver; ring
    rw [aff,wallet,Nat.one_mul]
  intro n
  have claim := grant paid paths n
  rw [val_cut] at claim
  exact claim

def first : Ticket := ⟨3415, 6561, 157339773246465563587987, 302231454903657293676544, 113, true⟩

theorem first_verified : verified first = true := by decide +kernel

theorem first_signed (a : SignedRow) (hrow : a ∈ rows) (n : ℕ)
    (address : (a.offset+a.stride*n)%6561=3415)
    {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (prior : Row314CommonRank.Below Row314CriticalOriginal.old P (markedBuyer a n)) :
    ThreeLowPairRank.Q P (markedBuyer a n) :=
  Row314Common13Original.signed_of_span a hrow n _ _ (span first first_verified) address inv prior

#print axioms span
#print axioms first_signed
end CollatzConjecture.Row314Common13Interior
