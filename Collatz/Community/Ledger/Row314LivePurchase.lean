import Collatz.Community.Ledger.Row314LiveClassifier
import Collatz.Community.Ledger.Row314LiveFees
import Collatz.Community.Ledger.Row314LiveOwnerFees

/-! # Signed purchase exclusion on every power-window Shield witness -/

namespace CollatzConjecture.Row314SignedClassifier
set_option maxHeartbeats 2000000

private theorem price_gap {C B c : ℕ} (big : 128 ≤ C)
    (buyer : 3^18*B+10131568286=2^36*C)
    (val : 3^32*c+10138958391808819886=2^60*C ∨
      3^32*c+67161497438770012622=2^62*C) : B < c := by
  rcases val with v|v <;> norm_num at v buyer <;> linarith only [big,buyer,v]

private theorem physical {a k e c m : ℕ}
    (val : (2:ℤ)^a * 2^k + -(m:ℤ) = 3^e*(c:ℤ)) :
    3^e*c + m = 2^a * 2^k := by
  have eq : (3:ℤ)^e*c + m = 2^a * 2^k := by omega
  exact_mod_cast eq

/-- Capped-rank exclusion. Both secondary hits are larger than B, so
it suffices that the original linear price survives at those two phases. -/
theorem no_cheaper {R : ℕ → ℕ} {L : ℕ} {B c e r q : ℕ} {b : ℤ} {o : Bool}
    (buyer : 3^18*B+10131568286=2^36*2^clock q)
    (cap : R B ≤ L*B)
    (first : 3^32*c+10138958391808819886=2^60*2^clock q → L*c ≤ R c)
    (second : 3^32*c+67161497438770012622=2^62*2^clock q → L*c ≤ R c)
    (he : e ≤ 32) (small : 2^expo o e r < 4096*3^e) (live : c % 288 = 82)
    (val : (2:ℤ)^expo o e r * 2^clock q + b = 3^e*(c:ℤ))
    (hit : Contact o e r b) : R B ≤ R c := by
  have big : 128 ≤ 2^clock q :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (show 7 ≤ clock q by delta clock; omega)
  obtain ⟨rfl,v⟩ := (live_iff he small live val).mp hit
  rcases v with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · have u := physical (m:=10131568286) val
    have t := u.trans buyer.symm
    have eq : c = B := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3^18) (Nat.add_right_cancel t)
    exact le_of_eq (congrArg R eq.symm)
  · have u := physical (m:=10138958391808819886) val
    have lt := price_gap big buyer (.inl u)
    exact cap.trans ((Nat.mul_le_mul_left L lt.le).trans (first u))
  · have u := physical (m:=67161497438770012622) val
    have lt := price_gap big buyer (.inr u)
    exact cap.trans ((Nat.mul_le_mul_left L lt.le).trans (second u))

#print axioms no_cheaper
end CollatzConjecture.Row314SignedClassifier
namespace CollatzConjecture.Row314SignedClassifier
open Row314CrossedFloorBatchCriterion (weight)
open Row314CostedPointed (K)
open Row314TwoFamilyIndependentPointed (fee)
open Row314TwoFamilyIndependentFootprints (Shield)
open private own_live from Collatz.Community.Ledger.Row314MiddleQuarterCriterion
open private Discounted from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 8192

/-- Even if the buyer itself happens to be discounted, the comparison
with the ordinary one-family price goes in the direction we need. -/
theorem shield_cap {B : ℕ} (one : B%576=82) (s : Shield B) :
    weight B ≤ (K*2^30)*B := by
  classical
  rw [Nat.mul_assoc]
  by_cases h : Discounted B
  · rw [show weight B=B from Row314CostlyTerminalLift.at_discount h]
    exact (Nat.le_mul_of_pos_left B (by decide : 0 < 2^30)).trans
      (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  delta Row314CrossedFloorBatchCriterion.weight
  delta Row314CostedPointed.weight
  rw [Row314CostlyTerminalLift.at_retained h,
    ThreeRow314Price.at_open314 (own_live one) (by omega)]
  delta Row314TwoFamilyIndependentPointed.fee
  rw [Row314TwoFamilyPrice.off_six _ (by omega),Row314FlexiblePrice.at_low _ one s]
  exact le_rfl

/-- At the original crossed-floor batch rank, no strictly cheaper purchase
can be a live signed contact of this size on any power-window witness.
The hypotheses concern fixed affine words. General orbit meetings need
not supply a signed contact. -/
theorem no_signed_purchase {B c e r q : ℕ} {b : ℤ} {o : Bool}
    (buyer : 3^18*B+10131568286=2^36*2^clock q) (one : B%576=82) (s : Shield B)
    (he : e ≤ 32) (small : 2^expo o e r < 4096*3^e) (live : c % 288 = 82)
    (val : (2:ℤ)^expo o e r * 2^clock q + b = 3^e*(c:ℤ))
    (hit : Contact o e r b) : ¬ weight c < weight B := by
  apply Nat.not_lt_of_le
  refine no_cheaper buyer (shield_cap one s) ?_ ?_ he small live val hit
  · intro v
    rw [Nat.mul_assoc]
    exact Row314LiveOwners.literal (Row314LiveOwners.phase v) live
  · intro v
    rw [Nat.mul_assoc]
    exact le_trans (Nat.mul_le_mul_left K (Nat.mul_le_mul_right c
      (by decide : 2^30 ≤ 2^65))) (Row314LiveFees.literal (Row314LiveFees.phase v) live)

#print axioms shield_cap
#print axioms no_signed_purchase
end CollatzConjecture.Row314SignedClassifier
