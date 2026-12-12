import Collatz.Community.Ledger.HeavyLockShieldWitness
import Collatz.Community.Ledger.HeavyLockOriginalTerminal
import Collatz.Community.Ledger.HeavyLockUniversalRectangles
import Collatz.Community.Ledger.Row314BatchCrossedShield
namespace CollatzConjecture.HeavyLockOriginalPrice
open HeavyLockShieldWitness (buyer q)
open Row314TwoFamilyIndependentPointed (fee Keep)
open Row314TwoFamilyIndependentFootprints (Shield)
open private shield_stock from Collatz.Community.Ledger.Row314BatchCrossedShield
abbrev Mark (extra : ℕ→Prop) := Row314CostedPointed.Discounted Row314FootRank.high fee Shield Keep extra
noncomputable abbrev cost (extra : ℕ→Prop) := Row314CostedPointed.weight Row314FootRank.high fee Shield Keep extra

theorem unmarked {s : ℕ} {rate : ℕ→ℕ} {F keep extra : ℕ→Prop} {t : ℕ}
    (hit : 4096 ∣ 940+6561*q t) : ¬Row314CostedPointed.Discounted s rate F keep extra (buyer t) := by
  rintro ⟨_,_,_,_,_,⟨_,_,used,_⟩,_⟩
  exact HeavyLockOriginalTerminal.avoids used (HeavyLockShieldWitness.address hit)

theorem price (extra : ℕ→Prop) {t : ℕ} (hit : 4096 ∣ 940+6561*q t) :
    cost extra (buyer t)=Row314CostedPointed.K*(2^30*buyer t) := by
  classical
  have clear : ¬Mark extra (buyer t) := unmarked hit
  exact (Row314CostlyTerminalLift.at_retained clear).trans
    (congrArg (fun x=>Row314CostedPointed.K*x)
      (shield_stock (HeavyLockShieldWitness.shape t).2.2.1 (HeavyLockShieldWitness.shield t)))

theorem cofinal (extra : ℕ→Prop) (H floor : ℕ) (depth : 12≤H) :
    ∃ t, floor≤t ∧ 2^H∣940+6561*q t ∧
      Shield (buyer t) ∧ ¬Mark extra (buyer t) ∧
      cost extra (buyer t)=Row314CostedPointed.K*(2^30*buyer t) ∧
      ∀ j k, j≤H+6 → k≤H+6 → shortcutStep^[j] (buyer t)≠shortcutStep^[k] (9*buyer t-1) := by
  obtain ⟨t,bnd,hit⟩:=HeavyLockShieldWitness.locks H floor
  have pow : (2:ℕ)^12∣2^H := pow_dvd_pow _ depth
  have lit : 4096∣940+6561*q t := pow.trans hit
  exact ⟨t,bnd,hit,HeavyLockShieldWitness.shield t,unmarked lit,price extra lit,
    fun _ _ j k=>HeavyLockUpperRectangle.upper hit j k⟩

#print axioms unmarked
#print axioms price
#print axioms cofinal
end CollatzConjecture.HeavyLockOriginalPrice
