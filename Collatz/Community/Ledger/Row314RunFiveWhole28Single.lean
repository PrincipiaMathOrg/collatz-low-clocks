import Collatz.Community.Ledger.Row314RunFive28SinglePhysical
import Collatz.Community.Ledger.Row314RunFive16Shield
import Collatz.Community.Ledger.Row314RunFive16Unmarked

namespace CollatzConjecture.Row314RunFiveWhole28Single
open Row314CriticalOriginal (old)
open Row314CommonRank (Below)
open Row314CriticalTransfer (Inv)
open Row314TwoFamilyIndependentFootprints (Shield)
open ThreeLowPairRank (Q)
open Row314GraphModularAvoid (In pull pull_sound)
open private Extra Discounted from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
open private unmarked_unshielded from Collatz.Community.Ledger.Row314CrossBranch3247Payment
set_option maxRecDepth 20000
set_option maxHeartbeats 10000000

private theorem narrow (s n : ℕ) {j a r : ℕ}
    (phase : j%59049=43999) (eg : j=s+a*n)
    (calcOK : pull s a (43999,59049) [(r,59049)]=true) (small : r<59049) :
    n%59049=r := by
  have on : In (43999,59049) (s+a*n) := by rw [← eg]; exact phase
  obtain ⟨p,mem,hit⟩ := pull_sound calcOK on
  have pr : p=(r,59049) := List.mem_singleton.mp mem
  rw [pr] at hit
  exact hit.trans (Nat.mod_eq_of_lt small)


/-- Every original buyer with v₂(X)=5 and 2^28 dividing 1+X/32. -/
theorem pay {P : ℕ → Prop} (inv : Inv P) (u : ℕ) (low : Below old P (82+576*(5149247485+8589934592*u))) : Q P (82+576*(5149247485+8589934592*u)) := by
  let j := 2455+4096*u
  have site : (82+576*(5149247485+8589934592*u))=Row314RunFive16Shield.buyer j := by
    unfold Row314RunFive16Shield.buyer j; omega
  have nd : ¬Discounted (82+576*(5149247485+8589934592*u)) := by
    rw [site]
    exact Row314RunFive16Unmarked.no_discount Extra j
  by_cases held : Shield (82+576*(5149247485+8589934592*u))
  · have ph := Row314RunFive16Shield.locate held j site
    have hu : u%59049=40491 := narrow 2455 u (a:=4096) (r:=40491) ph rfl (by decide +kernel) (by decide +kernel)
    let n := u/59049
    have decomp : u=40491+59049*n := by
      dsimp only [n];rw [←hu,Nat.mod_add_div]
    have dst : (82+576*(5149247485+8589934592*u))=Row314RunFive28SinglePhysical.buyer28 n := by unfold Row314RunFive28SinglePhysical.buyer28; omega
    rw [dst] at low ⊢
    exact Row314RunFive28SinglePhysical.pay28 inv n low
  · exact unmarked_unshielded (extra:=Extra) inv
      (show Row314OwnTwoLift.OwnOne (82+576*(5149247485+8589934592*u)) by constructor <;> omega) held nd low

#print axioms pay
end CollatzConjecture.Row314RunFiveWhole28Single
