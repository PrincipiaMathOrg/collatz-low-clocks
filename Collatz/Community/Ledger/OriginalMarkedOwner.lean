import Collatz.Community.Ledger.OriginalSmallOrdinaryDonor
import Collatz.Community.Ledger.HeavyLockFloorTariff
import Collatz.Community.Ledger.Row314CostedPointed
import Collatz.Community.Ledger.Row314TwoFamilyIndependentPointed
namespace CollatzConjecture.OriginalMarkedOwner
open Row314CommonRank (Guard parent Paid)
open Row314CostedPointed (Discounted Residual terminal cap)
open Row314TwoFamilyIndependentPointed (fee Keep)
open Row314TwoFamilyIndependentFootprints (Shield)
open OriginalSmallOrdinaryDonor (pin)
open private live_of_guard from Collatz.Community.Ledger.Row314CommonRank
open private positive from Collatz.Community.Ledger.Row314TwoFamilyIndependentPointed

noncomputable abbrev tariff := Row314CostedPointed.oldWeight Row314FootRank.high fee
abbrev Mark (extra : ℕ→Prop) := Discounted Row314FootRank.high fee Shield Keep extra

theorem donor_price : tariff pin = pin := HeavyLockFloorTariff.unit _ 0

theorem physical {h : ℕ} (guard : Guard h) : parent h ≤ tariff (parent h) := by
  have eq : tariff (parent h)=fee (parent h)*parent h := ThreeRow314Price.at_open314 (live_of_guard guard) (by unfold parent;omega)
  rw [eq];exact Nat.le_mul_of_pos_left _ (positive _)

theorem previous_miss {h : ℕ} (guard : Guard h) (unpaid : ¬Paid tariff h) (size : pin<parent h) :
    ¬ReachesOne (parent h) ∨ ¬ReachesOne (9*parent h-1) := by
  classical
  by_contra! both
  have cheap : tariff pin<tariff (parent h) := by rw [donor_price];exact size.trans_le (physical guard)
  exact unpaid (.inr (.inr (.inl (OriginalSmallOrdinaryDonor.price cheap both.1 both.2))))

theorem owner {extra : ℕ→Prop} {b : ℕ} (marked : Mark extra b) (size : cap*pin<b) :
    ∃ h,Guard h ∧ Residual Row314FootRank.high fee Shield Keep extra h ∧ h%8=7 ∧ terminal h b ∧
      pin<parent h ∧ (¬ReachesOne (parent h) ∨ ¬ReachesOne (9*parent h-1)) := by
  obtain ⟨_,h,g,unpaid,five,site,_⟩:=marked
  obtain ⟨z,sel,used,bound⟩:=site
  obtain ⟨w,selw,_,_,money⟩:=Row314CompFiveLocate.pick_spec (h/8)
  have eq : z=w:=Option.some.inj (sel.symm.trans selw)
  subst w
  have sc : b≤cap*parent h := bound.trans (Nat.mul_le_mul_right _ money)
  have more : pin<parent h := by
    by_contra! low
    exact (size.trans_le sc).not_ge (Nat.mul_le_mul_left _ low)
  exact ⟨h,g,unpaid,five,⟨z,sel,used,bound⟩,more,previous_miss g unpaid.2.2.2.1 more⟩
#print axioms donor_price
#print axioms physical
#print axioms previous_miss
#print axioms owner
end CollatzConjecture.OriginalMarkedOwner
