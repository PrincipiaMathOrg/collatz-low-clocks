import Collatz.Community.Ledger.WalletFirstTernarySource
namespace CollatzConjecture.WalletMiddleTernarySource
open Row314CommonRank (parent Guard)
open Row314ResidualBuyerRank (Source)
open Row314FootRank (Foot)
open Row314CostedPointed (terminal)
open Row314LocalizedFootprints (LowDonors)
open Row314TwoFamilyIndependentFootprints (Donors)
open Row314TwoFamilyIndependentPointed (Keep)
open Row314OwnOneFullGradeTable (grade)
open OriginalMarkedOwner (Mark tariff)
open WalletNativeOwnerBudget (Eligible)
open private Extra from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
set_option exponentiation.threshold 2048

abbrev OnFloor := Row314StratifiedPrice.Floor LowDonors
def indices : List ℕ := [63111,32493,58251]

theorem middle_price {h : ℕ} (five : h%8=7) (eligible : Eligible h)
    (off : ¬OnFloor (parent h)) : tariff (parent h)=2^65*parent h := by
  classical
  have row : parent h%2304=2098 := by unfold parent;omega
  have nr : ¬Row314OwnThreeFourFive.Raised (parent h) := by
    have ns := eligible.2.1
    unfold Row314OwnThreeFourFive.Raised parent
    omega
  have kp : Keep (parent h) := by
    rcases eligible.1 with ⟨even,_⟩|⟨_,kept⟩
    · omega
    · exact kept
  have mid := ((Row314TwoFamilyIndependentFootprints.protected_five_iff _).mp kp).resolve_left off
  have loc : parent h=2098+2304*(parent h/2304) := by omega
  have live : ThreeRow224Price.Live (parent h) := loc ▸ Original54CrossedRank.h2live _
  change ThreeRow314Price.weight ThreeRow224Closed.scale _ _ (parent h)=_
  rw [ThreeRow314Price.at_open314 live (by omega)]
  unfold Row314TwoFamilyIndependentPointed.fee
  rw [Row314TwoFamilyPrice.off_six (b:=parent h) grade (by omega),
    Row314FlexiblePrice.at_not_one (b:=parent h) grade (by omega)]
  have price : Row314StratifiedPrice.price LowDonors Donors grade (parent h)=Row314StratifiedPrice.middleCharge := by
    simp [Row314StratifiedPrice.price,row,nr,kp,off,mid]
  rw [price];rfl

theorem paid {h : ℕ} (five : h%8=7) (off : ¬OnFloor (parent h))
    (hit : (h/8)%3^11∈indices) : ¬Eligible h := by
  intro eligible
  have cost := (middle_price five eligible off).ge
  have loc : parent h=2098+2304*((h/8)%3^11+3^11*((h/8)/3^11)) := by
    rw [Nat.mod_add_div];unfold parent;omega
  simp only [indices,List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with h0|h1|h2
  · rw [h0] at loc;exact WalletFirstTernaryPay.excluded_v63111 _ loc cost eligible
  · rw [h1] at loc;exact WalletFirstTernaryPay.excluded_v32493 _ loc cost eligible
  · rw [h2] at loc;exact WalletFirstTernaryPay.excluded_v58251 _ loc cost eligible

def AllPurchased (b : ℕ) : Prop := ∀ j,j%8=7 → terminal j b →
  (j/8)%3^31∈WalletFirstTernarySource.indices ∨ ((j/8)%3^11∈indices ∧ ¬OnFloor (parent j))

theorem not_marked {b : ℕ} (all : AllPurchased b) : ¬Mark Extra b := by
  rintro ⟨_,j,gd,eligible,five,site,_⟩
  rcases all j five site with u | ⟨m,off⟩
  · exact WalletFirstTernarySource.paid gd five u eligible
  · exact paid five off m eligible

theorem outside {h : ℕ} (off : ¬Foot (parent h)) (all : AllPurchased (parent h)) : ¬Source h := by
  intro src
  rcases src.stalled with ⟨_,shield⟩ | ⟨m,_⟩
  · exact off (Row314RebookedFootprints.shield_foot (Row314CarrySixShield.subset shield))
  · exact not_marked all m

#print axioms middle_price
#print axioms paid
#print axioms outside
end CollatzConjecture.WalletMiddleTernarySource
