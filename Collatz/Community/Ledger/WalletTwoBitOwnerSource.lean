import Collatz.Community.Ledger.WalletTwoBitOwnerPay
import Collatz.Community.Ledger.WalletGlobalFloorOriginal
namespace CollatzConjecture.WalletTwoBitOwnerSource
open Row314CommonRank (parent Guard)
open Row314ResidualBuyerRank (Source)
open Row314FootRank (Foot)
open Row314CostedPointed (terminal)
open OriginalMarkedOwner (Mark)
open WalletNativeOwnerBudget (Eligible)
open private Extra from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
set_option exponentiation.threshold 2048

def indices : List ℕ := [584606041272489,706228712732147,208023010379663,86400338920005,546950679425627,425328007965969,802266980404451,680644308944793,566553069155757,688175740615415,411847545513263,290224874053605,149532042665983,214750327027797]
theorem paid {h : ℕ} (gd : Guard h) (five : h%8=7)
    (hit : (h/8)%(4*3^30)∈indices) : ¬ Eligible h := by
  have loc : parent h=2098+2304*((h/8)%(4*3^30)+(4*3^30)*((h/8)/(4*3^30))) := by
    rw [Nat.mod_add_div]; unfold parent;omega
  simp only [indices,List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13
  · rw [h0] at loc;exact WalletTwoBitOwnerPay.excluded_v584606041272489 _ loc gd
  · rw [h1] at loc;exact WalletTwoBitOwnerPay.excluded_v706228712732147 _ loc gd
  · rw [h2] at loc;exact WalletTwoBitOwnerPay.excluded_v208023010379663 _ loc gd
  · rw [h3] at loc;exact WalletTwoBitOwnerPay.excluded_v86400338920005 _ loc gd
  · rw [h4] at loc;exact WalletTwoBitOwnerPay.excluded_v546950679425627 _ loc gd
  · rw [h5] at loc;exact WalletTwoBitOwnerPay.excluded_v425328007965969 _ loc gd
  · rw [h6] at loc;exact WalletTwoBitOwnerPay.excluded_v802266980404451 _ loc gd
  · rw [h7] at loc;exact WalletTwoBitOwnerPay.excluded_v680644308944793 _ loc gd
  · rw [h8] at loc;exact WalletTwoBitOwnerPay.excluded_v566553069155757 _ loc gd
  · rw [h9] at loc;exact WalletTwoBitOwnerPay.excluded_v688175740615415 _ loc gd
  · rw [h10] at loc;exact WalletTwoBitOwnerPay.excluded_v411847545513263 _ loc gd
  · rw [h11] at loc;exact WalletTwoBitOwnerPay.excluded_v290224874053605 _ loc gd
  · rw [h12] at loc;exact WalletTwoBitOwnerPay.excluded_v149532042665983 _ loc gd
  · rw [h13] at loc;exact WalletTwoBitOwnerPay.excluded_v214750327027797 _ loc gd
def AllPurchased (B : ℕ) : Prop := ∀ j, j%8=7 → terminal j B → (j/8)%(4*3^30)∈indices

theorem not_marked {B : ℕ} (all : AllPurchased B) : ¬Mark Extra B := by
  intro m
  obtain ⟨_,j,gd,elig,five,site,_⟩ := m
  exact paid gd five (all j five site) elig

theorem outside {h : ℕ} (off : ¬Foot (parent h)) (all : AllPurchased (parent h)) : ¬Source h := by
  intro src
  rcases src.stalled with ⟨_,shield⟩ | ⟨m,_⟩
  · exact off (Row314RebookedFootprints.shield_foot (Row314CarrySixShield.subset shield))
  · exact not_marked all m
#print axioms paid
#print axioms not_marked
#print axioms outside
end CollatzConjecture.WalletTwoBitOwnerSource
