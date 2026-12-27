import Collatz.Community.Ledger.WalletFirstTernaryPay
import Collatz.Community.Ledger.WalletGlobalFloorOriginal
namespace CollatzConjecture.WalletFirstTernarySource
open Row314CommonRank (parent Guard)
open Row314ResidualBuyerRank (Source)
open Row314FootRank (Foot)
open Row314CostedPointed (terminal)
open OriginalMarkedOwner (Mark)
open WalletNativeOwnerBudget (Eligible)
open private Extra from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
set_option exponentiation.threshold 2048

def indices : List ℕ := [565260138436564,191605861672201,445801613456674,19615442906845,551720409349015,344474263022401,147737635886941]
theorem paid {h : ℕ} (gd : Guard h) (five : h%8=7)
    (hit : (h/8)%3^31∈indices) : ¬ Eligible h := by
  have loc : parent h=2098+2304*((h/8)%3^31+3^31*((h/8)/3^31)) := by
    rw [Nat.mod_add_div]; unfold parent;omega
  simp only [indices,List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with h0|h1|h2|h3|h4|h5|h6
  · rw [h0] at loc;exact WalletFirstTernaryPay.excluded_v565260138436564 _ loc gd
  · rw [h1] at loc;exact WalletFirstTernaryPay.excluded_v191605861672201 _ loc gd
  · rw [h2] at loc;exact WalletFirstTernaryPay.excluded_v445801613456674 _ loc gd
  · rw [h3] at loc;exact WalletFirstTernaryPay.excluded_v19615442906845 _ loc gd
  · rw [h4] at loc;exact WalletFirstTernaryPay.excluded_v551720409349015 _ loc gd
  · rw [h5] at loc;exact WalletFirstTernaryPay.excluded_v344474263022401 _ loc gd
  · rw [h6] at loc;exact WalletFirstTernaryPay.excluded_v147737635886941 _ loc gd

def AllPurchased (B : ℕ) : Prop := ∀ j, j%8=7 → terminal j B → (j/8)%3^31∈indices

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
end CollatzConjecture.WalletFirstTernarySource
