import Collatz.Community.Ledger.Row314B02HeightSeam
import Collatz.Community.Ledger.Row314Shared54Floor002
import Collatz.Community.Ledger.Row314BatchMixedPrice

/-! Wallet 49 pays every retained even cofactor on the height-17 B02 Carry. -/
namespace CollatzConjecture.Row314B02EvenWallet49

open Row314B02HeightSeam (seam retained)
open Row314CommonRank (Below)
open Row314CostedPointed (K)
open Row314CriticalOriginal (old)
open Row314CriticalTransfer (Inv)
open Row314SmallerTransfers (Meets)
open ThreeLowPairRank (Q)
open private Discounted Extra stock from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
open private meet_labels from Collatz.Community.Ledger.Row314CommonRank

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

def donor (n : ℕ) : ℕ := 7219585900997347055014450 + 14705034175914416730537984*n

theorem registration (n : ℕ) :
    donor n = 70029874 + 1207959552*(5976678514643963+12173449145352192*n) := by
  unfold donor
  omega

theorem stock_at (n : ℕ) : stock (donor n) = donor n := by
  rw [registration]
  exact Row314Shared54Coupons.wallet49 _

theorem earlier (n : ℕ) (ret : ¬ Discounted (seam (2*n))) :
    old (donor n) < old (seam (2*n)) := by
  have fit : donor n < 2^30 * seam (2*n) := by
    change 7219585900997347055014450 + 14705034175914416730537984*n <
      1073741824*(68078103705866386+69331597085638656*(2*n))
    omega
  calc
    old (donor n) ≤ K * stock (donor n) := Row314BatchMixedPrice.ceiling Extra _
    _ = K * donor n := by rw [stock_at]
    _ < K * (2^30 * seam (2*n)) := Nat.mul_lt_mul_of_pos_left fit (Nat.succ_pos _)
    _ = old (seam (2*n)) := (Nat.mul_assoc K _ _).symm.trans (retained _ ret).symm

theorem paths (n : ℕ) :
    shortcutStep^[30] (seam (2*n)) = shortcutStep^[63] (donor n) ∧
    shortcutStep^[29] (9*seam (2*n)-1) = shortcutStep^[62] (9*donor n-1) := by
  have b : seam (2*n) = 68078103705866386+138663194171277312*n := by unfold seam; omega
  have u : 9*seam (2*n)-1 = 612702933352797473+1247968747541495808*n := by unfold seam; omega
  have v : 9*donor n-1 = 64976273108976123495130049+132345307583229750574841856*n := by unfold donor; omega
  constructor
  · rw [b]
    exact (Row314AffineWordReplay.sound 30 68078103705866386 138663194171277312
      5968929353528126258 12157665459056928801 (by decide +kernel) n).trans
      (Row314AffineWordReplay.sound 63 7219585900997347055014450 14705034175914416730537984
        5968929353528126258 12157665459056928801 (by decide +kernel) n).symm
  · rw [u,v]
    exact (Row314AffineWordReplay.sound 29 612702933352797473 1247968747541495808
      1326428745228472502 2701703435345984178 (by decide +kernel) n).trans
      (Row314AffineWordReplay.sound 62 64976273108976123495130049 132345307583229750574841856
        1326428745228472502 2701703435345984178 (by decide +kernel) n).symm

theorem original (n : ℕ) {P : ℕ → Prop} (inv : Inv P)
    (ret : ¬ Discounted (seam (2*n))) (below : Below old P (seam (2*n))) :
    Q P (seam (2*n)) := by
  obtain ⟨l,r⟩ := paths n
  have pay := below (donor n) (by unfold donor; omega) (by unfold donor; omega) (earlier n ret)
  have lo : Meets (seam (2*n)) (donor n) := ⟨30,63,l⟩
  have hi : Meets (9*seam (2*n)-1) (9*donor n-1) := ⟨29,62,r⟩
  exact (meet_labels inv lo).trans (pay.trans (meet_labels inv hi).symm)

#print axioms registration
#print axioms stock_at
#print axioms earlier
#print axioms paths
#print axioms original
end CollatzConjecture.Row314B02EvenWallet49
