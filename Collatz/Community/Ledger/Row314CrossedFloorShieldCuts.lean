import Collatz.Community.Ledger.Row314BatchShieldCrossed
import Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion

namespace CollatzConjecture.Row314CrossedFloorShieldCuts
open Row314BatchShieldCrossed (binaryParam Cut)
open Row314BatchRetainedShield (stock)
open Row314CommonRank (parent Below)
open Row314CrossedBinaryBook (buyer p)
open ThreeRow224Closed (scale)
open ThreeHeightSixGateCertificates (value)
open ThreeLowPairRank (Q)
open private Extra Callback from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
open private empty_promotion from Collatz.Community.Ledger.Row314BatchPointed
set_option exponentiation.threshold 2048

/-- The new rank removes stock-crossed owners. A graph-free caller cannot
re-enter its callbacks as a discounted terminal belonging to another owner. -/
theorem not_callback_of_stock_crossed {h m r : ℕ}
    (reg : (m,r) ∈ Row314BatchShieldGeometry.charts) (addr : parent h % m = r)
    (crossed : Row314PaidCrossed.Crossed stock h) : ¬Callback h := by
  rintro (⟨res,_⟩|marked)
  · exact res.2.2.2.2 (Or.inr (Or.inr crossed))
  · exact Row314BatchShieldCrossed.unmarked reg addr marked

private theorem swapped_crossed {h : ℕ} (hit : Original54CrossedRank.Swapped stock (parent h)) :
    Row314PaidCrossed.Crossed stock h := by
  obtain ⟨d,i,j,k,l,pos,row,lt,up,low⟩ := hit
  exact ⟨d,pos,row,lt,⟨k,l,low⟩,⟨i,j,up⟩⟩

private theorem stock729 (z : ℕ) :
    Original54CrossedRank.Swapped stock (parent (Row314ShieldCatalogueCoverage.index (2+2^119*z))) := by
  change Original54CrossedRank.Swapped stock
    (Row314TariffBottom.parent (Row314ShieldCatalogueCoverage.index (2+2^119*z)))
  rw [←Row314ShieldOutsideAtMiddle.crossed_caller]
  apply Row314ShieldOutsideCataloguePurchases.swapped
  have hw := Row314ShieldOutsideAtMiddle.helper_weight (fun _ => False) scale z
  have bw := Row314ShieldOutsideAtMiddle.middle_caller_weight (fun _ => False) scale (2+2^119*z)
  rw [empty_promotion] at hw bw
  change stock (value Row314ShieldOutsideCataloguePurchases.helper z) = _ at hw
  change stock (value Row314ShieldCatalogueCoverage.caller (2+2^119*z)) = _ at bw
  have chart : value Row314ShieldOutsideCataloguePurchases.caller z =
      value Row314ShieldCatalogueCoverage.caller (2+2^119*z) :=
    Row314ShieldOutsideCataloguePurchases.crossed_chart z
  rw [hw,chart,bw,←chart]
  exact (Row314ShieldOutsideCataloguePurchases.uniform_fee_iff (2^30)).2 (by decide) z

theorem cut_not_callback {h : ℕ} (hit : Cut h) : ¬Callback h := by
  rcases hit with ⟨u,eq,book⟩ | ⟨z,rfl⟩
  · apply not_callback_of_stock_crossed (m:=2038431744) (r:=1744190866) (by decide)
    · rw [eq]
      simp only [buyer,p,binaryParam]
      omega
    · apply swapped_crossed
      rw [eq]
      exact Row314BatchShieldCrossed.binary_stock u book
  · apply not_callback_of_stock_crossed (m:=8153726976) (r:=2117954962) (by decide)
    · simp only [parent,Row314ShieldCatalogueCoverage.index]
      omega
    · exact swapped_crossed (stock729 z)

theorem cut_pay {h : ℕ} {P : ℕ → Prop} (inv : ∀ b, P b ↔ P (shortcutStep b))
    (hit : Cut h) (below : Below Row314CrossedFloorBatchCriterion.weight P (parent h)) :
    Q P (parent h) := Row314BatchShieldCrossed.cut_pay (extra:=Extra) inv hit below

#print axioms not_callback_of_stock_crossed
#print axioms cut_not_callback
#print axioms cut_pay
end CollatzConjecture.Row314CrossedFloorShieldCuts
