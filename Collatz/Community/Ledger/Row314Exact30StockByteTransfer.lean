import Collatz.Community.Ledger.Row314Exact30StockByte
import Collatz.Community.Ledger.Row314VolunteerAffineByteReplay
import Collatz.Community.Ledger.Row314Exact30PortableOriginal

namespace CollatzConjecture.Row314Exact30StockByteTransfer
open Row314Exact30PortableChecks (Ray Coupon Entry)
theorem blocks_eq (n k a s : Nat) : Row314Exact30StockByte.blocks n k a s =
    Row314VolunteerAffineByteReplay.blocks n k a s := by
  induction n generalizing a s with
  | zero => rfl
  | succ n ih =>
    have step : Row314Exact30StockByte.fast8 a s = Row314VolunteerAffineByteReplay.fast8 a s := rfl
    simp only [Row314Exact30StockByte.blocks,Row314VolunteerAffineByteReplay.blocks,step]
    cases Row314VolunteerAffineByteReplay.fast8 a s with
    | none => rfl
    | some x => exact ih _ _
theorem run_eq (n a s : Nat) : Row314Exact30StockByte.replay n a s = Row314Exact30PortableChecks.run n a s := by
  unfold Row314Exact30StockByte.replay
  rw [blocks_eq]
  have authentic := Row314VolunteerAffineByteReplay.replay_eq_run n a s
  change Row314VolunteerAffineByteReplay.blocks (n/8) (n%8) a s =
    Row314AffineWordReplay.run n a s at authentic
  refine Eq.trans authentic ?_
  clear authentic
  induction n generalizing a s with
  | zero => rfl
  | succ n ih => simp only [Row314AffineWordReplay.run,Row314Exact30PortableChecks.run,ih]
theorem check (prices : Array Ray) (c : Coupon) :
    Row314Exact30StockByte.check prices c = Row314Exact30PortableChecks.check prices c := by
  have contact (e : Entry) : Row314Exact30StockByte.contacts e = Row314Exact30PortableChecks.contacts e := by
    unfold Row314Exact30StockByte.contacts Row314Exact30PortableChecks.contacts
    simp only [run_eq]
    let a := Row314Exact30PortableChecks.intercept + Row314Exact30PortableChecks.slope*e.first
    let b := Row314Exact30PortableChecks.slope*e.stride
    cases h1 : Row314Exact30PortableChecks.run e.sourceClock a b <;>
      cases h2 : Row314Exact30PortableChecks.run e.sourceClock (9*a-1) (9*b) <;>
      cases h3 : Row314Exact30PortableChecks.run e.donorClock e.donorBase e.donorStep <;>
      cases h4 : Row314Exact30PortableChecks.run e.donorClock (9*e.donorBase-1) (9*e.donorStep) <;>
      simp only [a,b] at h1 h2 <;> simp only [h1,h2,h3,h4]
  unfold Row314Exact30StockByte.check Row314Exact30PortableChecks.check
  cases hit : prices[c.price]? with
  | none => rfl
  | some r => rw [contact]
theorem original_page (prices : Array Row314Exact30WalletPage.Price) (rows : List Row314Exact30WalletPage.Coupon) :
    (rows.map Row314Exact30PortableOriginal.eraseCoupon).all
      (Row314Exact30StockByte.check (prices.map Row314Exact30PortableOriginal.erasePrice)) =
      rows.all (Row314Exact30WalletPage.check prices) := by
  have same : Row314Exact30StockByte.check (prices.map Row314Exact30PortableOriginal.erasePrice) =
      Row314Exact30PortableChecks.check (prices.map Row314Exact30PortableOriginal.erasePrice) :=
    funext (check _)
  rw [same]
  exact Row314Exact30PortableOriginal.page prices rows
#print axioms run_eq
#print axioms original_page
end CollatzConjecture.Row314Exact30StockByteTransfer
