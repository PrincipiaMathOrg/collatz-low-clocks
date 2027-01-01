import Collatz.Community.Ledger.Row314Exact30PortableOriginal

namespace CollatzConjecture.Row314Exact30PortableWallets
open Row314Exact30WalletPage (Price Coupon)
open Row314Exact30PortableOriginal (erasePrice eraseCoupon)
namespace Arithmetic
abbrev Ray := Row314Exact30PortableChecks.Ray
abbrev Coupon := Row314Exact30PortableChecks.Coupon
end Arithmetic

def restore (c : Arithmetic.Coupon) : Coupon :=
  let e := c.entry
  ⟨c.price, ⟨e.word,e.modulus,e.offset,e.binaryStride,e.signs,e.donorBase,e.donorStep,e.fee,
              e.crossed,e.sourceClock,e.donorClock,e.configuration,e.wallet⟩⟩

theorem erase_restore (c : Arithmetic.Coupon) : eraseCoupon (restore c) = c := rfl

inductive Wallets : List Arithmetic.Ray → Type where
  | nil : Wallets []
  | cons {rs} (p : Price) (tail : Wallets rs) : Wallets (erasePrice p :: rs)

def Wallets.prices {rs} : Wallets rs → List Price
  | .nil => []
  | .cons p tail => p :: tail.prices

theorem Wallets.erase_prices {rs} (ws : Wallets rs) : ws.prices.map erasePrice = rs := by
  induction ws with
  | nil => rfl
  | cons p tail ih => exact congrArg (List.cons (erasePrice p)) ih

theorem erase_items (items : List Arithmetic.Coupon) : (items.map restore).map eraseCoupon = items := by
  induction items with
  | nil => rfl
  | cons c cs ih => exact congrArg (List.cons c) ih

theorem Wallets.checked {rays : Array Arithmetic.Ray} (ws : Wallets rays.toList)
    (items : List Arithmetic.Coupon)
    (h : items.all (Row314Exact30PortableChecks.check rays) = true) :
    (items.map restore).all (Row314Exact30WalletPage.check ws.prices.toArray) = true := by
  rw [←Row314Exact30PortableOriginal.page]
  have hp : ws.prices.toArray.map erasePrice = rays := by
    have hl : (ws.prices.toArray.map erasePrice).toList = rays.toList := by
      simpa using ws.erase_prices
    simpa using congrArg List.toArray hl
  rwa [erase_items,hp]

#print axioms erase_restore
#print axioms Wallets.checked
end CollatzConjecture.Row314Exact30PortableWallets
