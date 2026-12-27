import Collatz.Community.Ledger.Row314Common13TicketData
import Collatz.Community.Ledger.Row314Common13CompactStockPilot
import Collatz.Community.Ledger.Row314Common13CompactStock001
import Collatz.Community.Ledger.Row314Common13CompactStock002
import Collatz.Community.Ledger.Row314Common13CompactStock003
import Collatz.Community.Ledger.Row314Common13CompactStock004
import Collatz.Community.Ledger.Row314Common13CompactStock005
import Collatz.Community.Ledger.Row314Common13CompactStock006
import Collatz.Community.Ledger.Row314Common13CompactStock007
import Collatz.Community.Ledger.Row314Common13CompactStock008

namespace CollatzConjecture.Row314Common13EvenCompactWallet

open Row314Common13CompactStock
open Row314Common13WalletAffine (Ray Registered accepts)
open Row314Common13TicketData (Entry)
open Row314Common13PricedTable (Wallet)

def ray (id : Fin 2236) : StockEntry :=
  if h0 : id.val < 256 then page000[id.val-0]'(by rw [size000]; omega) else
    if h1 : id.val < 512 then page001[id.val-256]'(by rw [size001]; omega) else
      if h2 : id.val < 768 then page002[id.val-512]'(by rw [size002]; omega) else
        if h3 : id.val < 1024 then page003[id.val-768]'(by rw [size003]; omega) else
          if h4 : id.val < 1280 then page004[id.val-1024]'(by rw [size004]; omega) else
            if h5 : id.val < 1536 then page005[id.val-1280]'(by rw [size005]; omega) else
              if h6 : id.val < 1792 then page006[id.val-1536]'(by rw [size006]; omega) else
                if h7 : id.val < 2048 then page007[id.val-1792]'(by rw [size007]; omega) else
                  page008[id.val-2048]'(by rw [size008]; omega)

theorem registered (id : Fin 2236) : Registered (ray id).val := (ray id).property

def routed (e : Entry) : Bool :=
  if h : e.wallet < 2236 then accepts (ray ⟨e.wallet,h⟩).val e.donorBase e.donorStep e.fee
  else false

theorem wallet {a b : ℕ} (e : Entry) (valid : e.valid a b = true) (price : routed e = true) :
    Wallet a b e.toTicket := by
  apply e.wallet_of_registered valid
  by_cases h : e.wallet < 2236
  · have fit : accepts (ray ⟨e.wallet,h⟩).val e.donorBase e.donorStep e.fee = true :=
      by simpa only [routed, dif_pos h] using price
    exact Row314Common13WalletAffine.bound (registered ⟨e.wallet,h⟩) fit
  · simp only [routed, dif_neg h, Bool.false_eq_true] at price

def block (rows : Array Entry) (start len : ℕ) : Bool :=
  (List.range len).all fun k => (rows[start+k]?).any routed

theorem of_block {rows : Array Entry} {start len i : ℕ} (proof : block rows start len = true)
    (hi : i < rows.size) (lower : start ≤ i) (upper : i < start+len) :
    routed (rows[i]'hi) = true := by
  have inside : i-start < len := by omega
  have atIndex : (rows[start+(i-start)]?).any routed = true :=
    List.all_eq_true.mp proof (i-start) (List.mem_range.mpr inside)
  have same : start+(i-start)=i := by omega
  simpa only [same, getElem?_pos rows i hi, Option.any_some] using atIndex

#print axioms registered
#print axioms wallet
end CollatzConjecture.Row314Common13EvenCompactWallet
