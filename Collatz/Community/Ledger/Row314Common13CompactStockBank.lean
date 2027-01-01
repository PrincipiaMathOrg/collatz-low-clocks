import Collatz.Community.Ledger.Row314Common13CompactStock001
import Collatz.Community.Ledger.Row314Common13CompactStock002
import Collatz.Community.Ledger.Row314Common13CompactStock003
import Collatz.Community.Ledger.Row314Common13CompactStock004
import Collatz.Community.Ledger.Row314Common13CompactStock005
import Collatz.Community.Ledger.Row314Common13CompactStock006
import Collatz.Community.Ledger.Row314Common13CompactStock007
import Collatz.Community.Ledger.Row314Common13CompactStock008
import Collatz.Community.Ledger.Row314Common13CompactStock009
import Collatz.Community.Ledger.Row314Common13CompactStock010
import Collatz.Community.Ledger.Row314Common13CompactStock011
import Collatz.Community.Ledger.Row314Common13CompactStock012
import Collatz.Community.Ledger.Row314Common13CompactStock013
import Collatz.Community.Ledger.Row314Common13CompactStockPilot


namespace CollatzConjecture.Row314Common13CompactStock
open Row314RunOneSourceOriginal (stock)
open Row314Common13WalletAffine (Ray Registered accepts val)

def entry (i : Fin 3437) : StockEntry :=
  if h0 : i.val < 256 then page000[i.val-0]'(by rw [size000]; omega) else
    if h1 : i.val < 512 then page001[i.val-256]'(by rw [size001]; omega) else
      if h2 : i.val < 768 then page002[i.val-512]'(by rw [size002]; omega) else
        if h3 : i.val < 1024 then page003[i.val-768]'(by rw [size003]; omega) else
          if h4 : i.val < 1280 then page004[i.val-1024]'(by rw [size004]; omega) else
            if h5 : i.val < 1536 then page005[i.val-1280]'(by rw [size005]; omega) else
            if h6 : i.val < 1792 then page006[i.val-1536]'(by rw [size006]; omega) else
            if h7 : i.val < 2048 then page007[i.val-1792]'(by rw [size007]; omega) else
            if h8 : i.val < 2304 then page008[i.val-2048]'(by rw [size008]; omega) else
            if h9 : i.val < 2560 then page009[i.val-2304]'(by rw [size009]; omega) else
            if h10 : i.val < 2816 then page010[i.val-2560]'(by rw [size010]; omega) else
            if h11 : i.val < 3072 then page011[i.val-2816]'(by rw [size011]; omega) else
            if h12 : i.val < 3328 then page012[i.val-3072]'(by rw [size012]; omega) else
            page013[i.val-3328]'(by rw [size013]; omega)
theorem original (i : Fin 3437) : Registered (entry i).val := (entry i).property

def lookup (id : Nat) : Option Ray :=
  if h : id < 3437 then some (entry ⟨id,h⟩).val else none

theorem present (id : Nat) : (lookup id).isSome = true ↔ id < 3437 := by
  by_cases h : id < 3437 <;> simp [lookup,h]

theorem lookup_original {id : Nat} {r : Ray} (h : lookup id = some r) : Registered r := by
  by_cases lim : id < 3437
  · have equal : (entry ⟨id,lim⟩).val = r := by simpa [lookup,lim] using h
    exact equal ▸ original _
  · simp [lookup,lim] at h

def fits (id d ds cap : Nat) : Bool :=
  match lookup id with
  | some r => accepts r d ds cap
  | none => false

theorem budget {id d ds cap : Nat} (h : fits id d ds cap = true) (k : Nat) :
    stock (d+ds*k) ≤ cap*(d+ds*k) := by
  cases got : lookup id with
  | none => simp [fits,got] at h
  | some r =>
    have good : accepts r d ds cap = true := by simpa [fits,got] using h
    exact Row314Common13WalletAffine.bound (lookup_original got) good k

#print axioms budget
end CollatzConjecture.Row314Common13CompactStock
