import Collatz.Community.Ledger.Row314DirectAffineCoupons
import Collatz.Community.Ledger.Row314RunOneSourceOriginalClient

namespace CollatzConjecture.Row314Shared32DirectBook
open Row314DirectAffineCoupons (Form val cut valid grant val_cut stock Bought)
open Row314RunOneSourceOriginalClient (Witness consume selected_stock funded_of_witness)

abbrev source : Form := (104845689586796338,519400496868360192)
abbrev Span (r m : Nat) := ∀ k, Bought (val source (r+m*k))
abbrev markedBuyer (n : Nat) :=
  3536083691794+4947802324992*(234612992+1162261467*n)

structure Price where
  chart : Form
  fee : Nat
  wallet : ∀ k, stock (val chart k) = fee * val chart k

structure Entry where
  r : Nat
  m : Nat
  price : Nat
  first : Nat
  stride : Nat
  crossed : Bool
  clock : Nat

def check (prices : Array Price) (c : Entry) : Bool :=
  match prices[c.price]? with
  | none => false
  | some p => valid (cut source c.r c.m) (cut p.chart c.first c.stride) 43 c.clock p.fee c.crossed

theorem span {prices : Array Price} {c : Entry} (ok : check prices c = true) : Span c.r c.m := by
  cases h : prices[c.price]? with
  | none => simp [check,h] at ok
  | some p =>
    have test : valid (cut source c.r c.m) (cut p.chart c.first c.stride) 43 c.clock p.fee c.crossed = true := by
      simpa only [check,h] using ok
    have paid (k : ℕ) : stock (val (cut p.chart c.first c.stride) k) ≤ p.fee * val (cut p.chart c.first c.stride) k := by
      rw [val_cut]
      exact (p.wallet _).le
    intro k
    rw [← val_cut]
    exact grant paid test k

theorem original {n : Nat} (w : Witness (val source n)) {P : Nat → Prop}
    (inv : ∀ x, P x ↔ P (shortcutStep x))
    (low : Row314CommonRank.Below Row314CriticalOriginal.old P (markedBuyer n)) :
    ThreeLowPairRank.Q P (markedBuyer n) := by
  let j := 374696+524288*(234612992+1162261467*n)
  have buyer : markedBuyer n = 82+576*(14923+16384*j) := by unfold markedBuyer j; omega
  rw [buyer] at low ⊢
  apply consume j _ inv low
  intro h t address hit
  have index : t = 105832+524288*n := by unfold j at hit; omega
  have address' : 273737926450+990677827584*t = val source n := by rw [index]; unfold val source; omega
  have price := selected_stock t
  rw [address'] at address price
  exact funded_of_witness address price w

theorem original_at {prices : Array Price} {cs : List Entry} (good : cs.all (check prices) = true)
    {c : Entry} (mem : c ∈ cs) (k : Nat) {P : Nat → Prop}
    (inv : ∀ x, P x ↔ P (shortcutStep x))
    (low : Row314CommonRank.Below Row314CriticalOriginal.old P (markedBuyer (c.r+c.m*k))) :
    ThreeLowPairRank.Q P (markedBuyer (c.r+c.m*k)) :=
  original (span (List.all_eq_true.mp good c mem) k) inv low

#print axioms span
#print axioms original
#print axioms original_at
end CollatzConjecture.Row314Shared32DirectBook
