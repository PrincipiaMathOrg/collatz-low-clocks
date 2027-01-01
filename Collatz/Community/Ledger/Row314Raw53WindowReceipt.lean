import Collatz.Community.Ledger.Row314SignedFloorBuyer
import Collatz.Community.Ledger.Row314Shared54Source

namespace CollatzConjecture.Row314Raw53WindowReceipt
open Function
open Row314DirectAffineCoupons (Form val stock)
open Row314RegisteredCarryCharts (Chart source buyer)
open Row314SignedCarryBuyer (Sign)

inductive Entry where
  | floor (r m : ℕ) (donor : Form) (clock : ℕ) (crossed : Bool) (sign : Sign)
      (price : ∀ k, stock (val donor k) = val donor k)
  | carry (chart : Chart) (sign : Sign)

def origin : Entry → ℕ × ℕ
  | .floor r m _ _ _ _ _ => (r,m)
  | .carry c _ => (c.residue,c.modulus)

def upper : Entry → Sign
  | .floor _ _ _ _ _ z _ => z
  | .carry _ z => z

def checked : Entry → Bool
  | .floor r m d h cross z _ => Row314SignedFloorBuyer.check r m d h cross z
  | .carry c z => Row314SignedCarryBuyer.check c .zero z

def accepts (e : Entry) (s : ℕ) : Prop :=
  ∃ k, s = (origin e).1 + (origin e).2*k ∧
    (upper e).Admits (shortcutStep^[24] (9*val source s-1))

theorem subray (d : Form) (a b t u : ℕ)
    (first : d.1=a+b*t) (stride : d.2=b*u)
    (priced : ∀ k, stock (a+b*k) = a+b*k) (j : ℕ) : stock (val d j) = val d j := by
  have eqn : val d j = a+b*(t+u*j) := by
    change d.1+d.2*j = _
    rw [first, stride]
    ring
  rw [eqn, priced]

theorem selected (e : Entry) (ok : checked e = true) (s : ℕ) (hit : accepts e s)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : Row314CommonRank.Below Row314CriticalOriginal.old P (buyer s)) :
    ThreeLowPairRank.Q P (buyer s) := by
  obtain ⟨k,rfl,sign⟩ := hit
  cases e with
  | floor r m d h cross z price =>
    exact Row314SignedFloorBuyer.original r m d h cross z price ok k sign inv below
  | carry c z =>
    exact Row314SignedCarryBuyer.original c .zero z ok k trivial sign inv below

#print axioms subray
#print axioms selected
end CollatzConjecture.Row314Raw53WindowReceipt
