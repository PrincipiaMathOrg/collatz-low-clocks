import Collatz.Community.Ledger.Row314SignedFloorBuyer
import Collatz.Community.Ledger.Row314VolunteerAffineByteReplay

namespace CollatzConjecture.Row314Raw53DirectBook

open Row314DirectAffineCoupons (Form stock cut val upper val_cut)
open Row314RegisteredCarryCharts (buyer)
open Row314SignedFloorBuyer (sourceForm)
set_option autoImplicit false

structure Wallet where
  form : Form
  price : ∀ k, stock (val form k) = val form k

structure Chart where
  wallet : Wallet
  r : ℕ
  m : ℕ
  start : ℕ
  stride : ℕ
  horizon : ℕ
  crossed : Bool

def agrees (h : ℕ) (x y : Form) : Bool :=
  match Row314VolunteerAffineByteReplay.replay 24 x.1 x.2,
        Row314VolunteerAffineByteReplay.replay h y.1 y.2 with
  | some a, some b => a == b
  | _, _ => false

theorem agrees_eq (h : ℕ) (x y : Form) :
    agrees h x y = Row314SignedCarryBuyer.signedAgree .zero 24 h x y := by
  delta agrees Row314SignedCarryBuyer.signedAgree
  simp only [Row314VolunteerAffineByteReplay.replay_eq_run] <;>
    cases Row314AffineWordReplay.run 24 x.1 x.2 <;>
    cases Row314AffineWordReplay.run h y.1 y.2 <;> rfl

def checked (c : Chart) : Bool :=
  let s := sourceForm c.r c.m
  let d := cut c.wallet.form c.start c.stride
  decide (0 < d.1 ∧ d.1 % 9 = 1 ∧ d.2 % 9 = 0 ∧
    d.1 < 2^65*s.1 ∧ d.2 ≤ 2^65*s.2) &&
  (if c.crossed then agrees c.horizon s (upper d) && agrees c.horizon (upper s) d
   else agrees c.horizon s d && agrees c.horizon (upper s) (upper d))

theorem original (c : Chart) (ok : checked c = true) (k : ℕ) {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : Row314CommonRank.Below Row314CriticalOriginal.old P (buyer (c.r+c.m*k))) :
    ThreeLowPairRank.Q P (buyer (c.r+c.m*k)) := by
  apply Row314SignedFloorBuyer.original c.r c.m (cut c.wallet.form c.start c.stride)
    c.horizon c.crossed .zero _ _ k True.intro inv below
  · intro j
    rw [val_cut]
    exact c.wallet.price _
  · delta Row314SignedFloorBuyer.check
    simpa only [checked, agrees_eq] using ok

def Covers (book : List Chart) (s : ℕ) : Prop :=
  ∃ c ∈ book, ∃ k, s = c.r+c.m*k

theorem selected (book : List Chart) (verified : book.all checked = true) {s : ℕ}
    (hit : Covers book s) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : Row314CommonRank.Below Row314CriticalOriginal.old P (buyer s)) :
    ThreeLowPairRank.Q P (buyer s) := by
  obtain ⟨c, member, k, rfl⟩ := hit
  exact original c (List.all_eq_true.mp verified c member) k inv below

#print axioms agrees_eq
#print axioms original
#print axioms selected
end CollatzConjecture.Row314Raw53DirectBook
