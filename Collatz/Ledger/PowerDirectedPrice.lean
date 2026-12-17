import Collatz.Ledger.PowerTritDoors
import Collatz.Ledger.PowerTritRecursion

/-!
# An input-dependent price for a directed derivation

Fix two physical prefixes. Start with 1 and one additional input.
Besides ordinary and funded reversible steps, use the single
direction 9x to 27x for odd x up to a chosen budget.
-/
namespace CollatzConjecture.PowerDirectedPrice
open Row314CriticalTransfer (Inv Valid)
open Row314CommonRank (Below)
open ThreeLowPairRank (Q)
open PowerTradedRank (rank)
open PowerTritFirst (Prior Gap)
set_option maxHeartbeats 4600000
set_option maxRecDepth 65000

def Funded (d b c : ℕ) :=
  Valid c ∧ (rank c < rank d ∨ PowerDoorOrder.rank c < PowerDoorOrder.rank b)

inductive Reach (d b a k : ℕ) : ℕ → Prop where
  | one : Reach d b a k 1
  | seed : Reach d b a k a
  | hop {y : ℕ} : Reach d b a k y → Reach d b a k (shortcutStep y)
  | back {y : ℕ} : Reach d b a k (shortcutStep y) → Reach d b a k y
  | left {c : ℕ} : Funded d b c → Reach d b a k c → Reach d b a k (9*c-1)
  | right {c : ℕ} : Funded d b c → Reach d b a k (9*c-1) → Reach d b a k c
  | trit {x : ℕ} : x%2=1 → x ≤ k → Reach d b a k (9*x) → Reach d b a k (27*x)

structure Closed (d b k : ℕ) (P : ℕ → Prop) : Prop where
  one : P 1
  inv : Inv P
  left : Below rank P d
  right : Below PowerDoorOrder.rank P b
  trit : ∀ x, x%2=1 → x ≤ k → P (9*x) → P (27*x)

variable {d b a c k t x y z : ℕ} {P : ℕ → Prop}

theorem closed (d b a k : ℕ) : Closed d b k (Reach d b a k) :=
  ⟨.one,fun _ => ⟨.hop,.back⟩,
    fun _ p r h => ⟨.left ⟨⟨p,r⟩,.inl h⟩,.right ⟨⟨p,r⟩,.inl h⟩⟩,
    fun _ p r h => ⟨.left ⟨⟨p,r⟩,.inr h⟩,.right ⟨⟨p,r⟩,.inr h⟩⟩,
    fun _ o l => .trit o l⟩

theorem Closed.funded (g : Closed d b k P) (h : Funded d b c) : Q P c :=
  h.2.elim (g.left _ h.1.1 h.1.2) (g.right _ h.1.1 h.1.2)

theorem Reach.sound (p : Reach d b a k y) (g : Closed d b k P) (s : P a) : P y := by
  induction p with
  | one => exact g.one
  | seed => exact s
  | hop _ ih => exact (g.inv _).mp ih
  | back _ ih => exact (g.inv _).mpr ih
  | left f _ ih => exact (g.funded f).mp ih
  | right f _ ih => exact (g.funded f).mpr ih
  | trit o l _ ih => exact g.trit _ o l ih

theorem Reach.mono (p : Reach d b a k y) (e : k ≤ t) : Reach d b a t y := by
  have g:=closed d b a t
  exact p.sound ⟨g.one,g.inv,g.left,g.right,fun _ o h => g.trit _ o (h.trans e)⟩ .seed

theorem Reach.trans (p : Reach d b a k x) (q : Reach d b x k y) : Reach d b a k y :=
  q.sound (closed _ _ _ _) p

theorem total (d b a : ℕ) (p : 0<y) : Reach d b a (203*y) y := by
  obtain ⟨_,_,w⟩:=PowerTritRecursion.total p
  have g:=closed d b a (203*y)
  exact w.sound g.inv g.trit g.one

theorem finite (d b a : ℕ) (p : 0<y) : ∃ k, Reach d b a k y :=
  ⟨_,total d b a p⟩

noncomputable def cost (d b a y : ℕ) : ℕ := by
  classical
  exact if h : 0<y then Nat.find (finite d b a h) else 0

theorem purchase (d b a : ℕ) (p : 0<y) : Reach d b a (cost d b a y) y := by
  classical
  unfold cost
  rw [dite_eq_left p]
  exact Nat.find_spec (finite d b a p)

theorem minimal (w : Reach d b a k y) : cost d b a y ≤ k := by
  classical
  unfold cost
  split
  · exact Nat.find_min' _ w
  omega

theorem bound (d b a : ℕ) (p : 0<y) : cost d b a y ≤ 203*y :=
  minimal (total d b a p)

theorem cost_iff (p : 0<y) : cost d b a y ≤ k ↔ Reach d b a k y :=
  ⟨fun h => (purchase _ _ _ p).mono h,minimal⟩

theorem triangle (d b a : ℕ) (p : 0<x) (q : 0<y) :
    cost d b a y ≤ max (cost d b a x) (cost d b x y) :=
  minimal (((purchase _ _ _ p).mono (le_max_left _ _)).trans
    ((purchase _ _ _ q).mono (le_max_right _ _)))

theorem without_extra (i : Inv P) (o : P 1) (l : Below rank P d)
    (r : Below PowerDoorOrder.rank P b) : Closed d b 0 P :=
  ⟨o,i,l,r,by intro x a g;omega⟩

theorem positive (i : Inv P) (o : P 1) (l : Below rank P d)
    (r : Below PowerDoorOrder.rank P b) (s : P a) (q : 0<y) (f : ¬P y) :
    0 < cost d b a y := by
  by_contra! e
  exact f (((cost_iff q).mp e).sound (without_extra i o l r) s)

#print axioms closed
#print axioms Closed.funded
#print axioms Reach.sound
#print axioms Reach.mono
#print axioms Reach.trans
#print axioms total
#print axioms finite
#print axioms purchase
#print axioms minimal
#print axioms bound
#print axioms cost_iff
#print axioms triangle
#print axioms without_extra
#print axioms positive
end CollatzConjecture.PowerDirectedPrice
