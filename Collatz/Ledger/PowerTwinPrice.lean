import Collatz.Ledger.PowerReverseFirst
import Collatz.Ledger.PowerDirectedBoundary

/-!
# Separate prices for the two trit implications

The same two initial points and both funded prefixes are available
at every price. Either axis on its own suffices at a finite price.
-/
namespace CollatzConjecture.PowerTwinPrice
open Row314CriticalTransfer (Inv Valid)
open Row314CommonRank (Below)
open ThreeLowPairRank (Q)
open PowerTradedRank (rank)
open PowerDirectedPrice (Funded)
set_option maxHeartbeats 4600000
set_option maxRecDepth 65000

inductive Reach (d b a k l : ℕ) : ℕ → Prop where
  | one : Reach d b a k l 1
  | seed : Reach d b a k l a
  | hop {y : ℕ} : Reach d b a k l y → Reach d b a k l (shortcutStep y)
  | back {y : ℕ} : Reach d b a k l (shortcutStep y) → Reach d b a k l y
  | left {c : ℕ} : Funded d b c → Reach d b a k l c → Reach d b a k l (9*c-1)
  | right {c : ℕ} : Funded d b c → Reach d b a k l (9*c-1) → Reach d b a k l c
  | up {x : ℕ} : x%2=1 → x ≤ k → Reach d b a k l (9*x) → Reach d b a k l (27*x)
  | down {z : ℕ} : z%2=1 → z ≤ l → Reach d b a k l (27*z) → Reach d b a k l (9*z)

structure Closed (d b k l : ℕ) (P : ℕ → Prop) : Prop where
  one : P 1
  inv : Inv P
  left : Below rank P d
  right : Below PowerDoorOrder.rank P b
  up : ∀ x, x%2=1 → x ≤ k → P (9*x) → P (27*x)
  down : ∀ z, z%2=1 → z ≤ l → P (27*z) → P (9*z)

variable {d b a c k l t x y z : ℕ} {P : ℕ → Prop}

theorem closed (d b a k l : ℕ) : Closed d b k l (Reach d b a k l) :=
  ⟨.one,fun _ => ⟨.hop,.back⟩,
    fun _ p r h => ⟨.left ⟨⟨p,r⟩,.inl h⟩,.right ⟨⟨p,r⟩,.inl h⟩⟩,
    fun _ p r h => ⟨.left ⟨⟨p,r⟩,.inr h⟩,.right ⟨⟨p,r⟩,.inr h⟩⟩,
    fun _ o h => .up o h,fun _ o h => .down o h⟩

theorem Closed.funded (g : Closed d b k l P) (h : Funded d b c) : Q P c :=
  h.2.elim (g.left _ h.1.1 h.1.2) (g.right _ h.1.1 h.1.2)

theorem Reach.sound (p : Reach d b a k l y) (g : Closed d b k l P) (s : P a) : P y := by
  induction p with
  | one => exact g.one
  | seed => exact s
  | hop _ ih => exact (g.inv _).mp ih
  | back _ ih => exact (g.inv _).mpr ih
  | left f _ ih => exact (g.funded f).mp ih
  | right f _ ih => exact (g.funded f).mpr ih
  | up o h _ ih => exact g.up _ o h ih
  | down o h _ ih => exact g.down _ o h ih

theorem Reach.mono {j : ℕ} (p : Reach d b a k l y) (e : k ≤ t) (f : l ≤ j) :
    Reach d b a t j y := by
  have g:=closed d b a t j
  exact p.sound ⟨g.one,g.inv,g.left,g.right,fun _ o h => g.up _ o (h.trans e),
    fun _ o h => g.down _ o (h.trans f)⟩ .seed

theorem Reach.trans (p : Reach d b a k l x) (q : Reach d b x k l y) :
    Reach d b a k l y := q.sound (closed _ _ _ _ _) p

theorem up_total (d b a l : ℕ) (p : 0<y) : Reach d b a (203*y) l y := by
  obtain ⟨_,_,w⟩:=PowerTritRecursion.total p
  have g:=closed d b a (203*y) l
  exact w.sound g.inv g.up g.one

theorem down_total (d b a k : ℕ) (p : 0<y) : Reach d b a k (769*y) y := by
  have g:=closed d b a k (769*y)
  exact PowerReverseFirst.interval (x:=769*y+1) g.inv g.one
    (fun _ h o => g.down _ o (by omega)) p (by omega)

theorem axis : Reach d b a k 0 y ↔ PowerDirectedPrice.Reach d b a k y := by
  have f:=PowerDirectedPrice.closed d b a k
  have g:=closed d b a k 0
  exact ⟨fun h => h.sound ⟨f.one,f.inv,f.left,f.right,f.trit,by intro t o b;omega⟩ .seed,
    fun h => h.sound ⟨g.one,g.inv,g.left,g.right,g.up⟩ .seed⟩

theorem start (p : 0 < PowerDirectedPrice.cost d b a y) : ¬Reach d b a 0 0 y :=
  fun h => (not_le_of_gt p) (PowerDirectedPrice.minimal (axis.mp h))

structure Corner (d b a y x z : ℕ) : Prop where
  xpos : 0<x
  zpos : 0<z
  out : ¬Reach d b a (x-1) (z-1) y
  add_up : Reach d b a x (z-1) y
  add_down : Reach d b a (x-1) z y
  diagonal : Reach d b a (min x z) (min x z) y
  earliest : ∀ i, Reach d b a i i y → min x z ≤ i

/-- Minimize on the diagonal, freeze the second coordinate one below it,
then minimize in each coordinate in turn. No compactness is needed. -/
theorem corner (p : 0<y) (h : ¬Reach d b a 0 0 y) : ∃ x z, Corner d b a y x z := by
  classical
  have di : ∃ k, Reach d b a k k y := ⟨_,up_total _ _ _ (203*y) p⟩
  let i:=Nat.find di
  have hit : Reach d b a i i y:=Nat.find_spec di
  have first : ∀ j, Reach d b a j j y → i ≤ j := fun _ t => Nat.find_min' di t
  have hi : 0 < i := by
    by_contra! f
    exact h (hit.mono f f)
  have ux : ∃ x, Reach d b a x (i-1) y := ⟨_,up_total _ _ _ _ p⟩
  let x:=Nat.find ux
  have xh : Reach d b a x (i-1) y:=Nat.find_spec ux
  have xi : i ≤ x := by
    by_contra! f
    have g:=first (i-1) (xh.mono (by omega) le_rfl)
    omega
  have dz : ∃ z, Reach d b a (x-1) z y := ⟨_,down_total _ _ _ _ p⟩
  let z:=Nat.find dz
  have zh : Reach d b a (x-1) z y:=Nat.find_spec dz
  have zi : i ≤ z := by
    by_contra! f
    have g : x ≤ x-1:=Nat.find_min' ux (zh.mono le_rfl (by omega))
    omega
  have out : ¬Reach d b a (x-1) (z-1) y := by
    intro w
    have g : z ≤ z-1:=Nat.find_min' dz w
    omega
  exact ⟨x,z,by omega,by omega,out,xh.mono le_rfl (by omega),zh,hit.mono (by omega) (by omega),fun j w => by
    have r:=first j w
    by_contra! f
    exact out (hit.mono (by omega) (by omega))⟩

#print axioms closed
#print axioms Closed.funded
#print axioms Reach.sound
#print axioms Reach.mono
#print axioms Reach.trans
#print axioms up_total
#print axioms down_total
#print axioms axis
#print axioms start
#print axioms corner
end CollatzConjecture.PowerTwinPrice
