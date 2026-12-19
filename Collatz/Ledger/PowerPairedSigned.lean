import Collatz.Ledger.PowerPairedReverseSwap

/-!
# Dual strict joins at the original S46 caller

Take the actual positive proof predicate from PowerPairedLists.
When the crossing fails it is invariant, with first omission m.
Select the two opposite witnesses for this predicate itself. In
particular a negative walk runs backwards and a negative join is
strictly below the first opposite witness.
-/
namespace CollatzConjecture.PowerPairedSigned
open PowerPairTransfer (Inv)
open PowerAdjacentRules (Slot)
open PowerAdjacentRoom (Walk)
open PowerPairedLists (Cross Goal Prove Earlier)
open PowerPairedReverse (Gap Signs Prices Other select)
open PowerPairedThird (inv minfail)
set_option maxHeartbeats 6800000
set_option maxRecDepth 80000

structure Board where
  d : ℕ
  b : ℕ
  a : ℕ
  y : ℕ
  x : ℕ
  z : ℕ
  m : ℕ
  t : Slot → ℕ
  w : ℕ
  u : ℕ
  c : ℕ
  e : ℕ
  f : ℕ

namespace Board
variable {B : Board} {v q r n j : ℕ} {s : Bool}

abbrev Label (B : Board) := Prove B.d B.b B.a B.x B.z B.m B.t B.w B.u B.c B.e B.f
abbrev End (B : Board) := Goal B.x B.z B.m B.y B.t B.w B.u B.c B.e B.f
abbrev Win (B : Board) := Cross B.d B.b B.a B.y B.x B.z B.m B.t B.w B.u B.c B.e B.f

def Allows (B : Board) (v : ℕ) (s : Bool) (r : ℕ) :=
  r%2=1 ∧ if s then Earlier B.m B.w B.u B.c r else r<v

def Is (B : Board) (s : Bool) (n : ℕ) := if s then B.Label n else ¬B.Label n

inductive Mark (B : Board) (v q : ℕ) : Bool → ℕ → Prop where
  | paid {n : ℕ} : B.Label n → Mark B v q true n
  | goal {n : ℕ} : B.End n → Mark B v q false n
  | lower {r : ℕ} : r=v ∨ r=q → Mark B v q false r
  | upper {r : ℕ} : r=v ∨ r=q → Mark B v q false (3*r)
  | middle {r : ℕ} : r=v ∨ r=q → Mark B v q true (6*r+1)
  | walk {n j : ℕ} : Mark B v q true n → Walk B.d B.b B.x B.z B.t n j → Mark B v q true j
  | back {n j : ℕ} : Mark B v q false j → Walk B.d B.b B.x B.z B.t n j → Mark B v q false n
  | fork {s : Bool} {n : ℕ} : n%2=1 → Mark B v q s (n/2) → Mark B v q s (2*n+1) → Mark B v q s n
  | join {s : Bool} {r : ℕ} : Allows B v s r → Mark B v q s r → Mark B v q s (3*r) →
      Mark B v q s (6*r+1)
  | left {s : Bool} {r : ℕ} : Allows B v s r → Mark B v q (!s) (6*r+1) → Mark B v q s (3*r) →
      Mark B v q (!s) r
  | right {s : Bool} {r : ℕ} : Allows B v s r → Mark B v q (!s) (6*r+1) → Mark B v q s r →
      Mark B v q (!s) (3*r)
  | swing {n : ℕ} : n%64=63 → 32*n+23<v → Mark B v q true (n/2) → Mark B v q true n

def Clash (B : Board) (v q : ℕ) := ∃ n, Mark B v q true n ∧ Mark B v q false n

theorem Is.neg : B.Is (!s) n ↔ ¬B.Is s n := by
  cases s <;> simp [Is]

theorem pair (g : Signs B.Label v q) (o : B.Allows v s r)
    (l : B.Is s r) (h : B.Is s (3*r)) : B.Is s (6*r+1) := by
  cases s
  · exact g.prior _ o.1 o.2 l h
  exact Prove.join o.1 o.2 l h

theorem forked (o : n%2=1) (l : B.Is s (n/2)) (h : B.Is s (2*n+1)) : B.Is s n := by
  have i : Inv B.Label:=inv
  rcases PowerSixTriple.triple i o with e|e
  · cases s
    · exact fun p => l (e.mp p)
    exact e.mpr l
  cases s
  · exact fun p => h (e.mp p)
  exact e.mpr h

theorem gap (g : Signs B.Label v q) (a : r=v ∨ r=q) : Gap B.Label r := by
  rcases a with rfl|rfl
  · exact g.first
  exact g.listed

theorem sound (h : Mark B v q s n) (no : ¬B.Win) (g : Signs B.Label v q) : B.Is s n := by
  induction h with
  | paid p => exact p
  | goal p => exact fun k => no ⟨_,p,k⟩
  | lower a => exact (gap g a).start
  | upper a => exact (gap g a).last
  | middle a => exact (gap g a).middle
  | walk _ w p => exact Prove.walk p w
  | back _ w p => exact fun k => p (Prove.walk k w)
  | fork o _ _ l r => exact forked o l r
  | join z _ _ l r => exact pair g z l r
  | left z _ _ a b => exact Is.neg.mpr (fun p => Is.neg.mp a (pair g z p b))
  | right z _ _ a b => exact Is.neg.mpr (fun p => Is.neg.mp a (pair g z b p))
  | swing o p _ k => exact PowerPairedReverse.pay inv o k g.prior p

theorem reach (high : 1<B.m)
    (buy : ∀ v q, Prices B.m v q → v%2=1 → q%2=1 → Clash B v q) : B.Win := by
  by_contra no
  have f:=minfail high no
  obtain ⟨v,q,p,g⟩:=select inv f
  obtain ⟨n,a,b⟩:=buy v q p g.first.odd g.listed.odd
  exact sound b no g (sound a no g)

theorem choose (high : 1<B.m)
    (buy : ∀ v q, Prices B.m v q → v%2=1 → q%2=1 →
      Mark B v q true v ∨ Mark B v q true (3*v) ∨ Mark B v q true q ∨
      Mark B v q true (3*q) ∨ Mark B v q false (6*v+1) ∨ Mark B v q false (6*q+1)) : B.Win := by
  apply reach high
  intro v q p o h
  rcases buy v q p o h with a|a|a|a|a|a
  · exact ⟨_,a,.lower (.inl rfl)⟩
  · exact ⟨_,a,.upper (.inl rfl)⟩
  · exact ⟨_,a,.lower (.inr rfl)⟩
  · exact ⟨_,a,.upper (.inr rfl)⟩
  · exact ⟨_,.middle (.inl rfl),a⟩
  exact ⟨_,.middle (.inr rfl),a⟩

/-- A nonconstant negative pair at any n in this class forces one of
two new prices, even when n is larger than m. Use either failed input or an existing goal at the paid middle. -/
theorem fixed (o : n%64=63) (l : B.Label (n/2)) (f : B.End n)
    (kick : ∀ r, r=3*n+2 ∨ r=32*n+23 → B.Label r ∨ B.Label (3*r) ∨ B.End (6*r+1)) :
    B.Win := by
  by_contra no
  have hit (r) (p : r=3*n+2 ∨ r=32*n+23) (a : Gap B.Label r) : False := by
    rcases kick r p with k|k|k
    · exact a.start k
    · exact a.last k
    exact no ⟨_,k,a.middle⟩
  have z : ¬B.Label n := fun a => no ⟨_,f,a⟩
  rcases PowerPairedReverse.either_gap inv o l z with a|a
  · exact hit _ (.inl rfl) a
  exact hit _ (.inr rfl) a

#print axioms pair
#print axioms sound
#print axioms reach
#print axioms choose
#print axioms fixed
end Board
end CollatzConjecture.PowerPairedSigned
