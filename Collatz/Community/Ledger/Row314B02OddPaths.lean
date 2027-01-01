import Collatz.Community.Ledger.Row314CriticalOriginal
import Collatz.Community.Ledger.Row314BatchMixedPrice
import Collatz.Community.Ledger.Row314AffineWordReplay

namespace CollatzConjecture.Row314B02OddPaths
open Row314CriticalOriginal (old)
open Row314CommonRank (Below)
open Row314CriticalTransfer (Inv)
open Row314CostedPointed (K)
open Row314AffineWordReplay (run sound)
open private Extra stock from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion

set_option autoImplicit false
abbrev Line := ℕ × ℕ
def value (x : Line) (u : ℕ) := x.1+x.2*u
def comp (x i : Line) : Line := (x.1+x.2*i.1,x.2*i.2)
def upper (x : Line) : Line := (9*x.1-1,9*x.2)
theorem comp_value (x i : Line) (u : ℕ) : value (comp x i) u = value x (value i u) := by
  simp only [value,comp]
  ring
theorem upper_value (x : Line) (pos : 0<x.1) (u : ℕ) :
    value (upper x) u=9*value x u-1 := by
  simp only [upper,value,Nat.mul_add,←Nat.mul_assoc]
  omega

def Room (P : ℕ → Prop) (b : Line) (u : ℕ) : Prop :=
  old (value b u) = K*(2^30*value b u) ∧ Below old P (value b u)
def Rel (P : ℕ → Prop) (b x y : Line) : Prop :=
  ∀ u, Room P b u → (P (value x u) ↔ P (value y u))

theorem chain {P : ℕ → Prop} {b x y z : Line} (a : Rel P b x y) (c : Rel P b y z) :
    Rel P b x z := fun u h => (a u h).trans (c u h)
theorem flip {P : ℕ → Prop} {b x y : Line} (a : Rel P b x y) :
    Rel P b y x := fun u h => (a u h).symm

private theorem invariant_iter {P : ℕ → Prop} (inv : Inv P) (h n : ℕ) :
    P n ↔ P (shortcutStep^[h] n) := by
  induction h generalizing n with
  | zero => rfl
  | succ h ih =>
    rw [Function.iterate_succ_apply]
    exact (inv n).trans (ih (shortcutStep n))

def Trace (h : ℕ) (x y : Line) : Prop := run h x.1 x.2 = some y
instance (h : ℕ) (x y : Line) : Decidable (Trace h x y) :=
  inferInstanceAs (Decidable (run h x.1 x.2 = some y))
theorem trajectory {P : ℕ → Prop} (inv : Inv P) {x y : Line} (h : ℕ)
    (ok : Trace h x y) (u : ℕ) : P (value x u) ↔ P (value y u) := by
  have a := invariant_iter inv h (value x u)
  rw [show shortcutStep^[h] (value x u)=value y u from sound h x.1 x.2 y.1 y.2 ok u] at a
  exact a
theorem ordinary {P : ℕ → Prop} (inv : Inv P) (b x y : Line) (h : ℕ)
    (ok : Trace h x y) : Rel P b x y := fun u _ => trajectory inv h ok u

def ValidPrice (c b : Line) : Prop := 0<c.1 ∧ c.1%9=1 ∧ c.2%9=0 ∧
    c.1<2^30*b.1 ∧ c.2≤2^30*b.2
instance (c b : Line) : Decidable (ValidPrice c b) := by unfold ValidPrice; infer_instance

def Stock (w : Line) : Prop := ∀ k, stock (value w k) = value w k

theorem purchased {P : ℕ → Prop} (inv : Inv P) (b w i x z : Line) (h : ℕ)
    (stockw : Stock w) (good : ValidPrice (comp w i) b)
    (lo : Trace h (comp w i) x) (hi : Trace h (upper (comp w i)) z) : Rel P b x z := by
  intro u room
  let c := comp w i
  change ValidPrice c b at good
  obtain ⟨pos,unit,step,first,rate⟩ := good
  have sp : stock (value c u)=value c u := by
    dsimp only [c]
    rw [comp_value]
    exact stockw (value i u)
  have valid : value c u%9=1 := by
    unfold value
    rw [Nat.add_mod, Nat.mul_mod, unit, step]
    simp
  have fit : value c u < 2^30*value b u := by
    unfold value
    rw [Nat.mul_add,←Nat.mul_assoc]
    exact Nat.add_lt_add_of_lt_of_le first (Nat.mul_le_mul_right u rate)
  have cheap : old (value c u)<old (value b u) := calc
    old (value c u) ≤ K*stock (value c u) := Row314BatchMixedPrice.ceiling Extra _
    _ = K*value c u := by rw [sp]
    _ < K*(2^30*value b u) := Nat.mul_lt_mul_of_pos_left fit (Nat.succ_pos _)
    _ = old (value b u) := room.1.symm
  have paid := room.2 (value c u) (by unfold value; omega) valid cheap
  have l := trajectory inv h lo u
  have r := trajectory inv h hi u
  rw [upper_value c pos] at r
  exact l.symm.trans (paid.trans r)

def Covers (F : ℕ → Prop) (r d : ℕ) := ∀ n, F (r+d*n)
theorem halves {F : ℕ → Prop} (r d : ℕ) (even : Covers F r (2*d))
    (odd : Covers F (r+d) (2*d)) : Covers F r d := by
  intro n
  by_cases p : n%2=0
  · let q := n/2
    have h : n=2*q := by dsimp [q]; omega
    have eq : r+d*n=r+(2*d)*q := by rw [h]; ring
    exact eq.symm ▸ even q
  · let q := n/2
    have h : n=1+2*q := by dsimp [q]; omega
    have eq : r+d*n=(r+d)+(2*d)*q := by rw [h]; ring
    exact eq.symm ▸ odd q

def GoodAt (P : ℕ → Prop) (b x z : Line) (u : ℕ) : Prop :=
  Room P b u → (P (value x u) ↔ P (value z u))
theorem closeLeaf {P : ℕ → Prop} (inv : Inv P) {b x z a c : Line}
    (p : Rel P b x a) (q : Rel P b z c) (r d h : ℕ) (y : Line)
    (l : Trace h (comp a (r,d)) y) (k : Trace h (comp c (r,d)) y) :
    Covers (GoodAt P b x z) r d := by
  intro n fund
  have left := trajectory inv h l n
  have right := trajectory inv h k n
  rw [comp_value] at left right
  exact (p (r+d*n) fund).trans (left.trans (right.symm.trans (q (r+d*n) fund).symm))
#print axioms purchased
#print axioms closeLeaf
#print axioms halves
end CollatzConjecture.Row314B02OddPaths
