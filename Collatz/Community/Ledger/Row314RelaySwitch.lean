import Collatz.Community.Ledger.Row314RelayOdd

/-!
A binary decision on the unit base, before any powers of nine.
The path verifier checks that every direct address avoids the rotated
class and that all values in the entire progression have the same sign.
-/
namespace CollatzConjecture.Row314RelaySwitch
open Row314CriticalTransfer (Inv)
open Row314RelayLattice (E F)
open Row314RelayTwin (ext)
open Row314RelayInterval (Contact contact)
open ThreeHeightSixGateCertificates (Form value)

set_option maxRecDepth 48000
set_option maxHeartbeats 16000000

inductive Test where
  | out (b : Bool)
  | fork (k : ℕ) (a b : Test)

def run : Test → ℕ → Bool
  | .out b, _ => b
  | .fork k l r, x => if x%(2*k)< k then run l x else run r x

def safe : Test → ℕ → ℕ → Bool
  | .out _, _, _ => true
  | .fork k l r, x, m => decide (m%(2*k)=0) &&
      (if x%(2*k)< k then safe l x m else safe r x m)

theorem stable (c : Test) (a m : ℕ) (s : safe c a m=true) (t : ℕ) :
    run c (a+m*t)=run c a := by
  induction c with
  | out b => rfl
  | fork k l r ih jh =>
    simp only [safe,Bool.and_eq_true,decide_eq_true_eq] at s
    have z : (a+m*t)%(2*k)=a%(2*k) := by
      rw [Nat.add_mod,Nat.mul_mod,s.1,zero_mul,Nat.zero_mod,add_zero,Nat.mod_mod]
    rw [run,run,z]
    by_cases e : a%(2*k)< k
    · rw [if_pos e,if_pos e]
      exact ih (by simpa only [if_pos e] using s.2)
    rw [if_neg e,if_neg e]
    exact jh (by simpa only [if_neg e] using s.2)

def decideBase : Test :=
  (.fork 2097152 (.fork 8388608 (.fork 262144 (.out false)
    (.fork 1048576 (.fork 536870912 (.fork 8589934592 (.fork 1099511627776 (.out false)
    (.fork 134217728 (.out true)
    (.out false)))
    (.out false))
    (.fork 128 (.out true)
    (.fork 8589934592 (.fork 4294967296 (.out false)
    (.fork 16777216 (.out true)
    (.out false)))
    (.fork 34359738368 (.out true)
    (.fork 4294967296 (.fork 2 (.out false)
    (.out true))
    (.out false))))))
    (.fork 524288 (.fork 8192 (.out false)
    (.out true))
    (.out false))))
    (.fork 4294967296 (.fork 33554432 (.fork 2048 (.fork 256 (.out false)
    (.out true))
    (.out false))
    (.fork 34359738368 (.fork 32768 (.fork 65536 (.out false)
    (.out true))
    (.fork 128 (.fork 2147483648 (.out true)
    (.out false))
    (.out false)))
    (.fork 134217728 (.out true)
    (.fork 256 (.fork 17179869184 (.out false)
    (.fork 1048576 (.out true)
    (.out false)))
    (.out true)))))
    (.fork 1073741824 (.fork 4096 (.fork 536870912 (.fork 18014398509481984 (.out true)
    (.out false))
    (.out false))
    (.fork 268435456 (.out false)
    (.fork 8 (.out true)
    (.out false))))
    (.out false))))
    (.fork 16 (.fork 1073741824 (.fork 134217728 (.fork 131072 (.fork 64 (.out false)
    (.out true))
    (.out false))
    (.fork 1048576 (.out false)
    (.fork 4398046511104 (.fork 131072 (.fork 4294967296 (.out false)
    (.out true))
    (.out true))
    (.out false))))
    (.fork 1099511627776 (.fork 268435456 (.fork 128 (.out false)
    (.fork 134217728 (.out true)
    (.fork 2 (.fork 536870912 (.out false)
    (.out true))
    (.out false))))
    (.out false))
    (.fork 17592186044416 (.fork 68719476736 (.fork 549755813888 (.out false)
    (.out true))
    (.fork 18014398509481984 (.fork 4294967296 (.fork 2 (.out true)
    (.out false))
    (.out true))
    (.out false)))
    (.fork 274877906944 (.fork 35184372088832 (.out false)
    (.fork 33554432 (.fork 2 (.out false)
    (.out true))
    (.out true)))
    (.out false)))))
    (.fork 4294967296 (.fork 256 (.fork 16384 (.fork 4096 (.out false)
    (.fork 262144 (.out false)
    (.out true)))
    (.out false))
    (.fork 262144 (.fork 8 (.out true)
    (.out false))
    (.fork 4096 (.fork 1024 (.out false)
    (.out true))
    (.out false))))
    (.fork 8192 (.out false)
    (.fork 524288 (.out false)
    (.fork 64 (.out true)
    (.fork 16384 (.fork 1024 (.out false)
    (.out true))
    (.out false))))))))

def down (x : ℕ) : Bool :=
  if x%8192=3349 then decide (x%3=2) else run decideBase x

def a (f : Form) := f.constant+20*f.slope
def m (f : Form) := 16777216*f.slope

def Shape (f : Form) (d : Bool) : Prop :=
  (a f)%2=1 ∧ (a f)%3≠0 ∧ (m f)%6=0 ∧
  (a f)%8192≠3349 ∧ (m f)%8192=0 ∧
  safe decideBase (a f) (m f)=true ∧ run decideBase (a f)=d

instance (f : Form) (d : Bool) : Decidable (Shape f d) := by
  unfold Shape
  infer_instance

theorem mark {f : Form} {d : Bool} (g : Shape f d) (t : ℕ) :
    let x:=value f (E t)
    x%2=1 ∧ x%3≠0 ∧ down x=d := by
  intro x
  have eq : x=a f+m f*t := by dsimp [x,a,m,E,value];ring
  obtain ⟨p,z,q,l,w,s,h⟩:=g
  rw [eq]
  have v : ∀ k, m f%k=0 → (a f+m f*t)%k=a f%k := by
    intro k j
    rw [Nat.add_mod,Nat.mul_mod,j,zero_mul,Nat.zero_mod,add_zero,Nat.mod_mod]
  rw [v 2 (by omega),v 3 (by omega),down,v _ w,if_neg l,stable _ _ _ s,h]
  exact ⟨p,z,rfl⟩

structure Edge where
  root : Form
  dest : Form
  h : ℕ
  flip : Bool

def Fit (back : Bool) (x : Form) (e : Edge) :=
  Shape e.root (back && e.flip) ∧
  Contact e.root (if e.flip then e.dest else x) e.h 0 ∧
  Contact (ext e.root) (if e.flip then x else e.dest) e.h 0

instance (b : Bool) (x : Form) (e : Edge) : Decidable (Fit b x e) := by
  unfold Fit
  infer_instance

def check (b : Bool) (y : Form) : List Edge → Form → Bool
  | [], x => decide (x.constant=y.constant ∧ x.slope=y.slope)
  | e::es, x => decide (Fit b x e) && check b y es e.dest

def Move (back : Bool) (U V : Prop) := if back then V → U else U → V
def Jump (P : ℕ → Prop) (x : ℕ) :=
  if down x then P x → F P x else F P x → P x

def Given (b : Bool) (P : ℕ → Prop) (x : ℕ) :=
  x%2=1 → x%3≠0 →
    if b then Jump P x else down x=false → (P x ↔ F P x)

def Seen (es : List Edge) (x : ℕ) := ∃ e∈es, ∃ t, x=value e.root (E t)
def Pay (b : Bool) (P : ℕ → Prop) (es : List Edge) :=
  ∀ x, Seen es x → Given b P x

variable {P : ℕ → Prop} {b : Bool} {x y : Form} {e : Edge} {es : List Edge}

theorem arm (i : Inv P) (h : Fit b x e) (t : ℕ)
    (g : Given b P (value e.root (E t))) :
    Move b (P (value x (E t))) (P (value e.dest (E t))) := by
  obtain ⟨q,l,r⟩:=h
  obtain ⟨p,u,d⟩:=mark q t
  have j:=g p u
  have w:=contact i l (E t)
  have z:=contact i r (E t)
  have k : value (ext e.root) (E t)=1+177147*value e.root (E t) := by
    simp only [value,ext,Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]
  rw [k] at z
  cases b with
  | false =>
    change down (value e.root (E t))=false →
      (P (value e.root (E t)) ↔ F P (value e.root (E t))) at j
    have v:=j (d.trans (by simp))
    cases f : e.flip <;> simp only [f,Bool.false_eq_true, if_false, if_true] at w z
    · exact fun a => z.mp (v.mp (w.mpr a))
    exact fun a => w.mp (v.mpr (z.mpr a))
  | true =>
    change Jump P (value e.root (E t)) at j
    unfold Jump at j
    rw [d] at j
    cases f : e.flip <;>
      simp only [f,Bool.true_and,Bool.false_eq_true,if_false,if_true] at j w z
    · exact fun a => w.mp (j (z.mpr a))
    exact fun a => z.mp (j (w.mpr a))

theorem compose {A B C : Prop} (a : Move b A B) (v : Move b B C) : Move b A C := by
  cases b
  · exact fun t => v (a t)
  exact fun t => a (v t)

theorem path (i : Inv P) (t : ℕ) (v : check b y es x=true) (h : Pay b P es) :
    Move b (P (value x (E t))) (P (value y (E t))) := by
  induction es generalizing x with
  | nil =>
    simp only [check,decide_eq_true_eq] at v
    have eq : value x (E t)=value y (E t) := by unfold value;rw [v.1,v.2]
    rw [eq]
    cases b <;> exact fun a => a
  | cons e es ih =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at v
    apply compose (arm i v.1 t (h _ ⟨e,by simp,t,rfl⟩))
    apply ih v.2
    rintro z ⟨q,a,u,rfl⟩
    exact h _ ⟨q,List.mem_cons_of_mem _ a,u,rfl⟩

#print axioms stable
#print axioms mark
#print axioms arm
#print axioms compose
#print axioms path
end CollatzConjecture.Row314RelaySwitch
