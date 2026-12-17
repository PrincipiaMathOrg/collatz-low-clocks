import Collatz.Community.Ledger.Row314BinaryJoin

namespace CollatzConjecture.Row314BinaryHelper
open Original54HeightOneBook (pair)
open Row314BinaryJoin (Port Good matchLabels)
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

def B (k : ℕ) := 26418770874358066+36520347436056576*k
def arm (u : Bool) (a : ℕ) := if u then 9*a-1 else a
def mul (u : Bool) (s : ℕ) := if u then 9*s else s
def X (P : ℕ → Prop) (u : Bool) (k : ℕ) := P (arm u (B k))

def Budget (P H S : ℕ → Prop) :=
  ∀ k d, H k → S d → d%576=82 → d<34359738368*B k → (P d ↔ P (9*d-1))

structure Data where
  a : ℕ
  s : ℕ
  u : Bool
  i : ℕ
  j : ℕ
  n : ℕ

def valid (side : Bool) (e : Port) (d : Data) : Prop :=
  d.a%576=82 ∧ d.s%576=0 ∧
  d.a<34359738368*B e.r ∧ d.s≤34359738368*(36520347436056576*e.p) ∧
  pair d.i d.j (arm side (B e.r)) (arm d.u d.a)
    (mul side (36520347436056576*e.p)) (mul d.u d.s) ∧
  pair d.n 0 (arm (!d.u) d.a) e.a (mul (!d.u) d.s) e.s

instance (c : Bool) (e : Port) (d : Data) : Decidable (valid c e d) := by
  unfold valid;infer_instance

theorem arm_add (u : Bool) {a : ℕ} (pos : 0<a) (s m : ℕ) :
    arm u (a+s*m)=arm u a+mul u s*m := by
  cases u
  · rfl
  simp only [arm,mul,ite_true]
  rw [Nat.mul_add,←Nat.mul_assoc];omega

theorem paid {P H S : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (budget : Budget P H S) {side : Bool} {e : Port} (d : Data)
    (ok : valid side e d) (shield : ∀ m, S (d.a+d.s*m)) : Good P H (X P side) e := by
  obtain ⟨a,s,l,r,x,y⟩:=ok
  intro m h
  have pos : 0<d.a := by omega
  have bp : 0<B e.r := by unfold B;omega
  have split : B (e.r+e.p*m)=B e.r+(36520347436056576*e.p)*m := by unfold B;ring
  have res : (d.a+d.s*m)%576=82 := by rw [Nat.add_mod,Nat.mul_mod,s,a];simp
  have cost : d.a+d.s*m<34359738368*B (e.r+e.p*m) := by
    rw [split,Nat.mul_add,←Nat.mul_assoc]
    exact Nat.add_lt_add_of_lt_of_le l (Nat.mul_le_mul_right _ r)
  have q:=budget _ _ h (shield m) res cost
  have cross : P (arm d.u (d.a+d.s*m)) ↔ P (arm (!d.u) (d.a+d.s*m)) := by
    cases u : d.u
    · exact q
    · exact q.symm
  have left:=matchLabels inv x m
  have right:=matchLabels inv y m
  rw [←arm_add side bp,←arm_add d.u pos,←split] at left
  rw [←arm_add (!d.u) pos] at right
  exact left.trans (cross.trans right)

#print axioms arm_add
#print axioms paid
end CollatzConjecture.Row314BinaryHelper
