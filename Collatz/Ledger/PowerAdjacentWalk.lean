import Collatz.Ledger.PowerSquareBoundary

/-!
# Adjacent comparisons in three disjoint progression sets

The lower ends partition the numbers 7 mod 9. Price is measured
by 4v-1 at the lower end v. A single direction can be enabled.
The decoder checks all slopes, translations, and guard residues.
-/
namespace CollatzConjecture.PowerAdjacentWalk
open PowerPairTransfer (Inv)
open PowerSixBand (First)
open PowerShortTree (val odd same)
open PowerBoundaryQuartet (halves)
open PowerSixShort (turn)
set_option maxHeartbeats 4500000
set_option maxRecDepth 65000

inductive Zone where
  | low | middle | top
  deriving DecidableEq

def modulus : Zone → ℕ
  | .low => 27
  | _ => 81

def ok : Zone → ℕ → Prop
  | .low,r => r=16 ∨ r=25
  | .middle,r => r=7 ∨ r=34
  | .top,r => r=61

instance (z : Zone) (r : ℕ) : Decidable (ok z r) := by
  cases z <;> unfold ok <;> infer_instance

def In (z : Zone) (v : ℕ) := ok z (v % modulus z)
instance (z : Zone) (v : ℕ) : Decidable (In z v) := by unfold In;infer_instance

structure Scheme where
  zone : Zone
  cap : ℕ
  up : Bool
  down : Bool

def Law (s : Scheme) (P : ℕ → Prop) (v : ℕ) : Prop :=
  (s.up=true → P (v+1) → P v) ∧ (s.down=true → P v → P (v+1))

def License (s : Scheme) (P : ℕ → Prop) (m : ℕ) :=
  ∀ v, In s.zone v → 4*v ≤ s.cap*m+1 → Law s P v

inductive Op where
  | H | O | I | E | U | A | Z

def seen (s : Scheme) (A B a b : ℕ) : Prop :=
  a%modulus s.zone=0 ∧ In s.zone b ∧ 4*a ≤ s.cap*A ∧ 4*b ≤ s.cap*B+1

instance (s : Scheme) (A B a b : ℕ) : Decidable (seen s A B a b) := by
  unfold seen
  infer_instance

def check (s : Scheme) (A B : ℕ) : List Op → ℕ → ℕ → Bool
  | [],a,b => decide (a ≤ A ∧ 0 < b ∧ b < B)
  | .E::p,a,b => check s A B p (2*a) (2*b)
  | .H::p,a,b => decide (a%2=0 ∧ b%2=0) && check s A B p (a/2) (b/2)
  | .O::p,a,b => decide (a%2=0 ∧ b%2=1) && check s A B p (3*a/2) ((3*b+1)/2)
  | .I::p,a,b => decide (a%3=0 ∧ b%3=2) && check s A B p (2*a/3) ((2*b-1)/3)
  | .A::p,a,b => decide (s.up=true ∧ seen s A B a b) && check s A B p a (b+1)
  | .Z::p,a,b => decide (s.down=true ∧ 0<b ∧ seen s A B a (b-1)) && check s A B p a (b-1)
  | .U::p,a,b =>
    decide (a%2=0 ∧ b%2=1 ∧ 3 ≤ b ∧ a ≤ 2*A ∧ b < 2*B) &&
      check s A B p (2*a) (2*b+1)

variable {s : Scheme} {z : Zone} {A B a b j v : ℕ} {P : ℕ → Prop}

theorem modulo (h : a%modulus z=0) (e : In z b) (j : ℕ) : In z (val a b j) := by
  unfold In at *
  unfold val
  rw [Nat.add_mod,Nat.mul_mod,h,zero_mul,Nat.zero_mod,zero_add,Nat.mod_mod]
  exact e

theorem use_at (l : License s P (val A B j)) (g : seen s A B a b) :
    Law s P (val a b j) := by
  obtain ⟨m,n,x,y⟩:=g
  apply l _ (modulo m n j)
  have e:=Nat.mul_le_mul_right j x
  unfold val
  rw [Nat.mul_add 4,Nat.mul_add s.cap,←Nat.mul_assoc,←Nat.mul_assoc s.cap]
  omega

theorem sound (p : List Op) (i : Inv P) (f : First P (val A B j))
    (l : License s P (val A B j)) (h : check s A B p a b=true) : P (val a b j) := by
  induction p generalizing a b with
  | nil =>
    simp only [check,decide_eq_true_eq] at h
    exact f.earlier _ (by unfold val;omega)
      (Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right j h.1) h.2.2)
  | cons t p ih =>
    cases t with
    | E =>
      rw [check] at h
      have r:=ih h
      rw [PowerTritWalk.mul] at r
      exact (halves i _).mp r
    | H =>
      simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
      have e:=same a b (a/2) (b/2) 1 2 0 j (by omega) (by omega)
      simp only [one_mul,add_zero] at e
      rw [e]
      exact (halves i _).mpr (ih h.2)
    | O =>
      simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
      have e:=same a b (3*a/2) ((3*b+1)/2) 3 2 1 j (by omega) (by omega)
      exact (turn i (odd h.1.1 h.1.2 j) e).mpr (ih h.2)
    | I =>
      simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
      have e:=same (2*a/3) ((2*b-1)/3) a b 3 2 1 j (by omega) (by omega)
      exact (turn i (odd (by omega) (by omega) j) e).mp (ih h.2)
    | A =>
      simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
      have w:=ih h.2
      rw [show val a (b+1) j=val a b j+1 by unfold val;omega] at w
      exact (use_at l h.1.2).1 h.1.1 w
    | Z =>
      simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
      have w:=(use_at l h.1.2.2).2 h.1.1 (ih h.2)
      rwa [show val a (b-1) j+1=val a b j by have := h.1.2.1;unfold val;omega] at w
    | U =>
      simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
      obtain ⟨⟨e,o,r,c,d⟩,ok⟩:=h
      exact PowerSquareWalk.upper i f e o r c d (ih ok)

def Solves (s : Scheme) (A B : ℕ) :=
  ∀ P : ℕ → Prop, Inv P → ∀ j, First P (val A B j) → License s P (val A B j) → False

theorem leaf (p : List Op) (h : check s A B p A B=true) : Solves s A B :=
  fun _ i _ f l => f.missing (sound p i f l h)

theorem split (x : Solves s (3*A) B) (y : Solves s (3*A) (A+B))
    (z : Solves s (3*A) (2*A+B)) : Solves s A B := by
  intro P i j
  obtain ⟨t,h⟩:∃ t, j=3*t ∨ j=3*t+1 ∨ j=3*t+2 := ⟨j/3,by omega⟩
  rcases h with rfl|rfl|rfl
  · rw [show val A B (3*t)=val (3*A) B t by unfold val;ring]
    exact x P i t
  · rw [show val A B (3*t+1)=val (3*A) (A+B) t by unfold val;ring]
    exact y P i t
  rw [show val A B (3*t+2)=val (3*A) (2*A+B) t by unfold val;ring]
  exact z P i t

theorem binary (x : Solves s (2*A) B) (y : Solves s (2*A) (A+B)) : Solves s A B := by
  intro P i j
  obtain ⟨t,h⟩:∃ t, j=2*t ∨ j=2*t+1 := ⟨j/2,by omega⟩
  rcases h with rfl|rfl
  · rw [show val A B (2*t)=val (2*A) B t by unfold val;ring]
    exact x P i t
  rw [show val A B (2*t+1)=val (2*A) (A+B) t by unfold val;ring]
  exact y P i t

#print axioms modulo
#print axioms use_at
#print axioms sound
#print axioms leaf
#print axioms split
#print axioms binary
end CollatzConjecture.PowerAdjacentWalk
