import Collatz.Ledger.PowerTritFirst

/-!
# The reverse directed rule on odd trit indices

Only P(27x) to P(9x) is used here. In the lookup proof we
work backwards, so a T instruction replaces 9x with 27x.
-/
namespace CollatzConjecture.PowerReverseWalk
open PowerPairTransfer (Inv)
open PowerSixBand (First)
open PowerTritWalk (mul)
open PowerShortTree (val same odd)
open PowerSixShort (turn)
open PowerBoundaryQuartet (halves)
set_option maxHeartbeats 3800000
set_option maxRecDepth 65000

inductive Op where
  | H | O | I | E | T

def License (q k : ℕ) (P : ℕ → Prop) (m : ℕ) :=
  ∀ x, x%2=1 → x ≤ k*m → P (3*q*x) → P (q*x)

def check (q k A B : ℕ) : List Op → ℕ → ℕ → Bool
  | [],a,b => decide (a ≤ A ∧ 0 < b ∧ b < B)
  | .E::p,a,b => check q k A B p (2*a) (2*b)
  | .H::p,a,b => decide (a%2=0 ∧ b%2=0) && check q k A B p (a/2) (b/2)
  | .O::p,a,b => decide (a%2=0 ∧ b%2=1) && check q k A B p (3*a/2) ((3*b+1)/2)
  | .I::p,a,b => decide (a%3=0 ∧ b%3=2) && check q k A B p (2*a/3) ((2*b-1)/3)
  | .T::p,a,b =>
    let u:=a/q
    let v:=b/q
    decide (a=q*u ∧ b=q*v ∧ u%2=0 ∧ v%2=1 ∧ u ≤ k*A ∧ v ≤ k*B) &&
      check q k A B p (3*q*u) (3*q*v)

variable {q k A B a b u v j : ℕ} {P : ℕ → Prop}

theorem credit (l : License q k P (val A B j)) (g : u%2=0) (h : v%2=1)
    (e : u ≤ k*A) (f : v ≤ k*B) (p : P (val (3*q*u) (3*q*v) j)) :
    P (val (q*u) (q*v) j) := by
  rw [mul] at p ⊢
  apply l _ (odd g h j) _ p
  rw [←mul k]
  exact Nat.add_le_add (Nat.mul_le_mul_right j e) f

theorem sound (p : List Op) (i : Inv P) (f : First P (val A B j))
    (l : License q k P (val A B j)) (h : check q k A B p a b=true) : P (val a b j) := by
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
      rw [mul] at r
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
    | T =>
      simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
      obtain ⟨⟨ea,eb,g,r,s,t⟩,ok⟩:=h
      have a':=credit l g r s t (ih ok)
      rwa [←ea,←eb] at a'

def Solves (q k A B : ℕ) :=
  ∀ P : ℕ → Prop, Inv P → ∀ j, First P (val A B j) → License q k P (val A B j) → False

theorem leaf (p : List Op) (h : check q k A B p A B=true) : Solves q k A B :=
  fun _ i _ f l => f.missing (sound p i f l h)

theorem split (x : Solves q k (3*A) B) (y : Solves q k (3*A) (A+B))
    (z : Solves q k (3*A) (2*A+B)) : Solves q k A B := by
  intro P i j
  obtain ⟨t,h⟩:∃ t, j=3*t ∨ j=3*t+1 ∨ j=3*t+2 := ⟨j/3,by omega⟩
  rcases h with rfl|rfl|rfl
  · rw [show val A B (3*t)=val (3*A) B t by unfold val;ring]
    exact x P i t
  · rw [show val A B (3*t+1)=val (3*A) (A+B) t by unfold val;ring]
    exact y P i t
  rw [show val A B (3*t+2)=val (3*A) (2*A+B) t by unfold val;ring]
  exact z P i t

#print axioms credit
#print axioms sound
#print axioms leaf
#print axioms split
end CollatzConjecture.PowerReverseWalk
