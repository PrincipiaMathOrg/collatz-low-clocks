import Collatz.Ledger.PowerTwinBoundary

/-!
# Paying a single interval with both directions

Each extra call uses the odd part of the indicated trit index.
Unlike the separate axis proofs, calls in either direction share
the strict price interval. An odd fork may use an already paid
lower neighbor.
-/
namespace CollatzConjecture.PowerSquareWalk
open PowerPairTransfer (Inv)
open PowerSixBand (First)
open PowerTritWalk (mul)
open Row314TowerZero (zero_line)
open PowerShortTree (val same odd)
open PowerSixShort (turn)
open PowerBoundaryQuartet (halves)
set_option maxHeartbeats 3800000
set_option maxRecDepth 65000

inductive Op where
  | H | O | I | E | D | T | U

def License (k : ℕ) (P : ℕ → Prop) (m : ℕ) :=
  ∀ x, 27*x ≤ k*m → (P (9*x) ↔ P (27*x))

def check (k A B : ℕ) : List Op → ℕ → ℕ → Bool
  | [],a,b => decide (a ≤ A ∧ 0 < b ∧ b < B)
  | .E::p,a,b => check k A B p (2*a) (2*b)
  | .H::p,a,b => decide (a%2=0 ∧ b%2=0) && check k A B p (a/2) (b/2)
  | .O::p,a,b => decide (a%2=0 ∧ b%2=1) && check k A B p (3*a/2) ((3*b+1)/2)
  | .I::p,a,b => decide (a%3=0 ∧ b%3=2) && check k A B p (2*a/3) ((2*b-1)/3)
  | .D::p,a,b =>
    let u:=a/27
    let v:=b/27
    decide (a=27*u ∧ b=27*v ∧ 27*u ≤ k*A ∧ 27*v ≤ k*B) &&
      check k A B p (9*u) (9*v)
  | .T::p,a,b =>
    let u:=a/9
    let v:=b/9
    decide (a=9*u ∧ b=9*v ∧ 27*u ≤ k*A ∧ 27*v ≤ k*B) &&
      check k A B p (27*u) (27*v)
  | .U::p,a,b =>
    decide (a%2=0 ∧ b%2=1 ∧ 3 ≤ b ∧ a ≤ 2*A ∧ b < 2*B) &&
      check k A B p (2*a) (2*b+1)

variable {k A B a b u v j m : ℕ} {P : ℕ → Prop}

theorem license (i : Inv P)
    (l : ∀ x, x%2=1 → 27*x ≤ k*m → (P (9*x) ↔ P (27*x))) : License k P m := by
  intro t p
  by_cases z : t=0
  · subst t
    exact Iff.rfl
  obtain ⟨h,x,o,rfl⟩:=Nat.exists_eq_two_pow_mul_odd z
  rw [mul_left_comm 9,mul_left_comm 27,zero_line i,zero_line i]
  have e:=Nat.mul_le_mul_right x (show 1 ≤ 2^h by exact Nat.succ_le_of_lt (by positivity))
  exact l x (Nat.odd_iff.mp o) (by omega)

theorem credit (l : License k P (val A B j)) (e : 27*u ≤ k*A) (f : 27*v ≤ k*B) :
    P (val (9*u) (9*v) j) ↔ P (val (27*u) (27*v) j) := by
  rw [mul,mul]
  apply l
  rw [←mul 27,←mul k]
  exact Nat.add_le_add (Nat.mul_le_mul_right j e) f

theorem upper (i : Inv P) (f : First P (val A B j))
    (e : a%2=0) (o : b%2=1) (p : 3 ≤ b) (x : a ≤ 2*A) (y : b < 2*B)
    (g : P (val (2*a) (2*b+1) j)) : P (val a b j) := by
  rcases PowerSixTriple.triple i (odd e o j) with h|h
  · have w:=Nat.mul_le_mul_right j x
    rw [mul_assoc] at w
    exact h.mpr (f.earlier _ (by unfold val;omega) (by unfold val;omega))
  exact h.mpr (by rwa [show 2*val a b j+1=val (2*a) (2*b+1) j by unfold val;ring])

theorem sound (p : List Op) (i : Inv P) (f : First P (val A B j))
    (l : License k P (val A B j)) (h : check k A B p a b=true) : P (val a b j) := by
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
    | D =>
      simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
      obtain ⟨⟨ea,eb,s,t⟩,ok⟩:=h
      have a':=(credit l s t).mp (ih ok)
      rwa [←ea,←eb] at a'
    | T =>
      simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
      obtain ⟨⟨ea,eb,s,t⟩,ok⟩:=h
      have a':=(credit l s t).mpr (ih ok)
      rwa [←ea,←eb] at a'
    | U =>
      simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
      obtain ⟨⟨e,o,r,s,t⟩,ok⟩:=h
      exact upper i f e o r s t (ih ok)

def Solves (k A B : ℕ) :=
  ∀ P : ℕ → Prop, Inv P → ∀ j, First P (val A B j) → License k P (val A B j) → False

theorem leaf (p : List Op) (h : check k A B p A B=true) : Solves k A B :=
  fun _ i _ f l => f.missing (sound p i f l h)

theorem split (x : Solves k (3*A) B) (y : Solves k (3*A) (A+B))
    (z : Solves k (3*A) (2*A+B)) : Solves k A B := by
  intro P i j
  obtain ⟨t,h⟩:∃ t, j=3*t ∨ j=3*t+1 ∨ j=3*t+2 := ⟨j/3,by omega⟩
  rcases h with rfl|rfl|rfl
  · rw [show val A B (3*t)=val (3*A) B t by unfold val;ring]
    exact x P i t
  · rw [show val A B (3*t+1)=val (3*A) (A+B) t by unfold val;ring]
    exact y P i t
  rw [show val A B (3*t+2)=val (3*A) (2*A+B) t by unfold val;ring]
  exact z P i t

theorem binary (x : Solves k (2*A) B) (y : Solves k (2*A) (A+B)) : Solves k A B := by
  intro P i j
  obtain ⟨t,h⟩:∃ t, j=2*t ∨ j=2*t+1 := ⟨j/2,by omega⟩
  rcases h with rfl|rfl
  · rw [show val A B (2*t)=val (2*A) B t by unfold val;ring]
    exact x P i t
  rw [show val A B (2*t+1)=val (2*A) (A+B) t by unfold val;ring]
  exact y P i t

#print axioms license
#print axioms upper
#print axioms binary
#print axioms credit
#print axioms sound
#print axioms leaf
#print axioms split
end CollatzConjecture.PowerSquareWalk
