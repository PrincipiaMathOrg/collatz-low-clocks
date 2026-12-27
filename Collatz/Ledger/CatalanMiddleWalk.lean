import Collatz.Ledger.PowerShortTree

/-!
# One residue for the missing middle

A walk propagates failure from n to n/3 only at n = 54t+39. In the
success direction this uses 18t+13 to pay for 54t+39. Every t used in
the walk has an explicit bound in terms of the input. The step is a
hypothesis of the checker, not an orbit identity.

Based on the affine-checker proof of PowerShortTree. The five moves
have a single continuation. No search code enters this proof.
-/
namespace CollatzConjecture.CatalanMiddleWalk

open PowerPairTransfer (Inv)
open PowerSixBand (First)
open PowerShortTree (val same odd)
open PowerSixShort (turn)
open PowerBoundaryQuartet (halves)

set_option maxHeartbeats 6000000
set_option maxRecDepth 65000

inductive Move where
  | H | O | I | E | D

def License (P : ℕ → Prop) (m : ℕ) : Prop :=
  ∀ t : ℕ, t ≤ 102*m → P (18*t+13) → P (54*t+39)

def check (A B : ℕ) : List Move → ℕ → ℕ → Bool
  | [], a, b => decide (a ≤ A ∧ 0 < b ∧ b < B)
  | .E :: p, a, b => check A B p (2*a) (2*b)
  | .H :: p, a, b => decide (a%2=0 ∧ b%2=0) && check A B p (a/2) (b/2)
  | .O :: p, a, b => decide (a%2=0 ∧ b%2=1) && check A B p (3*a/2) ((3*b+1)/2)
  | .I :: p, a, b => decide (a%3=0 ∧ b%3=2) && check A B p (2*a/3) ((2*b-1)/3)
  | .D :: p, a, b =>
    let u := a/54
    let v := b/54
    decide (a=54*u ∧ b=54*v+39 ∧ u ≤ 102*A ∧ v ≤ 102*B) &&
      check A B p (18*u) (18*v+13)

variable {A B a b u v j : ℕ} {P : ℕ → Prop}

theorem call (l : License P (val A B j)) (e : u ≤ 102*A) (f : v ≤ 102*B)
    (p : P (val (18*u) (18*v+13) j)) : P (val (54*u) (54*v+39) j) := by
  have bound : val u v j ≤ 102 * val A B j := by
    unfold val
    rw [mul_add, ← mul_assoc]
    exact Nat.add_le_add (Nat.mul_le_mul_right j e) f
  rw [show val (18*u) (18*v+13) j = 18*val u v j+13 by unfold val; ring] at p
  rw [show val (54*u) (54*v+39) j = 54*val u v j+39 by unfold val; ring]
  exact l _ bound p

theorem sound (p : List Move) (i : Inv P) (f : First P (val A B j))
    (l : License P (val A B j)) (h : check A B p a b = true) : P (val a b j) := by
  induction p generalizing a b with
  | nil =>
    simp only [check, decide_eq_true_eq] at h
    exact f.earlier _ (by unfold val; omega)
      (Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right j h.1) h.2.2)
  | cons t p ih =>
    cases t with
    | E =>
      rw [check] at h
      have w := ih h
      rw [show val (2*a) (2*b) j = 2*val a b j by unfold val; ring] at w
      exact (halves i _).mp w
    | H =>
      simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
      have e := same a b (a/2) (b/2) 1 2 0 j (by omega) (by omega)
      simp only [one_mul, add_zero] at e
      rw [e]
      exact (halves i _).mpr (ih h.2)
    | O =>
      simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
      have e := same a b (3*a/2) ((3*b+1)/2) 3 2 1 j (by omega) (by omega)
      exact (turn i (odd h.1.1 h.1.2 j) e).mpr (ih h.2)
    | I =>
      simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
      have e := same (2*a/3) ((2*b-1)/3) a b 3 2 1 j (by omega) (by omega)
      exact (turn i (odd (by omega) (by omega) j) e).mp (ih h.2)
    | D =>
      simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨ea, eb, e, g⟩, ok⟩ := h
      have w := call l e g (ih ok)
      rwa [← ea, ← eb] at w

def Solves (A B : ℕ) : Prop :=
  ∀ P : ℕ → Prop, Inv P → ∀ j, First P (val A B j) → License P (val A B j) → False

theorem leaf (p : List Move) (h : check A B p A B = true) : Solves A B :=
  fun _ i _ f l => f.missing (sound p i f l h)

theorem split (x : Solves (3*A) B) (y : Solves (3*A) (A+B))
    (z : Solves (3*A) (2*A+B)) : Solves A B := by
  intro P i j
  obtain ⟨t, h⟩ : ∃ t, j=3*t ∨ j=3*t+1 ∨ j=3*t+2 := ⟨j/3, by omega⟩
  rcases h with rfl | rfl | rfl
  · rw [show val A B (3*t) = val (3*A) B t by unfold val; ring]
    exact x P i t
  · rw [show val A B (3*t+1) = val (3*A) (A+B) t by unfold val; ring]
    exact y P i t
  rw [show val A B (3*t+2) = val (3*A) (2*A+B) t by unfold val; ring]
  exact z P i t

#print axioms call
#print axioms sound
#print axioms leaf
#print axioms split

end CollatzConjecture.CatalanMiddleWalk
