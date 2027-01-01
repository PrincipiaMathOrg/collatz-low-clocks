import Collatz.Ledger.PowerTritFirst

/-!
# Strict trit purchases from a common seed

If q(N+1)=27x+1, the starting seed is N+1. A leaf can use that
seed or the interval strictly below x/203. Every D edge has index
strictly below x. Here q is a power of two in the application.
-/
namespace CollatzConjecture.PowerShiftWalk
open PowerTritWalk (Op mul)
open PowerTritFirst (Prior interval)
open PowerPairTransfer (Inv)
open PowerShortTree (val same odd)
open PowerSixShort (turn)
open PowerBoundaryQuartet (halves)
set_option maxHeartbeats 4800000
set_option maxRecDepth 65000

def check (q A B : ℕ) : List Op → ℕ → ℕ → Bool
  | [],a,b => decide ((a=A ∧ b=B+1) ∨
      (0<b ∧ 203*27*a ≤ q*A ∧ 203*27*b+1 < q*(B+1)))
  | .E::p,a,b => check q A B p (2*a) (2*b)
  | .H::p,a,b => decide (a%2=0 ∧ b%2=0) && check q A B p (a/2) (b/2)
  | .O::p,a,b => decide (a%2=0 ∧ b%2=1) && check q A B p (3*a/2) ((3*b+1)/2)
  | .I::p,a,b => decide (a%3=0 ∧ b%3=2) && check q A B p (2*a/3) ((2*b-1)/3)
  | .D::p,a,b =>
    let u:=a/27
    let v:=b/27
    decide (a=27*u ∧ b=27*v ∧ u%2=0 ∧ v%2=1 ∧ 27*u ≤ q*A ∧ 27*v+1 < q*(B+1)) &&
      check q A B p (9*u) (9*v)

variable {q A B a b u v j x : ℕ} {P : ℕ → Prop}

theorem cheap (e : q*(val A B j+1)=27*x+1)
    (s : 27*a ≤ q*A) (t : 27*b+1 < q*(B+1)) : val a b j < x := by
  have h:=Nat.mul_le_mul_right j s
  unfold val at *
  rw [add_assoc, Nat.mul_add,← Nat.mul_assoc] at e
  rw [Nat.mul_assoc 27] at h
  omega

theorem small (e : q*(val A B j+1)=27*x+1)
    (s : 203*27*a ≤ q*A) (t : 203*27*b+1 < q*(B+1)) : 203*val a b j < x := by
  rw [←mul]
  apply cheap e
  · rwa [show 27*(203*a)=203*27*a by ring]
  rwa [show 27*(203*b)=203*27*b by ring]

theorem sound (p : List Op) (i : Inv P) (o : P 1) (l : Prior P x)
    (e : q*(val A B j+1)=27*x+1) (seed : P (val A B j+1))
    (h : check q A B p a b=true) : P (val a b j) := by
  induction p generalizing a b with
  | nil =>
    simp only [check,decide_eq_true_eq] at h
    rcases h with ⟨sa,sb⟩|⟨u,s,t⟩
    · rwa [sa,sb,show val A (B+1) j=val A B j+1 by unfold val;ring]
    exact interval i o l (by unfold val;omega) (small e s t)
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
      obtain ⟨⟨ea,eb,g,r,s,t⟩,ok⟩:=h
      have w:=ih ok
      rw [mul] at w
      have y:=l _ (cheap e s t) (odd g r j) w
      rw [ea,eb,mul]
      exact y

def Ready (q A B : ℕ) :=
  ∀ j x, q*(val A B j+1)=27*x+1 → ∀ P : ℕ → Prop, Inv P → P 1 → Prior P x →
    P (val A B j+1) → P (val A B j)

theorem leaf (p : List Op) (h : check q A B p A B=true) : Ready q A B :=
  fun _ _ e _ i o l seed => sound p i o l e seed h

theorem split (x : Ready q (3*A) B) (y : Ready q (3*A) (A+B))
    (z : Ready q (3*A) (2*A+B)) : Ready q A B := by
  intro j
  obtain ⟨t,h⟩:∃ t, j=3*t ∨ j=3*t+1 ∨ j=3*t+2 := ⟨j/3,by omega⟩
  rcases h with rfl|rfl|rfl
  · rw [show val A B (3*t)=val (3*A) B t by unfold val;ring]
    exact x t
  · rw [show val A B (3*t+1)=val (3*A) (A+B) t by unfold val;ring]
    exact y t
  rw [show val A B (3*t+2)=val (3*A) (2*A+B) t by unfold val;ring]
  exact z t

#print axioms cheap
#print axioms small
#print axioms sound
#print axioms leaf
#print axioms split
end CollatzConjecture.PowerShiftWalk
