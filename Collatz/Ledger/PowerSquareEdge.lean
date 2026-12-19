import Collatz.Ledger.PowerSquareFirst

/-!
# A proof word at the smaller of the two prices

The root V has q(V+δ)=27k+1. The forward case has δ=1 and seed V+1.
The reverse case has δ=0 and seed 27k. Neither direction can use k.
The interval lemma pays 120y<27k and also the lower arms of odd forks.
-/
namespace CollatzConjecture.PowerSquareEdge
open PowerSquareWalk (Op)
open PowerPairTransfer (Inv)
open PowerTritWalk (mul)
open PowerShortTree (val same odd)
open PowerSixShort (turn)
open PowerBoundaryQuartet (halves)
open PowerSquareFirst (Prior interval)
set_option maxHeartbeats 4700000
set_option maxRecDepth 65000

def check (q δ A B : ℕ) : List Op → ℕ → ℕ → Bool
  | [],a,b => decide ((δ=1 ∧ a=A ∧ b=B+1) ∨ (δ=0 ∧ a=q*A ∧ b+1=q*B) ∨
      (0<b ∧ 120*a ≤ q*A ∧ 120*b+1 < q*(B+δ)))
  | .E::p,a,b => check q δ A B p (2*a) (2*b)
  | .H::p,a,b => decide (a%2=0 ∧ b%2=0) && check q δ A B p (a/2) (b/2)
  | .O::p,a,b => decide (a%2=0 ∧ b%2=1) && check q δ A B p (3*a/2) ((3*b+1)/2)
  | .I::p,a,b => decide (a%3=0 ∧ b%3=2) && check q δ A B p (2*a/3) ((2*b-1)/3)
  | .D::p,a,b =>
    let u:=a/27
    let v:=b/27
    decide (a=27*u ∧ b=27*v ∧ 27*u ≤ q*A ∧ 27*v+1 < q*(B+δ)) &&
      check q δ A B p (9*u) (9*v)
  | .T::p,a,b =>
    let u:=a/9
    let v:=b/9
    decide (a=9*u ∧ b=9*v ∧ 27*u ≤ q*A ∧ 27*v+1 < q*(B+δ)) &&
      check q δ A B p (27*u) (27*v)
  | .U::p,a,b =>
    decide (a%2=0 ∧ b%2=1 ∧ 3 ≤ b ∧ 60*a ≤ q*A ∧ 60*(b-1)+1 < q*(B+δ)) &&
      check q δ A B p (2*a) (2*b+1)

variable {q δ k A B a b u v j : ℕ} {P : ℕ → Prop}

theorem cheap (eqn : q*(val A B j+δ)=27*k+1)
    (s : a ≤ q*A) (t : b+1 < q*(B+δ)) : val a b j < 27*k := by
  have h:=Nat.mul_le_mul_right j s
  unfold val at *
  rw [add_assoc,Nat.mul_add,←Nat.mul_assoc] at eqn
  omega

theorem credit (i : Inv P) (l : Prior P k) (eqn : q*(val A B j+δ)=27*k+1)
    (s : 27*u ≤ q*A) (t : 27*v+1 < q*(B+δ)) :
    P (val (9*u) (9*v) j) ↔ P (val (27*u) (27*v) j) := by
  have a:=cheap eqn s t
  rw [mul] at a
  rw [mul,mul]
  have pos : 0<k := by omega
  have w:=PowerSquareWalk.license (m:=k-1) (k:=27) i
    (fun x o h => l x (by omega) o)
  exact w _ (by omega)

theorem upper (i : Inv P) (one : P 1) (l : Prior P k) (eqn : q*(val A B j+δ)=27*k+1)
    (e : a%2=0) (o : b%2=1) (p : 3 ≤ b) (s : 60*a ≤ q*A)
    (t : 60*(b-1)+1 < q*(B+δ)) (g : P (val (2*a) (2*b+1) j)) : P (val a b j) := by
  rcases PowerSixTriple.triple i (odd e o j) with h|h
  · have w:=cheap eqn s t
    rw [mul] at w
    apply h.mpr
    apply interval i one l
    · unfold val;omega
    have := odd e o j
    unfold val at *
    omega
  exact h.mpr (by rwa [show 2*val a b j+1=val (2*a) (2*b+1) j by unfold val;ring])

def Seed (P : ℕ → Prop) (δ k V : ℕ) :=
  (δ=1 → P (V+1)) ∧ (δ=0 → P (27*k))

theorem sound (p : List Op) (i : Inv P) (one : P 1) (l : Prior P k)
    (eqn : q*(val A B j+δ)=27*k+1) (seed : Seed P δ k (val A B j))
    (h : check q δ A B p a b=true) : P (val a b j) := by
  induction p generalizing a b with
  | nil =>
    simp only [check,decide_eq_true_eq] at h
    rcases h with ⟨d,ha,hb⟩|⟨d,rfl,h⟩|⟨u,s,t⟩
    · rw [ha,hb,show val A (B+1) j=val A B j+1 by unfold val;ring]
      exact seed.1 d
    · have g : val (q*A) b j=27*k := by
        rw [d,add_zero] at eqn
        unfold val at *
        rw [Nat.mul_add,←Nat.mul_assoc] at eqn
        omega
      rw [g]
      exact seed.2 d
    have w:=cheap eqn s t
    rw [mul] at w
    exact interval i one l (by unfold val;omega) (by omega)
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
      have a':=(credit i l eqn s t).mp (ih ok)
      rwa [←ea,←eb] at a'
    | T =>
      simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
      obtain ⟨⟨ea,eb,s,t⟩,ok⟩:=h
      have a':=(credit i l eqn s t).mpr (ih ok)
      rwa [←ea,←eb] at a'
    | U =>
      simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
      obtain ⟨⟨e,o,r,s,t⟩,ok⟩:=h
      exact upper i one l eqn e o r s t (ih ok)

def Solves (q δ A B : ℕ) :=
  ∀ P : ℕ → Prop, Inv P → ∀ j k, q*(val A B j+δ)=27*k+1 →
    P 1 → Prior P k → Seed P δ k (val A B j) → P (val A B j)

theorem leaf (p : List Op) (h : check q δ A B p A B=true) : Solves q δ A B :=
  fun _ i _ _ eqn one l seed => sound p i one l eqn seed h

theorem split (x : Solves q δ (3*A) B) (y : Solves q δ (3*A) (A+B))
    (z : Solves q δ (3*A) (2*A+B)) : Solves q δ A B := by
  intro P i j
  obtain ⟨t,h⟩:∃ t, j=3*t ∨ j=3*t+1 ∨ j=3*t+2 := ⟨j/3,by omega⟩
  rcases h with rfl|rfl|rfl
  · rw [show val A B (3*t)=val (3*A) B t by unfold val;ring]
    exact x P i t
  · rw [show val A B (3*t+1)=val (3*A) (A+B) t by unfold val;ring]
    exact y P i t
  rw [show val A B (3*t+2)=val (3*A) (2*A+B) t by unfold val;ring]
  exact z P i t

theorem binary (x : Solves q δ (2*A) B) (y : Solves q δ (2*A) (A+B)) : Solves q δ A B := by
  intro P i j
  obtain ⟨t,h⟩:∃ t, j=2*t ∨ j=2*t+1 := ⟨j/2,by omega⟩
  rcases h with rfl|rfl
  · rw [show val A B (2*t)=val (2*A) B t by unfold val;ring]
    exact x P i t
  rw [show val A B (2*t+1)=val (2*A) (A+B) t by unfold val;ring]
  exact y P i t

#print axioms cheap
#print axioms credit
#print axioms upper
#print axioms sound
#print axioms leaf
#print axioms split
#print axioms binary
end CollatzConjecture.PowerSquareEdge
