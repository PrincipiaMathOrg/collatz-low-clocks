import Collatz.Community.Ledger.Row314LeastShortWitness

namespace CollatzConjecture.Row314LeastShortPlan
open Row314LeastShortWitness (Prior Gap)
set_option maxRecDepth 18000
set_option maxHeartbeats 4000000

def val (a b j : Nat) := a*j+b

inductive Plan where
  | V
  | T
  | L
  | E (p : Plan)
  | H (p : Plan)
  | O (p : Plan)
  | I (p : Plan)
  | J (left right : Plan)

def check (K A B : Nat) : Plan → Nat → Nat → Bool
  | .V,a,b => decide (a=A ∧ b=B)
  | .T,a,b => decide (a=3*A ∧ b=3*B)
  | .L,a,b => decide (K*a ≤ A ∧ 0 < b ∧ K*b < B)
  | .E p,a,b => check K A B p (2*a) (2*b)
  | .H p,a,b => decide (a%2=0 ∧ b%2=0) && check K A B p (a/2) (b/2)
  | .O p,a,b => decide (a%2=0 ∧ b%2=1) && check K A B p (3*a/2) ((3*b+1)/2)
  | .I p,a,b => decide (a%3=0 ∧ b%3=2) && check K A B p (2*a/3) ((2*b-1)/3)
  | .J p q,a,b =>
    decide (a%12=0 ∧ b%12=7 ∧ a/6 ≤ A ∧ b/6 < B) &&
      (check K A B p (3*(a/6)) (3*(b/6)) && check K A B q (a/6) (b/6))

variable {P : Nat → Prop} {A B a b j K : Nat}
theorem odd (r : a%2=0) (s : b%2=1) (j : ℕ) : val a b j%2=1 := by
  unfold val
  rw [Nat.add_mod,Nat.mul_mod,r,s]
  simp

theorem same (a b c d n k h j : ℕ) (l : n*a=k*c) (r : n*b+h=k*d) :
    n*val a b j+h=k*val c d j := by
  unfold val
  rw [mul_add,mul_add,←mul_assoc,l,add_assoc,r,mul_assoc]

private theorem halves (inv : ∀ x, P x ↔ P (shortcutStep x)) (x : Nat) : P (2*x) ↔ P x := by
  convert inv (2*x) using 2
  unfold shortcutStep
  simp only [Nat.even_iff]
  split <;> omega

private theorem turn {x y : Nat} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (oddx : x%2=1) (h : 3*x+1=2*y) : P x ↔ P y := by
  convert inv x using 2
  unfold shortcutStep
  simp only [Nat.even_iff]
  split <;> omega

theorem sound (p : Plan) (i : ∀ x, P x ↔ P (shortcutStep x))
    (prior : Prior P K (val A B j)) (v : P (val A B j)) (t : P (3*val A B j))
    (h : check K A B p a b = true) : P (val a b j) := by
  induction p generalizing a b with
  | V =>
    simp only [check,decide_eq_true_eq] at h
    simpa only [h.1,h.2] using v
  | T =>
    simp only [check,decide_eq_true_eq] at h
    rw [h.1,h.2,show val (3*A) (3*B) j = 3*val A B j by unfold val;ring]
    exact t
  | L =>
    simp only [check,decide_eq_true_eq] at h
    apply prior.tiny _ (by unfold val;omega)
    unfold val
    rw [Nat.mul_add,←Nat.mul_assoc]
    exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right j h.1) h.2.2
  | E p ih =>
    rw [check] at h
    have q:=ih h
    rw [show val (2*a) (2*b) j=2*val a b j by unfold val;ring] at q
    exact (halves i _).mp q
  | H p ih =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
    have e:=same a b (a/2) (b/2) 1 2 0 j (by omega) (by omega)
    simp only [one_mul,add_zero] at e
    rw [e]
    exact (halves i _).mpr (ih h.2)
  | O p ih =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
    have e:=same a b (3*a/2) ((3*b+1)/2) 3 2 1 j (by omega) (by omega)
    exact (turn i (odd h.1.1 h.1.2 j) e).mpr (ih h.2)
  | I p ih =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
    have e:=same (2*a/3) ((2*b-1)/3) a b 3 2 1 j (by omega) (by omega)
    exact (turn i (odd (by omega) (by omega) j) e).mp (ih h.2)
  | J p q left right =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨u,vv,s,t'⟩,hp,hq⟩:=h
    have eq : val a b j=6*val (a/6) (b/6) j+1 := by
      conv => lhs;arg 1;rw [show a=6*(a/6) by omega]
      conv => lhs;arg 2;rw [show b=6*(b/6)+1 by omega]
      unfold val
      ring
    rw [eq]
    apply prior.earlier _ (odd (by omega) (by omega) j)
        (Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right j s) t') (right hq)
    rw [show 3*val (a/6) (b/6) j=val (3*(a/6)) (3*(b/6)) j by unfold val;ring]
    exact left hp

theorem excludes (p : Plan) (checked : check K A B p (6*A) (6*B+1) = true)
    (inv : ∀ x, P x ↔ P (shortcutStep x)) (prior : Prior P K (val A B j)) :
    ¬ Gap P (val A B j) := by
  intro gap
  have paid := sound p inv prior gap.2.1 gap.2.2.1 checked
  apply gap.2.2.2
  convert paid using 1 <;> unfold val <;> ring

end CollatzConjecture.Row314LeastShortPlan
#print axioms CollatzConjecture.Row314LeastShortPlan.sound
#print axioms CollatzConjecture.Row314LeastShortPlan.excludes
