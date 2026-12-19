import Collatz.Ledger.PowerTriplingBand

/-!
# A proof tree for a pair of successful arguments

An edge J uses the rule at an odd v and requires independent proofs
at v and 3v. Both subtrees are strictly smaller trees, even if one
of the arguments increased. All checks concern entire progressions.
-/
namespace CollatzConjecture.PowerShortTree
open PowerPairTransfer (Inv)
open PowerSixBand (First)
open PowerSixShort (turn)
open PowerBoundaryQuartet (halves)
set_option maxHeartbeats 5400000
set_option maxRecDepth 65500

structure Game where
  cap : ℕ
  den : ℕ
  allow : ℕ → ℕ → Bool

def basic (k : ℕ) : Game := ⟨k,1,fun _ _ => true⟩
def val (a b j : ℕ) := a*j+b

def License (g : Game) (P : ℕ → Prop) (m : ℕ) :=
  ∀ a b, g.allow a b=true → ∀ j, (val a b j)%2=1 → g.den*val a b j ≤ g.cap*m →
    P (val a b j) → P (3*val a b j) → P (6*val a b j+1)

inductive Plan where
  | L
  | E (p : Plan)
  | H (p : Plan)
  | O (p : Plan)
  | I (p : Plan)
  | J (left right : Plan)

def check (g : Game) (A B : ℕ) : Plan → ℕ → ℕ → Bool
  | .L,a,b => decide (a ≤ A ∧ 0 < b ∧ b < B)
  | .E p,a,b => check g A B p (2*a) (2*b)
  | .H p,a,b => decide (a%2=0 ∧ b%2=0) && check g A B p (a/2) (b/2)
  | .O p,a,b => decide (a%2=0 ∧ b%2=1) && check g A B p (3*a/2) ((3*b+1)/2)
  | .I p,a,b => decide (a%3=0 ∧ b%3=2) && check g A B p (2*a/3) ((2*b-1)/3)
  | .J p q,a,b =>
    decide (a%12=0 ∧ b%12=7 ∧ g.den*(a/6) ≤ g.cap*A ∧ g.den*(b/6) ≤ g.cap*B) &&
      (g.allow (a/6) (b/6) &&
        (check g A B p (3*(a/6)) (3*(b/6)) && check g A B q (a/6) (b/6)))

variable {g : Game} {P : ℕ → Prop} {A B a b j : ℕ}

theorem odd (r : a%2=0) (s : b%2=1) (j : ℕ) : val a b j%2=1 := by
  unfold val
  rw [Nat.add_mod,Nat.mul_mod,r,s]
  simp

theorem same (a b c d n k h j : ℕ) (l : n*a=k*c) (r : n*b+h=k*d) :
    n*val a b j+h=k*val c d j := by
  unfold val
  rw [mul_add,mul_add,←mul_assoc,l,add_assoc,r,mul_assoc]

theorem pay (g : Game) (h : g.den*a ≤ g.cap*A) (k : g.den*b ≤ g.cap*B) (j : ℕ) :
    g.den*val a b j ≤ g.cap*val A B j := by
  unfold val
  rw [mul_add,mul_add,←mul_assoc,←mul_assoc]
  exact Nat.add_le_add (Nat.mul_le_mul_right j h) k

theorem sound (p : Plan) (i : Inv P) (f : First P (val A B j))
    (l : License g P (val A B j)) (h : check g A B p a b=true) : P (val a b j) := by
  induction p generalizing a b with
  | L =>
    simp only [check,decide_eq_true_eq] at h
    exact f.earlier _ (by unfold val;omega)
      (Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right j h.1) h.2.2)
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
    obtain ⟨⟨u,v,s,t⟩,ok,hp,hq⟩:=h
    have eq : val a b j=6*val (a/6) (b/6) j+1 := by
      conv => lhs;arg 1;rw [show a=6*(a/6) by omega]
      conv => lhs;arg 2;rw [show b=6*(b/6)+1 by omega]
      unfold val
      ring
    rw [eq]
    apply l _ _ ok j (odd (by omega) (by omega) j) (pay g s t j) (right hq)
    rw [show 3*val (a/6) (b/6) j=val (3*(a/6)) (3*(b/6)) j by unfold val;ring]
    exact left hp

def Solves (g : Game) (A B : ℕ) :=
  ∀ P : ℕ → Prop, Inv P → ∀ j, First P (val A B j) → License g P (val A B j) → False

theorem leaf (p : Plan) (h : check g A B p A B=true) : Solves g A B :=
  fun _ i _ f l => f.missing (sound p i f l h)

theorem split (x : Solves g (3*A) B) (y : Solves g (3*A) (A+B))
    (z : Solves g (3*A) (2*A+B)) : Solves g A B := by
  intro P i j
  obtain ⟨k,h⟩:∃ k, j=3*k ∨ j=3*k+1 ∨ j=3*k+2 := ⟨j/3,by omega⟩
  rcases h with rfl|rfl|rfl
  · rw [show val A B (3*k)=val (3*A) B k by unfold val;ring]
    exact x P i k
  · rw [show val A B (3*k+1)=val (3*A) (A+B) k by unfold val;ring]
    exact y P i k
  rw [show val A B (3*k+2)=val (3*A) (2*A+B) k by unfold val;ring]
  exact z P i k

theorem basic_license {k m : ℕ}
    (h : ∀ v, v%2=1 → v ≤ k*m → P v → P (3*v) → P (6*v+1)) : License (basic k) P m := by
  intro a b _ j o z
  change 1*val a b j ≤ k*m at z
  rw [one_mul] at z
  exact h _ o z

#print axioms odd
#print axioms same
#print axioms pay
#print axioms sound
#print axioms leaf
#print axioms split
#print axioms basic_license
end CollatzConjecture.PowerShortTree
