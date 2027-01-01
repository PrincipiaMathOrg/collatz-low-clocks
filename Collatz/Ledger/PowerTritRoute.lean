import Collatz.Ledger.PowerTritWalk

/-!
# A contracting path with an explicit bound on the number of extra steps

Ordinary half and odd steps are reversible. The additional step is
directed from 27x to 9x. It is recorded separately on the path.
-/
namespace CollatzConjecture.PowerTritRoute
open PowerTritWalk (Op check)
open PowerShortTree (val same odd)
open PowerPairTransfer (Inv)
open PowerSixShort (turn)
open PowerBoundaryQuartet (halves)
set_option maxHeartbeats 6400000
set_option maxRecDepth 65000

inductive Step (m : ℕ) : ℕ → ℕ → ℕ → Prop where
  | half (x : ℕ) : Step m (2*x) x 0
  | twice (x : ℕ) : Step m x (2*x) 0
  | odd {x y : ℕ} (p : x%2=1) (e : 3*x+1=2*y) : Step m x y 0
  | back {x y : ℕ} (p : x%2=1) (e : 3*x+1=2*y) : Step m y x 0
  | extra {x : ℕ} (p : x%2=1) (e : x ≤ 203*m) : Step m (27*x) (9*x) 1

inductive Path (m : ℕ) : ℕ → ℕ → ℕ → ℕ → Prop where
  | stay (x : ℕ) : Path m x x 0 0
  | cons {x y z l k h : ℕ} (a : Step m x y h) (b : Path m y z l k) :
      Path m x z (l+1) (k+h)

variable {m n x y z l t k h r s a b A B j : ℕ} {P : ℕ → Prop}

theorem Step.mono (a : Step m x y h) (e : m ≤ n) : Step n x y h := by
  cases a with
  | half => exact .half _
  | twice => exact .twice _
  | odd u v => exact .odd u v
  | back u v => exact .back u v
  | extra u v => exact .extra u (by omega)

theorem Path.mono (a : Path m x y l k) (e : m ≤ n) : Path n x y l k := by
  induction a with
  | stay => exact .stay _
  | cons g _ ih => exact .cons (g.mono e) ih

theorem Path.append (a : Path m x y l k) (b : Path m y z r s) : Path m x z (l+r) (k+s) := by
  induction a with
  | stay => simpa using b
  | @cons u v w i j q g _ ih =>
    rw [show i+1+r=i+r+1 by omega,show j+q+s=j+s+q by omega]
    exact .cons g (ih b)

theorem Path.sound (a : Path m x y l k) (i : Inv P) (g : PowerTritWalk.License 9 203 P m)
    (p : P y) : P x := by
  induction a with
  | stay => exact p
  | cons f _ ih =>
    have z:=ih p
    cases f with
    | half => exact (halves i _).mpr z
    | twice => exact (halves i _).mp z
    | odd u v => exact (turn i u v).mpr z
    | back u v => exact (turn i u v).mp z
    | extra u v => exact g _ u v z

def finish : List Op → ℕ → ℕ → ℕ × ℕ
  | [],a,b => (a,b)
  | .H::p,a,b => finish p (a/2) (b/2)
  | .O::p,a,b => finish p (3*a/2) ((3*b+1)/2)
  | .I::p,a,b => finish p (2*a/3) ((2*b-1)/3)
  | .E::p,a,b => finish p (2*a) (2*b)
  | .D::p,a,b => finish p (9*(a/27)) (9*(b/27))

def calls : List Op → ℕ
  | [] => 0
  | .D::p => calls p+1
  | _::p => calls p

theorem walk (p : List Op) (f : check 9 203 A B p a b=true) (j : ℕ) :
    Path (val A B j) (val a b j) (val (finish p a b).1 (finish p a b).2 j)
      p.length (calls p) := by
  induction p generalizing a b with
  | nil => exact .stay _
  | cons t p ih =>
    cases t with
    | E =>
      rw [check] at f
      have v:=ih f
      rw [PowerTritWalk.mul] at v
      exact .cons (.twice _) v
    | H =>
      simp only [check,Bool.and_eq_true,decide_eq_true_eq] at f
      have e:=same a b (a/2) (b/2) 1 2 0 j (by omega) (by omega)
      simp only [one_mul,add_zero] at e
      rw [e]
      exact .cons (.half _) (ih f.2)
    | O =>
      simp only [check,Bool.and_eq_true,decide_eq_true_eq] at f
      have e:=same a b (3*a/2) ((3*b+1)/2) 3 2 1 j (by omega) (by omega)
      exact .cons (.odd (odd f.1.1 f.1.2 j) e) (ih f.2)
    | I =>
      simp only [check,Bool.and_eq_true,decide_eq_true_eq] at f
      have e:=same (2*a/3) ((2*b-1)/3) a b 3 2 1 j (by omega) (by omega)
      exact .cons (.back (odd (by omega) (by omega) j) e) (ih f.2)
    | D =>
      simp only [check,Bool.and_eq_true,decide_eq_true_eq] at f
      obtain ⟨⟨ea,eb,o,r,u,v⟩,ok⟩:=f
      have z:=ih ok
      rw [PowerTritWalk.mul] at z
      have f₁ : val (a/(3*9)) (b/(3*9)) j ≤ 203*val A B j := by
        rw [←PowerTritWalk.mul]
        exact Nat.add_le_add (Nat.mul_le_mul_right j u) v
      have e:=Path.cons (.extra (odd o r j) f₁) z
      rw [←PowerTritWalk.mul] at e
      change a=27*(a/(3*9)) at ea
      change b=27*(b/(3*9)) at eb
      rw [←ea,←eb] at e
      exact e

def Block (n : ℕ) := ∃ y l k, 0<y ∧ 16*y ≤ 15*n ∧ l ≤ 181 ∧ k ≤ 16 ∧ Path n n y l k

def Tight (A B : ℕ) := ∀ j, Block (val A B j)

def ok (A B : ℕ) (p : List Op) :=
  check 9 203 A B p A B && decide (p.length ≤ 181 ∧ calls p ≤ 16 ∧
    0 < (finish p A B).2 ∧ 16*(finish p A B).1 ≤ 15*A ∧ 16*(finish p A B).2 ≤ 15*B)

theorem tight (p : List Op) (h : ok A B p=true) : Tight A B := by
  simp only [ok,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨w,l,k,z,c,d⟩:=h
  intro j
  refine ⟨_,_,_,?_,?_,l,k,walk p w j⟩
  · unfold val
    omega
  rw [←PowerTritWalk.mul,←PowerTritWalk.mul]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ c) d

theorem split (x : Tight (3*A) B) (y : Tight (3*A) (A+B))
    (z : Tight (3*A) (2*A+B)) : Tight A B := by
  intro j
  obtain ⟨t,h⟩:∃ t, j=3*t ∨ j=3*t+1 ∨ j=3*t+2 := ⟨j/3,by omega⟩
  rcases h with rfl|rfl|rfl
  · rw [show val A B (3*t)=val (3*A) B t by unfold val;ring]
    exact x t
  · rw [show val A B (3*t+1)=val (3*A) (A+B) t by unfold val;ring]
    exact y t
  rw [show val A B (3*t+2)=val (3*A) (2*A+B) t by unfold val;ring]
  exact z t

theorem solved (v : Tight A B) : PowerTritWalk.Solves 9 203 A B := by
  intro P i j h l
  obtain ⟨y,_,_,p,e,_,_,w⟩:=v j
  exact h.missing (w.sound i l (h.earlier y p (by omega)))

#print axioms Step.mono
#print axioms Path.mono
#print axioms Path.append
#print axioms Path.sound
#print axioms walk
#print axioms tight
#print axioms split
#print axioms solved
end CollatzConjecture.PowerTritRoute
