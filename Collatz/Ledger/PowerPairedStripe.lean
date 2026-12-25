import Collatz.Ledger.PowerPairedTariffCut

/-!
# A paired proof under the absence of a further missing middle

Keep the small-multiple tariff and its current missing middle w.
The only calls at or above w must be strictly above w and in
the indicated interval (in eighths of w). They require both
premises. Such calls are valid if that interval contains no gap.
-/
namespace CollatzConjecture.PowerPairedStripe
open PowerShortTree (val same odd)
open PowerSixShort (turn)
open PowerBoundaryQuartet (halves)
open PowerTritWalk (mul)
open PowerPairedMix (Tree)
open PowerPairedTariff (Context Approved credit Target)
open PowerShortWitness (Missing)
set_option maxHeartbeats 6000000
set_option maxRecDepth 72000

def Within (lo hi w r : ℕ) := w<r ∧ lo*w≤8*r ∧ 8*r<hi*w
def Absent (lo hi w : ℕ) (P : ℕ → Prop) := ∀ r, Within lo hi w r → ¬Missing P r
abbrev Permitted (lo hi C D a b : ℕ) :=
  (a≤C ∧ b<D) ∨
  (C≤a ∧ D<b ∧ lo*C≤8*a ∧ lo*D≤8*b ∧ 8*a≤hi*C ∧ 8*b<hi*D)

variable {P : ℕ → Prop} {A B C D a b j m w n r lo hi : ℕ}

theorem action (ctx : Context P m n (val C D j)) (no : Absent lo hi (val C D j) P)
    (f : Permitted lo hi C D a b) (o : val a b j%2=1)
    (p : P (val a b j)) (q : P (3*val a b j)) : P (6*val a b j+1) := by
  rcases f with ⟨g,d⟩|⟨g,d,e,l,h,s⟩
  · exact ctx.early _ o (Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right j g) d) p q
  by_contra bad
  apply no (val a b j) _ ⟨o,p,bad,q⟩
  unfold Within val
  refine ⟨Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right j g) d,?_,?_⟩
  · rw [mul_add,mul_add,←mul_assoc,←mul_assoc]
    exact Nat.add_le_add (Nat.mul_le_mul_right j e) l
  rw [mul_add,mul_add,←mul_assoc,←mul_assoc]
  exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right j h) s

def check (lo hi A B C D : ℕ) : Tree → ℕ → ℕ → Bool
  | .L,a,b => decide (Approved A B C D a b)
  | .E p,a,b => check lo hi A B C D p (2*a) (2*b)
  | .H p,a,b => decide (a%2=0 ∧ b%2=0) && check lo hi A B C D p (a/2) (b/2)
  | .O p,a,b => decide (a%2=0 ∧ b%2=1) && check lo hi A B C D p (3*a/2) ((3*b+1)/2)
  | .I p,a,b => decide (a%3=0 ∧ b%3=2) && check lo hi A B C D p (2*a/3) ((2*b-1)/3)
  | .D _,_,_ => false
  | .F p q,a,b =>
    decide (a%2=0 ∧ b%2=1) &&
      (check lo hi A B C D p (a/2) (b/2) && check lo hi A B C D q (2*a) (2*b+1))
  | .J p q,a,b =>
    decide (a%12=0 ∧ b%12=7 ∧ Permitted lo hi C D (a/6) (b/6)) &&
      (check lo hi A B C D p (a/6) (b/6) && check lo hi A B C D q (3*(a/6)) (3*(b/6)))


theorem sound (p : Tree) (ctx : Context P m (val A B j) (val C D j))
    (no : Absent lo hi (val C D j) P)
    (h : check lo hi A B C D p a b=true) : P (val a b j) := by
  have i:=ctx.inv
  induction p generalizing a b with
  | L =>
    simp only [check,decide_eq_true_eq] at h
    exact credit ctx h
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
  | D _ _ => simp [check] at h
  | F p q left right =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨s,t⟩,hp,hq⟩:=h
    rcases PowerSixTriple.triple i (odd s t j) with f|f
    · have e:=same (a/2) (b/2) a b 2 1 1 j (by omega) (by omega)
      rw [one_mul] at e
      apply f.mpr
      rw [show val a b j/2=val (a/2) (b/2) j by omega]
      exact left hp
    apply f.mpr
    rw [show 2*val a b j+1=val (2*a) (2*b+1) j by unfold val;ring]
    exact right hq
  | J p q left right =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨u,v,g⟩,hp,hq⟩:=h
    have e:=same (a/6) (b/6) a b 6 1 1 j (by omega) (by omega)
    rw [one_mul] at e
    rw [← e]
    apply action ctx no g (odd (by omega) (by omega) j) (left hp)
    rw [←mul]
    exact right hq

def root (lo hi : ℕ) (r : Target) (p : Tree) (A B C D : ℕ) := match r with
  | .M => check lo hi A B C D p A B
  | .U => check lo hi A B C D p (2*A) (2*B+1)
  | .W => check lo hi A B C D p (6*C) (6*D+1)

def Solves (lo hi A B C D : ℕ) :=
  ∀ j (P : ℕ → Prop) m, Context P m (val A B j) (val C D j) → Absent lo hi (val C D j) P → P (val A B j)

theorem leaf (r : Target) (p : Tree) (h : root lo hi r p A B C D=true) : Solves lo hi A B C D := by
  intro j P m ctx no
  cases r with
  | M => exact sound p ctx no h
  | W =>
    have a:=sound p ctx no (a:=6*C) (b:=6*D+1) h
    rw [show val (6*C) (6*D+1) j=6*val C D j+1 by unfold val;ring] at a
    exact (ctx.gap.middle a).elim
  | U =>
    have a:=sound p ctx no (a:=2*A) (b:=2*B+1) h
    rw [show val (2*A) (2*B+1) j=2*val A B j+1 by unfold val;ring] at a
    obtain ⟨s,z,q⟩:=ctx.small
    have o:=q.odd
    rcases PowerSixTriple.triple ctx.inv (m:=val A B j) (by omega) with h|h
    · apply h.mpr
      rw [show val A B j/2=(3*s-1)/2 by omega]
      exact q.halfpaid ctx.inv ctx.first ctx.early
    exact h.mpr a

theorem split2 (x : Solves lo hi (2*A) B (2*C) D) (y : Solves lo hi (2*A) (A+B) (2*C) (C+D)) : Solves lo hi A B C D := by
  intro j
  obtain ⟨k,h⟩:∃ k, j=2*k ∨ j=2*k+1 := ⟨j/2,by omega⟩
  rcases h with rfl|rfl
  · rw [show val A B (2*k)=val (2*A) B k by unfold val;ring,
      show val C D (2*k)=val (2*C) D k by unfold val;ring]
    exact x k
  rw [show val A B (2*k+1)=val (2*A) (A+B) k by unfold val;ring,
      show val C D (2*k+1)=val (2*C) (C+D) k by unfold val;ring]
  exact y k

theorem split3 (x : Solves lo hi (3*A) B (3*C) D) (y : Solves lo hi (3*A) (A+B) (3*C) (C+D))
    (z : Solves lo hi (3*A) (2*A+B) (3*C) (2*C+D)) : Solves lo hi A B C D := by
  intro j
  obtain ⟨k,h⟩:∃ k, j=3*k ∨ j=3*k+1 ∨ j=3*k+2 := ⟨j/3,by omega⟩
  rcases h with rfl|rfl|rfl
  · rw [show val A B (3*k)=val (3*A) B k by unfold val;ring,
      show val C D (3*k)=val (3*C) D k by unfold val;ring]
    exact x k
  · rw [show val A B (3*k+1)=val (3*A) (A+B) k by unfold val;ring,
      show val C D (3*k+1)=val (3*C) (C+D) k by unfold val;ring]
    exact y k
  rw [show val A B (3*k+2)=val (3*A) (2*A+B) k by unfold val;ring,
      show val C D (3*k+2)=val (3*C) (2*C+D) k by unfold val;ring]
  exact z k

#print axioms action
#print axioms sound
#print axioms leaf
#print axioms split2
#print axioms split3
end CollatzConjecture.PowerPairedStripe
