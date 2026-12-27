import Collatz.Ledger.PowerPairedCrossing

/-!
# Coupled trit and paired calls

The grants are interpreted in one invariant predicate on all positive
integers. At a fork both children are proved. At a join the price bounds
the odd argument before any shortcut. All trits go in the same direction.
-/
namespace CollatzConjecture.PowerPairedMix
open PowerPairTransfer (Inv)
open PowerShortTree (val same odd)
open PowerSixShort (turn)
open PowerBoundaryQuartet (halves)
open PowerTritWalk (mul)
open PowerTritFirst (Prior)
open PowerPairedHeight (Early)
set_option maxHeartbeats 5400000
set_option maxRecDepth 65000

structure Price where
  scale : ℕ
  margin : ℕ
  den : ℕ
  cap : ℕ
  extra : ℕ

def base : Price := ⟨1,1,1,17,0⟩
def nine : Price := ⟨3,0,9,512,2⟩

structure Grant (g : Price) (P : ℕ → Prop) (u : ℕ) : Prop where
  low : ∀ a, 0<a → a+g.margin ≤ g.scale*u → P a
  trit : ∀ p, p ≤ g.scale*u → P (9*p) → P (27*p)
  pair : ∀ r, r%2=1 → g.den*r+g.extra ≤ g.cap*u → P r → P (3*r) → P (6*r+1)

inductive Tree where
  | L
  | E (p : Tree)
  | H (p : Tree)
  | O (p : Tree)
  | I (p : Tree)
  | D (p : Tree)
  | F (l r : Tree)
  | J (l r : Tree)

def check (g : Price) (A B : ℕ) : Tree → ℕ → ℕ → Bool
  | .L,a,b => decide (a ≤ g.scale*A ∧ 0 < b ∧ b+g.margin ≤ g.scale*B)
  | .E p,a,b => check g A B p (2*a) (2*b)
  | .H p,a,b => decide (a%2=0 ∧ b%2=0) && check g A B p (a/2) (b/2)
  | .O p,a,b => decide (a%2=0 ∧ b%2=1) && check g A B p (3*a/2) ((3*b+1)/2)
  | .I p,a,b => decide (a%3=0 ∧ b%3=2) && check g A B p (2*a/3) ((2*b-1)/3)
  | .D p,a,b =>
    decide (a=27*(a/27) ∧ b=27*(b/27) ∧ a/27 ≤ g.scale*A ∧ b/27 ≤ g.scale*B) &&
      check g A B p (9*(a/27)) (9*(b/27))
  | .F p q,a,b =>
    decide (a%2=0 ∧ b%2=1) &&
      (check g A B p (a/2) (b/2) && check g A B q (2*a) (2*b+1))
  | .J p q,a,b =>
    decide (a%12=0 ∧ b%12=7 ∧ g.den*(a/6) ≤ g.cap*A ∧ g.den*(b/6)+g.extra ≤ g.cap*B) &&
      (check g A B p (a/6) (b/6) && check g A B q (3*(a/6)) (3*(b/6)))

variable {P : ℕ → Prop} {g : Price} {A B a b j x m u w : ℕ}

theorem trit (i : Inv P) (pr : Prior P x) (l : a<x) : P (9*a) → P (27*a) := by
  by_cases z : a=0
  · subst a; exact id
  obtain ⟨h,p,o,rfl⟩:=Nat.exists_eq_two_pow_mul_odd z
  rw [mul_left_comm 9,mul_left_comm 27,Row314TowerZero.zero_line i,Row314TowerZero.zero_line i]
  have e:=Nat.mul_le_mul_right p (show 1 ≤ 2^h by exact Nat.succ_le_of_lt (by positivity))
  exact pr p (by omega) (Nat.odd_iff.mp o)

theorem pay {d k e : ℕ} (s : d*a ≤ k*A) (t : d*b+e ≤ k*B) (j : ℕ) :
    d*val a b j+e ≤ k*val A B j := by
  unfold val
  rw [mul_add,mul_add,←mul_assoc,←mul_assoc,add_assoc]
  exact Nat.add_le_add (Nat.mul_le_mul_right j s) t

theorem rate {k e : ℕ} (s : a ≤ k*A) (t : b+e ≤ k*B) (j : ℕ) :
    val a b j+e ≤ k*val A B j := by
  simpa only [one_mul] using
    pay (d:=1) (k:=k) (a:=a) (b:=b) (e:=e) (A:=A) (B:=B)
      (by rw [one_mul]; exact s) (by rw [one_mul]; exact t) j

theorem sound (p : Tree) (i : Inv P) (l : Grant g P (val A B j))
    (h : check g A B p a b=true) : P (val a b j) := by
  induction p generalizing a b with
  | L =>
    simp only [check,decide_eq_true_eq] at h
    exact l.low _ (by unfold val;omega) (rate h.1 h.2.2 j)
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
  | D p ih =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨s,t,f,r⟩,ok⟩:=h
    have v:=ih ok
    have h₀:=same a b (a/27) (b/27) 1 27 0 j (by omega) (by omega)
    simp only [one_mul,add_zero] at h₀
    rw [h₀]
    rw [mul] at v
    exact l.trit _ (rate (e:=0) f r j) v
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
    obtain ⟨⟨u,v,s,t⟩,hp,hq⟩:=h
    have e:=same (a/6) (b/6) a b 6 1 1 j (by omega) (by omega)
    rw [one_mul] at e
    rw [← e]
    apply l.pair _ (odd (by omega) (by omega) j) (pay s t j) (left hp)
    rw [←mul]
    exact right hq

def Solves (g : Price) (goal : (ℕ → Prop) → ℕ → Prop) (A B : ℕ) :=
  ∀ j (P : ℕ → Prop), PowerPairTransfer.Inv P → Grant g P (val A B j) → goal P (val A B j)

def here (P : ℕ → Prop) (m : ℕ) := P m
def either (P : ℕ → Prop) (u : ℕ) := P (27*u) ∨ P (8*u-1)

theorem mainLeaf (p : Tree) (h : check base A B p A B=true) : Solves base here A B :=
  fun _ _ i l => sound p i l h

theorem qLeaf (p : Tree) (h : check nine A B p (27*A) (27*B)=true) :
    Solves nine either A B := by
  intro j P i l
  have t:=sound p i l h
  rw [mul] at t
  exact .inl t

theorem vLeaf (p : Tree) (b₀ : 0<B) (h : check nine A B p (8*A) (8*B-1)=true) :
    Solves nine either A B := by
  intro j P i l
  have t:=sound p i l h
  have e:=same (8*A) (8*B-1) A B 1 8 1 j (by omega) (by omega)
  simp only [one_mul] at e
  apply Or.inr
  rwa [show 8*val A B j-1=val (8*A) (8*B-1) j by omega]

variable {goal : (ℕ → Prop) → ℕ → Prop}

theorem split2 (x : Solves g goal (2*A) B) (y : Solves g goal (2*A) (A+B)) :
    Solves g goal A B := by
  intro j
  obtain ⟨k,h⟩:∃ k, j=2*k ∨ j=2*k+1 := ⟨j/2,by omega⟩
  rcases h with rfl|rfl
  · rw [show val A B (2*k)=val (2*A) B k by unfold val;ring]
    exact x k
  rw [show val A B (2*k+1)=val (2*A) (A+B) k by unfold val;ring]
  exact y k

theorem split3 (x : Solves g goal (3*A) B) (y : Solves g goal (3*A) (A+B))
    (z : Solves g goal (3*A) (2*A+B)) : Solves g goal A B := by
  intro j
  obtain ⟨k,h⟩:∃ k, j=3*k ∨ j=3*k+1 ∨ j=3*k+2 := ⟨j/3,by omega⟩
  rcases h with rfl|rfl|rfl
  · rw [show val A B (3*k)=val (3*A) B k by unfold val;ring]
    exact x k
  · rw [show val A B (3*k+1)=val (3*A) (A+B) k by unfold val;ring]
    exact y k
  rw [show val A B (3*k+2)=val (3*A) (2*A+B) k by unfold val;ring]
  exact z k

#print axioms trit
#print axioms pay
#print axioms rate
#print axioms sound
#print axioms mainLeaf
#print axioms qLeaf
#print axioms vLeaf
#print axioms split2
#print axioms split3
end CollatzConjecture.PowerPairedMix
