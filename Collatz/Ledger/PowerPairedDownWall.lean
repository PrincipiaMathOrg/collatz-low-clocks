import Collatz.Ledger.PowerPairedGapSite

/-!
# A bound for the downward implication at a large second call

At a retained S46 site with m ≤ 3w, supposing m ≤ z makes a downward
implication available below m. Together with the two unit bounds and
the joins strictly below 57m/2 this contradicts minimality. Each
affine proof is checked on its full progression, including j = 0.
-/
namespace CollatzConjecture.PowerPairedDownWall
open PowerPairTransfer (Inv)
open PowerSixBand (First)
open PowerShortTree (val same odd)
open PowerSixShort (turn)
open PowerBoundaryQuartet (halves)
open PowerTritWalk (mul)
open PowerPairedGaps (Data U)
open PowerPairedUnit (one_mod two_mod large_seed)
set_option maxHeartbeats 6500000
set_option maxRecDepth 64000

structure Grant (P : ℕ → Prop) (m : ℕ) : Prop where
  one : ∀ n, n%3=1 → n ≤ 2*m → P n
  two : ∀ n, n%3=2 → 2*n ≤ 3*m → P n
  down : ∀ v, v%2=1 → v < m → P (27*v) → P (9*v)
  pair : ∀ r, r%2=1 → m≤r → 2*r<57*m → P r → P (3*r) → P (6*r+1)

inductive Tree where
  | L
  | E (p : Tree)
  | H (p : Tree)
  | O (p : Tree)
  | I (p : Tree)
  | D (p : Tree)
  | F (l r : Tree)
  | J (l r : Tree)
  | N
  | T

def check (A B : ℕ) : Tree → ℕ → ℕ → Bool
  | .L,a,b => decide (a ≤ A ∧ 0<b ∧ b<B)
  | .E p,a,b => check A B p (2*a) (2*b)
  | .H p,a,b => decide (a%2=0 ∧ b%2=0) && check A B p (a/2) (b/2)
  | .O p,a,b => decide (a%2=0 ∧ b%2=1) && check A B p (3*a/2) ((3*b+1)/2)
  | .I p,a,b => decide (a%3=0 ∧ b%3=2) && check A B p (2*a/3) ((2*b-1)/3)
  | .N,a,b => decide (a%3=0 ∧ b%3=1 ∧ a≤2*A ∧ b≤2*B)
  | .T,a,b => decide (a%3=0 ∧ b%3=2 ∧ 2*a≤3*A ∧ 2*b≤3*B)
  | .D p,a,b =>
    decide (a%18=0 ∧ b%18=9 ∧ a/9≤A ∧ b/9<B) && check A B p (3*a) (3*b)
  | .F p q,a,b =>
    decide (a%2=0 ∧ b%2=1) &&
      (check A B p (a/2) (b/2) && check A B q (2*a) (2*b+1))
  | .J p q,a,b =>
    decide (a%12=0 ∧ b%12=7 ∧ A ≤ a/6 ∧ B ≤ b/6 ∧ 2*(a/6) ≤ 57*A ∧ 2*(b/6) < 57*B) &&
      (check A B p (a/6) (b/6) && check A B q (3*(a/6)) (3*(b/6)))

variable {P : ℕ → Prop} {A B a b j : ℕ}

theorem sound (p : Tree) (i : Inv P) (f : First P (val A B j))
    (l : Grant P (val A B j)) (h : check A B p a b=true) :
    P (val a b j) := by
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
  | N =>
    simp only [check,decide_eq_true_eq] at h
    apply l.one
    · unfold val
      rw [Nat.add_mod,Nat.mul_mod,h.1,h.2.1]
      simp
    exact PowerPairedMix.rate (e:=0) h.2.2.1 h.2.2.2 j
  | T =>
    simp only [check,decide_eq_true_eq] at h
    apply l.two
    · unfold val
      rw [Nat.add_mod,Nat.mul_mod,h.1,h.2.1]
      simp
    exact PowerPairedMix.pay (e:=0) h.2.2.1 h.2.2.2 j
  | D p ih =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨u,v,s,t⟩,hp⟩:=h
    have e:=same a b (a/9) (b/9) 1 9 0 j (by omega) (by omega)
    simp only [one_mul,add_zero] at e
    rw [e]
    apply l.down _ (odd (by omega) (by omega) j)
      (Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right j s) t)
    have pay:=ih hp
    rw [mul,e,←mul_assoc] at pay
    exact pay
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
    obtain ⟨⟨u,v,c,d,s,t⟩,hp,hq⟩:=h
    have e:=same (a/6) (b/6) a b 6 1 1 j (by omega) (by omega)
    rw [one_mul] at e
    rw [← e]
    have a₀ : val A B j ≤ val (a/6) (b/6) j :=
      Nat.add_le_add (Nat.mul_le_mul_right j c) d
    have b₀ : 2*val (a/6) (b/6) j+1 ≤ 57*val A B j :=
      PowerPairedMix.pay (e:=1) s t j
    apply l.pair _ (odd (by omega) (by omega) j) a₀ b₀ (left hp)
    rw [←mul]
    exact right hq

def Solves (A B : ℕ) :=
  ∀ j (P : ℕ → Prop), PowerPairTransfer.Inv P → First P (val A B j) →
    Grant P (val A B j) → False

theorem leaf (p : Tree) (h : check A B p A B=true) : Solves A B :=
  fun _ _ i f l => f.missing (sound p i f l h)

theorem high (p : Tree) (h : check A B p (2*A) (2*B+1)=true) : Solves A B := by
  intro j P i f l
  apply PowerSixTriple.double_bad i f
  rw [show 2*val A B j+1=val (2*A) (2*B+1) j by unfold val;ring]
  exact sound p i f l h

theorem split2 (x : Solves (2*A) B) (y : Solves (2*A) (A+B)) : Solves A B := by
  intro j
  obtain ⟨k,h⟩:∃ k, j=2*k ∨ j=2*k+1 := ⟨j/2,by omega⟩
  rcases h with rfl|rfl
  · rw [show val A B (2*k)=val (2*A) B k by unfold val;ring]
    exact x k
  rw [show val A B (2*k+1)=val (2*A) (A+B) k by unfold val;ring]
  exact y k

theorem split3 (x : Solves (3*A) B) (y : Solves (3*A) (A+B))
    (z : Solves (3*A) (2*A+B)) : Solves A B := by
  intro j
  obtain ⟨k,h⟩:∃ k, j=3*k ∨ j=3*k+1 ∨ j=3*k+2 := ⟨j/3,by omega⟩
  rcases h with rfl|rfl|rfl
  · rw [show val A B (3*k)=val (3*A) B k by unfold val;ring]
    exact x k
  · rw [show val A B (3*k+1)=val (3*A) (A+B) k by unfold val;ring]
    exact y k
  rw [show val A B (3*k+2)=val (3*A) (2*A+B) k by unfold val;ring]
  exact z k

theorem wall (root : Solves 48 15) {s : Data} (d : U s)
    (w : s.m≤3*s.w) (p : 57*s.m≤2*s.u) : s.z<s.m := by
  by_contra! b
  have i:=d.frame.inv
  have f:=d.frame.first
  have early : PowerPairedHeight.Early s.P s.w := PowerPairedThird.early
  have good : PowerShortWitness.Missing s.P s.w :=
    ⟨d.prices.odd, .start (.inl rfl),
     d.bad (.inr (.inr ⟨s.w,.inl rfl,rfl⟩)), .last (.inl rfl)⟩
  have seed:=large_seed i f early good w
  have g : Grant s.P s.m := by
    constructor
    · intro n u l
      exact one_mod i f early u (by unfold PowerPairedUnit.edge;omega)
    · intro n u l
      exact two_mod i f u (by unfold PowerPairedUnit.next;omega)
    · intro v o h a
      exact .walk a (.base (.down o (by omega) .seed))
    intro r o l h a c
    exact .join o (.inr ⟨l,.inl (by omega)⟩) a c
  obtain ⟨j,e⟩ : ∃ j, val 48 15 j = s.m := ⟨s.m/48,by unfold val;omega⟩
  have h:=root j s.P
  rw [e] at h
  exact h i f g

#print axioms sound
#print axioms wall
end CollatzConjecture.PowerPairedDownWall
