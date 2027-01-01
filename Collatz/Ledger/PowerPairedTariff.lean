import Collatz.Ledger.PowerPairedThirdCut

/-!
# Uniform affine proof of a small multiple or the missing middle

A paired failure has two independent parameters, 3s and w. The
certificate gives them as affine functions of the same index. At
each earlier call test the index against w. At each positive leaf
use the ordinary, one-unit, two-unit or ninefold price. The fee 1407
allows all exceptional intercepts of the clearance theorem.
-/
namespace CollatzConjecture.PowerPairedTariff
open PowerPairedHeight (Early)
open PowerPairTransfer (Inv)
open PowerSixBand (First)
open PowerShortTree (val same odd)
open PowerSixShort (turn)
open PowerBoundaryQuartet (halves)
open PowerTritWalk (mul)
open PowerPairedMix (Tree)
open PowerPairedUnit (one_mod two_mod)
open PowerPairedThird (Small bound)
open PowerShortWitness (Missing)
set_option maxHeartbeats 6000000
set_option maxRecDepth 72000

structure Context (P : ℕ → Prop) (m n w : ℕ) : Prop where
  inv : Inv P
  first : First P m
  early : Early P w
  gap : Missing P w
  small : ∃ s, n=3*s ∧ Small m w s

abbrev Fee (a b C D d t v : ℕ) :=
  d*a ≤ v*C ∧ d*b+t < v*D

abbrev Approved (A B C D a b : ℕ) :=
  0<b ∧ (Fee a b C D 2048 1407 81 ∨
    (a=C ∧ b=D) ∨ (a=3*C ∧ b=3*D) ∨
    (2*a=A ∧ 2*b+1=B) ∨ (a=3*A ∧ b=3*B ∧ A%8=0 ∧ B%8=7) ∨
    (a%3=0 ∧ b%3=1 ∧ Fee a b C D 1024 383 81) ∨
    (a%3=0 ∧ b%3=2 ∧ Fee a b C D 4096 2173 243) ∨
    (a%72=0 ∧ b%72=45 ∧ Fee a b C D 2048 12663 729 ∧ a≤26*C ∧ b≤26*D))

variable {P : ℕ → Prop} {A B C D a b j m w n d t v : ℕ}

theorem fee (p : Fee a b C D d t v) (j : ℕ) :
    d*val a b j+t < v*val C D j := by
  have g:=Nat.mul_le_mul_right j p.1
  have e:=p.2
  rw [mul_assoc,mul_assoc] at g
  unfold val
  rw [mul_add,mul_add v]
  omega

theorem trit {k : ℕ} (p : a%d=0) (q : b%d=k) (j : ℕ) : val a b j%d=k := by
  rw [← q]
  unfold val
  rw [Nat.add_mod,Nat.mul_mod,p]
  simp

theorem credit (ctx : Context P m (val A B j) (val C D j)) (p : Approved A B C D a b) :
    P (val a b j) := by
  have i:=ctx.inv
  have f:=ctx.first
  have e:=ctx.early
  have g:=ctx.gap
  have l : 81*val C D j ≤ 2048*m+1407 := by
    have s:=bound i f e g
    unfold PowerPairedClearance.Bound at s
    omega
  obtain ⟨s,z,o,t₀,t₁⟩:=ctx.small
  obtain ⟨pos,p⟩:=p
  rcases p with p|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨p,q⟩|⟨rfl,rfl,p,q⟩|⟨p,q,r⟩|⟨p,q,r⟩|⟨p,q,r,x,y⟩
  · have c:=fee p j
    exact f.earlier _ (by unfold val;omega) (by omega)
  · exact g.start
  · rw [mul];exact g.last
  · have eq:=same a b A B 2 1 1 j (by omega) (by omega)
    rw [one_mul,z] at eq
    rw [show val a b j=(3*s-1)/2 by omega]
    exact Small.halfpaid ⟨o,t₀,t₁⟩ i f e
  · have h:=trit p q j
    rw [mul,z,show 3*(3*s)=9*s by omega]
    exact Small.last ⟨o,t₀,t₁⟩ i f e (by omega)
  · have c:=fee r j
    exact one_mod i f e (trit p q j) (by unfold PowerPairedUnit.edge;omega)
  · have c:=fee r j
    have h:=(PowerTriplingBand.at_first i f).bits
    exact two_mod i f (trit p q j) (by unfold PowerPairedUnit.next;omega)
  have c:=fee r j
  have h:=trit p q j
  have h₁ : val a b j≤26*val C D j := PowerPairedMix.rate (e:=0) x (by omega) j
  obtain ⟨u,k⟩ : ∃ u, val a b j=9*u := ⟨val a b j/9,by omega⟩
  rw [k]
  exact Small.last ⟨by omega,by omega,by omega⟩ i f e (by omega)

def check (A B C D : ℕ) : Tree → ℕ → ℕ → Bool
  | .L,a,b => decide (Approved A B C D a b)
  | .E p,a,b => check A B C D p (2*a) (2*b)
  | .H p,a,b => decide (a%2=0 ∧ b%2=0) && check A B C D p (a/2) (b/2)
  | .O p,a,b => decide (a%2=0 ∧ b%2=1) && check A B C D p (3*a/2) ((3*b+1)/2)
  | .I p,a,b => decide (a%3=0 ∧ b%3=2) && check A B C D p (2*a/3) ((2*b-1)/3)
  | .D _,_,_ => false
  | .F p q,a,b =>
    decide (a%2=0 ∧ b%2=1) &&
      (check A B C D p (a/2) (b/2) && check A B C D q (2*a) (2*b+1))
  | .J p q,a,b =>
    decide (a%12=0 ∧ b%12=7 ∧ a/6 ≤ C ∧ b/6 < D) &&
      (check A B C D p (a/6) (b/6) && check A B C D q (3*(a/6)) (3*(b/6)))


theorem sound (p : Tree) (ctx : Context P m (val A B j) (val C D j))
    (h : check A B C D p a b=true) : P (val a b j) := by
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
    obtain ⟨⟨u,v,g,d⟩,hp,hq⟩:=h
    have e:=same (a/6) (b/6) a b 6 1 1 j (by omega) (by omega)
    rw [one_mul] at e
    rw [← e]
    have lt : val (a/6) (b/6) j < val C D j :=
      Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right j g) d
    apply ctx.early _ (odd (by omega) (by omega) j) lt (left hp)
    rw [←mul]
    exact right hq


inductive Target where
  | M | U | W

def root (r : Target) (p : Tree) (A B C D : ℕ) := match r with
  | .M => check A B C D p A B
  | .U => check A B C D p (2*A) (2*B+1)
  | .W => check A B C D p (6*C) (6*D+1)

def Solves (A B C D : ℕ) :=
  ∀ j (P : ℕ → Prop) m, Context P m (val A B j) (val C D j) → P (val A B j)

theorem leaf (r : Target) (p : Tree) (h : root r p A B C D=true) : Solves A B C D := by
  intro j P m ctx
  cases r with
  | M => exact sound p ctx h
  | W =>
    have a:=sound p ctx (a:=6*C) (b:=6*D+1) h
    rw [show val (6*C) (6*D+1) j=6*val C D j+1 by unfold val;ring] at a
    exact (ctx.gap.middle a).elim
  | U =>
    have a:=sound p ctx (a:=2*A) (b:=2*B+1) h
    rw [show val (2*A) (2*B+1) j=2*val A B j+1 by unfold val;ring] at a
    obtain ⟨s,z,q⟩:=ctx.small
    have o:=q.odd
    rcases PowerSixTriple.triple ctx.inv (m:=val A B j) (by omega) with h|h
    · apply h.mpr
      rw [show val A B j/2=(3*s-1)/2 by omega]
      exact q.halfpaid ctx.inv ctx.first ctx.early
    exact h.mpr a

theorem split2 (x : Solves (2*A) B (2*C) D) (y : Solves (2*A) (A+B) (2*C) (C+D)) : Solves A B C D := by
  intro j
  obtain ⟨k,h⟩:∃ k, j=2*k ∨ j=2*k+1 := ⟨j/2,by omega⟩
  rcases h with rfl|rfl
  · rw [show val A B (2*k)=val (2*A) B k by unfold val;ring,
      show val C D (2*k)=val (2*C) D k by unfold val;ring]
    exact x k
  rw [show val A B (2*k+1)=val (2*A) (A+B) k by unfold val;ring,
      show val C D (2*k+1)=val (2*C) (C+D) k by unfold val;ring]
  exact y k

theorem split3 (x : Solves (3*A) B (3*C) D) (y : Solves (3*A) (A+B) (3*C) (C+D))
    (z : Solves (3*A) (2*A+B) (3*C) (2*C+D)) : Solves A B C D := by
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

#print axioms fee
#print axioms trit
#print axioms credit
#print axioms sound
#print axioms leaf
#print axioms split2
#print axioms split3
end CollatzConjecture.PowerPairedTariff
