import Collatz.Ledger.PowerPairedFiveCompare

/-!
# A sequence of simultaneous join failures

There is one terminal payment beyond the final join. It provides
the last upper input. Every use of a join keeps the original tree.
-/
namespace CollatzConjecture.PowerPairedPropagation
open PowerPairedGaps (Data U Reverse Pinned)
open PowerCofactorJoins (A B left)
open PowerPairedLists (Earlier)
open PowerPairedHeight (odd_three)
open PowerShortWitness (Missing)
open PowerPairedColumn (Exit)
open PowerLeftRay (iterate)
open Row314CriticalTransfer (Inv)
open PowerPairedThird (inv early minfail)
open PowerBoundaryQuartet (halves)
open Row314TowerZero (minus_line zero_line)
open PowerSixShort (turn)
open PowerPairedSlide (half)

set_option maxHeartbeats 2400000
set_option maxRecDepth 22000

variable {s : Data} {P : ℕ → Prop} {q t u v l w a b j i k r x y h z n e X M : ℕ}

open PowerPairedSlide (move triple)
open PowerPairedLists (Apart Off dodge)

def fiveAt (l b i : ℕ) := 8^(l-i)*9^i*b

theorem at_zero (l b : ℕ) : fiveAt l b 0=8^l*b := by simp [fiveAt]

theorem at_step (p : 0<b) (h : i < l) :
    ∃ a, 0<a ∧ fiveAt l b i=8*a ∧ fiveAt l b (i+1)=9*a := by
  refine ⟨8^(l-(i+1))*9^i*b,by positivity,?_,?_⟩
  · unfold fiveAt
    rw [show l-i=l-(i+1)+1 by omega,pow_succ']
    ring
  unfold fiveAt
  ring

theorem at_payment (f : Inv P) (p : 0<b) (a : i ≤ l) :
    P (fiveAt l b i-1) ↔ P (2^(3*l-i)*b-1) := by
  have h:=minus_line f (2*i) (8^(l-i)*b) (by positivity)
  rw [show 3^(2*i)*(8^(l-i)*b)=fiveAt l b i by
        rw [pow_mul];unfold fiveAt;norm_num;ring,
      show 2^(2*i)*(8^(l-i)*b)=2^(3*l-i)*b by
        rw [show (8:ℕ)=2^3 by decide,←pow_mul,←mul_assoc,←pow_add]
        congr 2
        omega] at h
  exact h.symm

theorem at_upper (p : 0<b) (f : Inv P) (a : i ≤ l) :
    P (6*(fiveAt l b i-1)+1) ↔ P (6*(8^l*b)-5) := by
  induction i with
  | zero =>
    have v : 0<8^l*b := by positivity
    rw [at_zero,show 6*(8^l*b-1)+1=6*(8^l*b)-5 by omega]
  | succ i ih =>
    obtain ⟨u,j,v,w⟩:=at_step p (by omega : i < l)
    have c:=ih (by omega)
    rw [v] at c
    rw [w]
    exact (move f j).symm.trans c

structure FiveChain (s : Data) (l b : ℕ) : Prop where
  pos : 0<b
  inputs : ∀ i, i ≤ l → s.P (2^(3*l-i)*b-1)
  bad : ¬s.P (6*(8^l*b)-5)

theorem FiveChain.at_missing (g : FiveChain s l b) (a : i < l) :
    Missing s.P (fiveAt l b i-1) := by
  have f : Inv s.P := inv
  have x := (at_payment f g.pos a.le).mpr (g.inputs i a.le)
  have y := (at_payment f g.pos a).mpr (g.inputs (i+1) a)
  obtain ⟨v,p,c,d⟩:=at_step g.pos a
  refine ⟨by omega,x,fun b₀ => g.bad ((at_upper g.pos f a.le).mp b₀),?_⟩
  rw [c]
  rw [d] at y
  exact (triple f p).mpr y

theorem FiveChain.blocked (g : FiveChain s l b) (a : i < l) :
    ¬Earlier s.m s.w s.u s.c (fiveAt l b i-1) := by
  have f:=g.at_missing a
  exact fun z₀ => f.middle (.join f.odd z₀ f.start f.last)

theorem FiveChain.of_smaller (f : Lowest s t) (d : U s) (p : 0<b)
    (c : b < toll t) (a : 1 ≤ l) (no : ¬s.P (6*(8^l*b)-5)) : FiveChain s l b := by
  refine ⟨p,?_,no⟩
  intro i h
  have r : 2≤2^(3*l-i)*b := (show 2≤2^(3*l-i) by
    simpa using Nat.pow_le_pow_right (by decide : 0<2) (show 1≤3*l-i by omega)).trans
      (Nat.le_mul_of_pos_right _ p)
  by_contra bad
  exact Nat.not_le_of_lt c (f.twos (k:=3*l-i) d (by omega) bad (by omega))

theorem chain_apart (p : 0<a) : Apart (8*a-1) (9*a-1) := by
  intro k
  by_cases e : k=0
  · rw [e,pow_zero,one_mul,one_mul]
    omega
  have low : 3≤3^k := by
    simpa using Nat.pow_le_pow_right (by decide : 0<3) (show 1≤k by omega)
  have x:=Nat.mul_le_mul_right (8*a-1) low
  have y:=Nat.mul_le_mul_right (9*a-1) low
  omega

theorem FiveChain.pair (g : FiveChain s l b) (a : i+1 < l)
    (paid : s.m < fiveAt l b i) :
    s.u+1 ≤ fiveAt l b i ∧ s.c+1 ≤ fiveAt l b (i+1) ∧
      8*fiveAt l b (i+1) = 9*fiveAt l b i := by
  obtain ⟨v,p,c,h⟩:=at_step g.pos (by omega : i < l)
  have x:=g.blocked (by omega : i < l)
  have y:=g.blocked a
  rw [c] at x paid ⊢
  rw [h] at y ⊢
  have u : s.u ≤ 8*v-1 := le_of_not_gt (fun h₀ => x (.inr ⟨by omega,.inl h₀⟩))
  refine ⟨by omega,?_,by omega⟩
  rcases dodge (chain_apart p) s.u with off|off
  · by_contra! low
    exact x (.inr ⟨by omega,.inr ⟨off,by omega⟩⟩)
  by_contra! low
  exact y (.inr ⟨by omega,.inr ⟨off,by omega⟩⟩)

#print axioms at_zero
#print axioms at_step
#print axioms at_payment
#print axioms at_upper
#print axioms FiveChain.at_missing
#print axioms FiveChain.blocked
#print axioms FiveChain.of_smaller
#print axioms chain_apart
#print axioms FiveChain.pair
end CollatzConjecture.PowerPairedPropagation
