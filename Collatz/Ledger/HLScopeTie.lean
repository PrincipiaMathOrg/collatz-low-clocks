import Collatz.Ledger.HLScopeTieBound

/-!
# A tied minimum forces finite reciprocal cost strictly over eleven thirds

The pair at the minimum price is allowed to contain nonunits. A
hypothetical small tie propagates forward two steps to another tie
with a smaller admissible correction, leading to a contradiction.
-/

namespace CollatzConjecture.HLScopeTie

open HLPhaseBudget Function Erdos1135.Tao
open HLRestartTies (Tied)

variable {a i s t x y e : ℕ} {n d : Seq} {b : ℤ} {A : ℝ}

def Pair (a : ℕ) (b : ℤ) (n : Seq) (i s : ℕ) :=
  ∃ x y, x < y ∧ OddAt a b n i x s ∧ OddAt a b n i y s

theorem Pair.need (h : Pair a b n i s) (r : Row a b n d) (v : Cap n i A) :
    8 < 2^s*A := by
  obtain ⟨x,y,l,p,q⟩ := h
  have w : (x:ℝ)+2 ≤ y := by
    have := Nat.odd_iff.mp p.1
    have := Nat.odd_iff.mp q.1
    exact_mod_cast (show x+2 ≤ y by omega)
  have m : (2:ℝ) ≤ 2^syracuseExponent y := by
    simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
      (show 1 ≤ syracuseExponent y from syracuseExponent_pos_of_odd q.1)
  linarith only [w,m,separation r v p q]

theorem small (r : Row a b n d) (v : Cap n i A) (l : A ≤ 10)
    (p : OddAt a b n i x 0) (q : OddAt a b n i y 0) (lt : x < y) :
    y=x+2 ∧ syracuseExponent x=2 ∧ syracuseExponent y=1 := by
  have w : (x:ℝ)+2 ≤ y := by
    have := Nat.odd_iff.mp p.1
    have := Nat.odd_iff.mp q.1
    exact_mod_cast (show x+2 ≤ y by omega)
  have z := separation r v p q
  rw [pow_zero,one_mul] at z
  have d : syracuseExponent y=1 := by
    by_contra! bad
    have h : 2 ≤ syracuseExponent y := by have := syracuseExponent_pos_of_odd q.1; omega
    have m := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) h
    norm_num at m
    linarith only [z,w,l,m]
  rw [d,pow_one] at z
  have a : (y:ℝ) < x+3 := by linarith only [z,l]
  have b : y < x+3 := by exact_mod_cast a
  have c : x+2 ≤ y := by exact_mod_cast w
  have g := two_pow_syracuseExponent_mul_syracuse x
  have h := two_pow_syracuseExponent_mul_syracuse y
  rw [d,pow_one] at h
  refine ⟨by omega,?_,d⟩
  have j := p.binary r
  have k := syracuseExponent_pos_of_odd p.1
  by_contra! a'
  rw [show syracuseExponent x=1 by omega,pow_one] at g
  have := Nat.odd_iff.mp (syracuse_odd x)
  have := Nat.odd_iff.mp (syracuse_odd y)
  omega

theorem bound_steps (r : Row a b n d) (v : Cap n i A) (l : A ≤ 10)
    (h : 2 ≤ d i) :
    d i+d (i+1) ≤ 4 ∧
    (d i+d (i+1)=4 → Cap n (i+2) (31/8)) ∧
    (d i+d (i+1)=3 → Cap n (i+2) (9*A/8-5/2)) := by
  have g := (v.next r).next r
  have q := g.floor r
  have a := r.three i
  have b := r.three (i+1)
  have u := r.pos (i+1)
  have m : d i=2 ∨ d i=3 := by omega
  have t : d (i+1)=1 ∨ d (i+1)=2 ∨ d (i+1)=3 := by omega
  rcases m with m|m <;> rcases t with t|t|t <;> rw [m,t] at q g ⊢ <;> norm_num at q ⊢
  · exact g.mono (by linarith)
  · exact g.mono (by linarith)
  · linarith
  · exact g.mono (by linarith)
  · linarith
  · linarith

theorem advance (h : Pair a b n i 0) (r : Row a b n d) (v : Cap n i A) (l : A ≤ 10) :
    Pair a b n (i+2) 0 ∧ Cap n (i+2) (9*A/8-5/2) := by
  obtain ⟨x,y,lt,p,q⟩ := h
  obtain ⟨xy,ex,ey⟩ := small r v l p q lt
  have hi : 2 ≤ d i := by have := p.allow r; omega
  obtain ⟨le,f,g⟩ := bound_steps r v l hi
  let X := syracuse x
  let Y := syracuse y
  have wx : 2^2*X=3*x+1 := by simpa [X,ex] using two_pow_syracuseExponent_mul_syracuse x
  have wy : 2^1*Y=3*y+1 := by simpa [Y,ey] using two_pow_syracuseExponent_mul_syracuse y
  have p' := p.move r (e:=2) (t:=d i-2) (y:=X) (syracuse_odd x) wx (by omega)
  have q' := q.move r (e:=1) (t:=d i-1) (y:=Y) (syracuse_odd y) wy (by omega)
  norm_num at wx wy
  have eq : Y=2*X+3 := by omega
  have x1 : syracuseExponent X=1 := by
    have e := p'.allow r
    have h := syracuseExponent_pos_of_odd p'.1.odd
    by_contra! bad
    have c := two_pow_syracuseExponent_mul_syracuse X
    have m := two_pow_syracuseExponent_mul_syracuse Y
    rw [show syracuseExponent X=2 by omega] at c
    have y3 : syracuseExponent Y ≤ 3 := by have := q'.allow r; omega
    have := Nat.odd_iff.mp (syracuse_odd X)
    have := Nat.odd_iff.mp (syracuse_odd Y)
    interval_cases syracuseExponent Y <;> norm_num at c m <;> omega
  let z := syracuse X
  have c : 2^1*z=3*X+1 := by simpa [z,x1] using two_pow_syracuseExponent_mul_syracuse X
  have m : 2^2*(z+2)=3*Y+1 := by norm_num at c ⊢; omega
  have o : Odd (z+2) := by
    have : Odd z := syracuse_odd X
    rw [Nat.odd_iff] at *
    omega
  let t := d i+d (i+1)-3
  have z0 := p'.move r (e:=1) (t:=t) (y:=z) (syracuse_odd X) c (by
    unfold t
    have := r.pos (i+1)
    omega)
  have z1 := q'.move r (e:=2) (t:=t) o m (by
    unfold t
    have := r.pos (i+1)
    omega)
  have pair : Pair a b n (i+2) t :=
    ⟨z,z+2,by omega,oddAt z0,oddAt z1⟩
  have w : d i+d (i+1)=3 := by
    have := r.pos (i+1)
    by_contra! bad
    have k := pair.need r (f (by omega))
    rw [show t=1 by unfold t; omega] at k
    norm_num at k
  rw [show t=0 by unfold t; omega] at pair
  exact ⟨pair,g w⟩

theorem single (r : Row a b n d) (v : Cap n i 10) : ¬ Pair a b n i 0 := by
  intro h
  obtain ⟨p,g⟩ := advance h r v le_rfl
  obtain ⟨q,f⟩ := advance p r g (by norm_num)
  have k := q.need r f
  norm_num at k

theorem unique (r : Row a b n d) (v : Cap n i 10) (p : OddAt a b n i x 0) :
    x=n i := by
  have g := oddAt (r.arrival i)
  rcases lt_trichotomy x (n i) with l|l|l
  · exact (single r v ⟨_,_,l,p,g⟩).elim
  · exact l
  exact (single r v ⟨_,_,l,g,p⟩).elim

theorem no_tie (r : Row a b n d) (v : Cap n i 10) : ¬ Tied a b n i := by
  rintro ⟨x,o,h,z⟩
  have p : OddAt a b n i x 0 := ⟨o,by simpa using h⟩
  exact z (by rw [unique r v p])

theorem cost_of_tie (r : Row a b n d) (h : Tied a b n i) :
    ∃ k, 11/3 < cost n i k := by
  by_contra! bad
  exact no_tie r (fun k => by linarith [bad k]) h

theorem often (r : Row a 0 n d) (o : Odd a) (u : ¬3 ∣ a)
    (big : ∀ m, ∃ j, m ≤ j ∧ 4 < syracuseExponent (syracuse^[j] a))
    (t : ℕ) : ∃ i ≥ t, ∃ k, 11/3 < cost n i k := by
  obtain ⟨i,p,h⟩ := HLRestartTies.often r o u big t
  exact ⟨i,p,cost_of_tie r h⟩

theorem eventually (r : Row a b n d) (p : Point a (b+i) y)
    (h : ∀ j ≥ i, ∀ k, cost n j k ≤ 11/3) :
    ∃ k, ∀ j ≥ k, syracuseExponent (syracuse^[j] y) ≤ 4 :=
  HLRestartTies.eventually r p (fun j l => no_tie r (fun k => by linarith [h j l k]))

#print axioms Pair.need
#print axioms small
#print axioms advance
#print axioms single
#print axioms unique
#print axioms cost_of_tie
#print axioms often
#print axioms eventually

end CollatzConjecture.HLScopeTie
