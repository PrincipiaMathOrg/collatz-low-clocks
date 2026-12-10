import Collatz.Community.Ledger.OriginalSparseSourcePair
import Collatz.Community.Ledger.OriginalGapTwoIndependentClocks
import Collatz.Community.Ledger.OriginalSparseGapMeetingRealization

/-!
# The original arms have a unique meeting in the entire independent clock square

The first 26 ordinary values on each original arm avoid the final value
modulo 243. This removes any lower bound on the size of the parameter when
transferring the independent-clock result back to the actual physical pair.
-/
namespace CollatzConjecture.OriginalSparseSourceMeetingClocks

open Function
open TriplingProfile214ThickOriginalS (T)
open OriginalPairSparseInheritance (B C coordinates)
open OriginalSinglePairReduction (upper)
open OriginalGapTwoMeetingDescent (physical)
open TowerClockChart (FirstPair)

private theorem head (u : ℕ) :
    T^[26] (B u)=physical u+2 ∧ T^[26] (upper (B u))=physical u := by
  have e := (OriginalSparseSourcePair.original_gap u).1
  simp only [Prod.mk.injEq] at e
  change shortcutStep^[26] (B u)=_ ∧ shortcutStep^[26] (upper (B u))=_
  unfold physical
  omega

private theorem through {i base k : ℕ} (early : i≤26) :
    (256*T^[i] (base+2^26*(243*k)))%243=(256*T^[i] base)%243 := by
  have form : 2^26*(243*k)=2^i*(243*(2^(26-i)*k)) := by
    rw [show 2^26=2^i*2^(26-i) by rw [←pow_add,Nat.add_sub_of_le early]]
    ring
  change (256*shortcutStep^[i] _)%243=_
  rw [form,shortcutIterate_add_pow]
  have rearr (p q : ℕ) : 256*(p+q*(243*(2^(26-i)*k))) =
      256*p+243*(256*q*(2^(26-i)*k)) := by ring
  rw [rearr,Nat.add_mul_mod_self_left]

set_option maxHeartbeats 2000000 in
private theorem constants : ∀ i : Fin 26,
    (256*T^[i.val] 752650655633290)%243≠125 ∧
    (256*T^[i.val] 6773855900699609)%243≠125 := by decide +kernel

private theorem early_residues (u : ℕ) {i : ℕ} (short : i<26) :
    (256*T^[i] (B u))%243≠125 ∧ (256*T^[i] (upper (B u)))%243≠125 := by
  have form := (coordinates u).1
  have lo : B u=752650655633290+2^26*(243*(52488*u)) := by omega
  have hi : upper (B u)=6773855900699609+2^26*(243*(472392*u)) := by unfold upper;omega
  rw [lo,through short.le] 
  rw [←lo,hi,through short.le]
  exact constants ⟨i,short⟩

private theorem carry {x y k l : ℕ} (kl : k≤l) (hit : T^[k] x=T^[k] y) : T^[l] x=T^[l] y := by
  have e : l=l-k+k := by omega
  conv_lhs => rw [e,iterate_add_apply,hit]
  rw [←iterate_add_apply,←e]

/-- The actual physical parent has this first synchronized meeting for
every parameter in the phase, including its least representative. -/
theorem first {g w u : ℕ} (wp : 0<w) (form : physical u+3=2^(g+3)*w)
    (phase : (3^(g+1)*w)%256=147) :
    FirstPair (B u) (upper (B u)) (g+37) (47+81*((3^(g+1)*w)/256)) := by
  have e := head u
  have close := OriginalGapTwoMeetingDescent.first wp form phase
  have sum : g+37=(g+11)+26 := by omega
  refine ⟨by rw [sum,iterate_add_apply,e.1];exact close.upper,
    by rw [sum,iterate_add_apply,e.2];exact close.lower,?_⟩
  intro i before hit
  by_cases short : i≤26
  · have tie := carry short hit
    rw [e.1,e.2] at tie
    omega
  · rw [show i=i-26+26 by omega,iterate_add_apply,iterate_add_apply,e.1,e.2] at hit
    exact close.earlier _ (by omega) hit.symm

/-- No asynchronous first encounter can precede the certified original
meeting, even with different clocks up to and including its clock. -/
theorem square {g w u : ℕ} (deep : 7≤g) (wp : 0<w) (form : physical u+3=2^(g+3)*w)
    (phase : (3^(g+1)*w)%256=147) {i j : ℕ} (li : i≤g+37) (lj : j≤g+37) :
    T^[i] (B u)=T^[j] (upper (B u)) ↔ i=g+37 ∧ j=g+37 := by
  apply OriginalGapTwoMeetingDescent.square_of_avoids (first wp form phase) _ li lj
  let z:=47+81*((3^(g+1)*w)/256)
  have scale := OriginalGapTwoMeetingDescent.target_scale phase
  have color : (256*z)%243=125 := by
    change (256*(47+81*((3^(g+1)*w)/256)))%243=125
    rw [scale,pow_succ]
    rw [show 81*(3^g*3*w)+125=243*(3^g*w)+125 by ring]
    omega
  intro k before
  by_cases short : k<26
  · have miss := early_residues u short
    exact ⟨fun eq => miss.1 ((congrArg (fun t => (256*t)%243) eq).trans color),
      fun eq => miss.2 ((congrArg (fun t => (256*t)%243) eq).trans color)⟩
  · have e := head u
    have miss := OriginalGapTwoMeetingDescent.first_visit deep wp form phase (k-26) (by omega)
    rw [show k=k-26+26 by omega,iterate_add_apply,iterate_add_apply,e.1,e.2]
    exact ⟨miss.2,miss.1⟩

/-- For every prescribed delay, the exact two-clock statement is realized
cofinally with both the original parent and the 15-step child in S. -/
theorem cofinal {h : ℕ} (long : 14≤h) (bound : ℕ) :
    ∃ u>bound, TriplingMersenneSupport.S (B u) ∧ TriplingMersenneSupport.S (C u) ∧
      ∃ z, FirstPair (B u) (upper (B u)) (h+34) z ∧
        ∀ i≤h+34, ∀ j≤h+34,
          T^[i] (B u)=T^[j] (upper (B u)) ↔ i=h+34 ∧ j=h+34 := by
  let g:=h-3
  have width : g+3=h := by dsimp [g];omega
  have exponent : g+1=h-2 := by dsimp [g];omega
  obtain ⟨r,_,w,_,wp,start,p⟩ := OriginalGapTwoMeetingDescent.physical_seed g
  rw [width] at start
  rw [exponent] at p
  obtain ⟨u,large,v,vp,form,phase,_,sB,sC⟩ :=
    OriginalSparseGapMeetingRealization.cofinal long wp start p bound
  change physical u+3=2^h*v at form
  rw [←width] at form
  rw [←exponent] at phase
  have clock : h+34=g+37 := by omega
  rw [clock]
  exact ⟨u,large,sB,sC,_,first vp form phase,
    fun _ il _ jl => square (by dsimp [g];omega) vp form phase il jl⟩

#print axioms first
#print axioms square
#print axioms cofinal
end CollatzConjecture.OriginalSparseSourceMeetingClocks
