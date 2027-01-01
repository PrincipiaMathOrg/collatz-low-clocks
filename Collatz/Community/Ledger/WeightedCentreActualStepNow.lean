import Collatz.Community.Ledger.WeightedCentreResidualNow
import Collatz.Community.Ledger.WeightedCentreSteeringCoreNow

namespace CollatzConjecture.WeightedCentreActualStepNow
open WeightedCentreResidualNow WeightedCentreSteeringCoreNow
set_option maxHeartbeats 4000000

def gap (A b : ℕ) : ℤ := (b:ℤ)-(A:ℤ)

theorem factor_up (A b : ℕ) :
    (3:ℤ)^b=3^(min A b)*up (gap A b) := by
  unfold gap up
  have h : ((b:ℤ)-(A:ℤ)).toNat=b-A := by omega
  rw [h,←pow_add]
  congr 1
  omega

theorem factor_down (A b : ℕ) :
    (3:ℤ)^A=3^(min A b)*down (gap A b) := by
  unfold gap down up
  have h : (-((b:ℤ)-(A:ℤ))).toNat=A-b := by omega
  rw [h,←pow_add]
  congr 1
  omega

/-- Cancel the common factor of the weighted recurrence, accounting
exactly for whether the minimum of the two exponents increases. -/
theorem step_from_cleared (A b : ℕ) (l u : Bool) (D D' : ℤ)
    (h : (3:ℤ)^(min (A+(if l then 1 else 0)) (b+(if u then 1 else 0)))*D' =
       2*((3:ℤ)^(min A b)*D) - (if l then 0 else (3:ℤ)^A) +
         (if u then 0 else (3:ℤ)^b)) :
    step ⟨gap A b,D⟩
      ⟨gap (A+(if l then 1 else 0)) (b+(if u then 1 else 0)),D'⟩ := by
  let M := min A b
  let g := gap A b
  have hC : (3:ℤ)^M≠0 := by positivity
  have hu := factor_up A b
  have hd := factor_down A b
  change (3:ℤ)^b=3^M*up g at hu
  change (3:ℤ)^A=3^M*down g at hd
  cases l <;> cases u
  · simp only [Bool.false_eq_true,if_false, Nat.add_zero] at h ⊢
    rw [hu,hd] at h
    change (3:ℤ)^M*D'=2*(3^M*D)-3^M*down g+3^M*up g at h
    left
    refine ⟨rfl,?_⟩
    change D'=2*D+up g-down g
    apply mul_left_cancel₀ hC
    nlinarith only [h]
  · simp only [Bool.false_eq_true,if_false,if_true,Nat.add_zero] at h ⊢
    have hg : gap A (b+1)=g+1 := by simp only [g,gap,Nat.cast_add,Nat.cast_one]; ring
    have hm : min A (b+1)=M+(if g<0 then 1 else 0) := by
      unfold M g gap
      split <;> omega
    rw [hm,hd,pow_add] at h
    have hp : (3:ℤ)^(if g<0 then 1 else 0)=(if g<0 then 3 else 1) := by split <;> simp
    rw [hp] at h
    right; left
    refine ⟨hg,?_⟩
    change (if g<0 then 3 else 1)*D'=2*D-down g
    apply mul_left_cancel₀ hC
    nlinarith only [h]
  · simp only [Bool.false_eq_true,if_false,if_true,Nat.add_zero] at h ⊢
    have hg : gap (A+1) b=g-1 := by simp only [g,gap,Nat.cast_add,Nat.cast_one]; ring
    have hm : min (A+1) b=M+(if 0<g then 1 else 0) := by
      unfold M g gap
      split <;> omega
    rw [hm,hu,pow_add] at h
    have hp : (3:ℤ)^(if 0<g then 1 else 0)=(if 0<g then 3 else 1) := by split <;> simp
    rw [hp] at h
    right; right; left
    refine ⟨hg,?_⟩
    change (if 0<g then 3 else 1)*D'=2*D+up g
    apply mul_left_cancel₀ hC
    nlinarith only [h]
  · simp only [if_true] at h ⊢
    have hg : gap (A+1) (b+1)=g := by simp only [g,gap,Nat.cast_add,Nat.cast_one]; ring
    have hm : min (A+1) (b+1)=M+1 := by unfold M; omega
    rw [hm,pow_succ] at h
    right; right; right
    refine ⟨hg,?_⟩
    change 3*D'=2*D
    apply mul_left_cancel₀ hC
    nlinarith only [h]

/-- Conversely each abstract edge is one of the four cleared
paired-bit recurrences. This permits extracting actual words from
a finite integer-state walk. -/
theorem cleared_of_step (A b : ℕ) (D : ℤ) (t : State)
    (h : step ⟨gap A b,D⟩ t) :
    ∃ l u : Bool,
      t.g=gap (A+(if l then 1 else 0)) (b+(if u then 1 else 0)) ∧
      (3:ℤ)^(min (A+(if l then 1 else 0)) (b+(if u then 1 else 0)))*t.d =
        2*((3:ℤ)^(min A b)*D) - (if l then 0 else (3:ℤ)^A) +
          (if u then 0 else (3:ℤ)^b) := by
  let M := min A b
  let g := gap A b
  have hu := factor_up A b
  have hd := factor_down A b
  change (3:ℤ)^b=3^M*up g at hu
  change (3:ℤ)^A=3^M*down g at hd
  rcases h with he|he|he|he
  · refine ⟨false,false,?_,?_⟩
    · simpa only [Bool.false_eq_true,if_false,Nat.add_zero] using he.1
    · simp only [Bool.false_eq_true,if_false,Nat.add_zero]
      rw [hu,hd]
      change (3:ℤ)^M*t.d=2*(3^M*D)-3^M*down g+3^M*up g
      have e : t.d=2*D+up g-down g := he.2
      rw [e]
      ring
  · refine ⟨false,true,?_,?_⟩
    · have hg : gap A (b+1)=g+1 := by simp only [g,gap,Nat.cast_add,Nat.cast_one]; ring
      simp only [Bool.false_eq_true,if_false,if_true,Nat.add_zero]
      exact he.1.trans hg.symm
    · simp only [Bool.false_eq_true,if_false,if_true,Nat.add_zero]
      have hm : min A (b+1)=M+(if g<0 then 1 else 0) := by
        unfold M g gap
        split <;> omega
      rw [hm,hd,pow_add]
      have hp : (3:ℤ)^(if g<0 then 1 else 0)=(if g<0 then 3 else 1) := by split <;> simp
      rw [hp]
      have e : (if g<0 then 3 else 1)*t.d=2*D-down g := he.2
      change (3:ℤ)^M*(if g<0 then 3 else 1)*t.d=2*(3^M*D)-3^M*down g+0
      rw [mul_assoc,e]
      ring
  · refine ⟨true,false,?_,?_⟩
    · have hg : gap (A+1) b=g-1 := by simp only [g,gap,Nat.cast_add,Nat.cast_one]; ring
      simp only [Bool.false_eq_true,if_false,if_true,Nat.add_zero]
      exact he.1.trans hg.symm
    · simp only [Bool.false_eq_true,if_false,if_true,Nat.add_zero]
      have hm : min (A+1) b=M+(if 0<g then 1 else 0) := by
        unfold M g gap
        split <;> omega
      rw [hm,hu,pow_add]
      have hp : (3:ℤ)^(if 0<g then 1 else 0)=(if 0<g then 3 else 1) := by split <;> simp
      rw [hp]
      have e : (if 0<g then 3 else 1)*t.d=2*D+up g := he.2
      change (3:ℤ)^M*(if 0<g then 3 else 1)*t.d=2*(3^M*D)-0+3^M*up g
      rw [mul_assoc,e]
      ring
  · refine ⟨true,true,?_,?_⟩
    · have hg : gap (A+1) (b+1)=g := by simp only [g,gap,Nat.cast_add,Nat.cast_one]; ring
      simpa only [if_true,hg] using he.1
    · simp only [if_true]
      have hm : min (A+1) (b+1)=M+1 := by unfold M;omega
      rw [hm,pow_succ]
      have e : 3*t.d=2*D := he.2
      change (3:ℤ)^M*3*t.d=2*(3^M*D)-0+0
      rw [mul_assoc,e]
      ring

def wordState (L U : List Bool) (D : ℤ) : State :=
  ⟨gap (L.count true+2) (U.count true),D⟩

/-- This ties the abstract signed-state graph to real pairs of word
centres with the exact integer factors, rather than independent
parity assumptions. -/
theorem actual_step (L U : List Bool) (l u : Bool) (D D' : ℤ)
    (hlen : L.length=U.length)
    (hD : raw L U = (3:ℤ)^(min (L.count true+2) (U.count true))*D)
    (hD' : raw (l::L) (u::U) =
      (3:ℤ)^(min ((l::L).count true+2) ((u::U).count true))*D') :
    step (wordState L U D) (wordState (l::L) (u::U) D') := by
  have h := normalized_prepend L U l u D D' hlen hD hD'
  have hL : (l::L).count true+2=L.count true+2+(if l then 1 else 0) := by
    cases l <;> simp <;> omega
  have hU : (u::U).count true=U.count true+(if u then 1 else 0) := by
    cases u <;> simp
  rw [hL,hU] at h
  unfold wordState
  rw [hL,hU]
  exact step_from_cleared _ _ l u D D' h

#print axioms step_from_cleared
#print axioms cleared_of_step
#print axioms actual_step
end CollatzConjecture.WeightedCentreActualStepNow
