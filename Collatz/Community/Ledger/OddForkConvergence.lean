import Collatz.Community.Ledger.OddForkFour
import Collatz.Community.Ledger.AdjacentPairTransport

/- Strengthen the fourteen finite examples in OddForkFour.illustration to
   unconditional convergence, in ordinary Collatz clocks. Use the odd-run
   transport from @svenullrich. The finite tail calculation is direct
   kernel reduction, with no stored trajectory or external convergence input. -/
namespace CollatzConjecture.OddForkConvergence
open Function OddForkFour
set_option autoImplicit false

private theorem rise {a m n : ℕ} (hn : n+1=2^a*m) :
    collatzStep^[2*a] n+1=3^a*m := by
  induction a generalizing n m with
  | zero => simpa using hn
  | succ a ih =>
    obtain ⟨p,hp,_,_⟩ := AdjacentPairTransport.transport hn
    have ho : ¬Even n := by
      rw [Nat.even_iff]
      rw [pow_succ,mul_right_comm] at hn
      omega
    have he : 3*n+1=2^1*p := by
      rw [pow_succ,mul_right_comm] at hn
      rw [mul_left_comm] at hp
      omega
    rw [show 2*(a+1)=2*a+2 by ring,iterate_add_apply,
      iterate_collatzStep_of_odd_affine (k:=1) ho he,ih hp,pow_succ,mul_assoc]

def crest (t : ℕ) := 3^45*(2030450+3^14*t)-1

theorem odd_prefix (t : ℕ) : collatzStep^[90] (long t) = crest t := by
  have he : long t+1=2^45*(2030450+3^14*t) := by unfold long; ring
  unfold crest
  rw [← rise he,Nat.add_sub_cancel]

set_option maxRecDepth 30000
set_option maxHeartbeats 10000000

/-- By ordinary step 943 every one of the fourteen is in the trivial cycle. -/
theorem at_cycle (t : ℕ) (ht : t<14) :
    collatzStep^[943] (long t) = 1 ∨ collatzStep^[943] (long t) = 2 ∨
    collatzStep^[943] (long t) = 4 := by
  have h : ∀ i : Fin 14, collatzStep^[853] (crest i) = 1 ∨
      collatzStep^[853] (crest i) = 2 ∨ collatzStep^[853] (crest i) = 4 := by decide
  rw [show 943=853+90 by decide,iterate_add_apply,odd_prefix]
  exact h ⟨t,ht⟩

theorem reaches_by (t : ℕ) (hu : long t < 2^71) :
    ∃ j ≤ 945, collatzStep^[j] (long t)=1 := by
  have ht := (illustration t).1.mp hu
  rcases at_cycle t ht with h|h|h
  · exact ⟨943,by decide,h⟩
  · refine ⟨944,by decide,?_⟩
    rw [show 944=Nat.succ 943 by decide,iterate_succ_apply',h,collatzStep_two]
  · refine ⟨945,by decide,?_⟩
    rw [show 945=Nat.succ (Nat.succ 943) by decide,iterate_succ_apply',
      iterate_succ_apply',h,collatzStep_four,collatzStep_two]

/-- This number of ordinary steps is necessary at the first index. -/
theorem sharp : ∀ j < 945, collatzStep^[j] (long 0) ≠ 1 := by
  have h : collatzStep^[942] (long 0) = 8 := by
    rw [show 942=852+90 by decide,iterate_add_apply,odd_prefix]
    decide
  intro j hj hj1
  by_cases hle : j ≤ 942
  · obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le hle
    rw [hd,add_comm,iterate_add_apply,hj1] at h
    have := iterate_one_mem d
    omega
  have h4 : collatzStep^[943] (long 0)=4 := by
    rw [show 943=Nat.succ 942 by decide,iterate_succ_apply',h]
    decide
  have h2 : collatzStep^[944] (long 0)=2 := by
    rw [show 944=Nat.succ 943 by decide,iterate_succ_apply',h4,collatzStep_four]
  rcases (show j=943 ∨ j=944 by omega) with rfl|rfl <;> omega

theorem reaches (t : ℕ) (hu : long t < 2^71) : ReachesOne (long t) := by
  obtain ⟨j,_,hj⟩ := reaches_by t hu
  exact ⟨j,hj⟩

#print axioms reaches
#print axioms sharp
#print axioms reaches_by
end CollatzConjecture.OddForkConvergence
