import Collatz.Community.Ledger.TowerParityPrefixCount
import Collatz.Ledger.ShortcutBlockTransport
import Collatz.Reduction

namespace CollatzConjecture.CommonRankParentTail
open Function Finset TowerParityPrefixCount

def budget : ℕ := 196609*2097152000*152*(24583*2308*3073*3641^2)

/-- Uniform endpoint certificate. It permits the parent arm and its ninefold
companion, and compares both at the same binary prefix length. -/
theorem endpoint {n B x : ℕ} (large : 32 ≤ n) (size : 2^(300*n) ≤ B)
    (px : 0<x) (bound : x ≤ 9*B) (odds : shortcutOddCount (100*n) x ≤ 60*n) :
    0<shortcutStep^[100*n] x ∧ budget*shortcutStep^[100*n] x < B := by
  let M:=(2:ℕ)^(100*n)
  let A:=(3:ℕ)^(60*n)
  have mp : 0<M := Nat.two_pow_pos _
  obtain ⟨t,ht⟩:=Nat.exists_eq_add_of_le large
  have mul : (18*budget)*A ≤ M := by
    have base : (18*budget)*3^(60*32) ≤ (2:ℕ)^(100*32) := by decide +kernel
    have extra:=Nat.pow_le_pow_left (by decide +kernel : (3:ℕ)^60 ≤ 2^100) t
    rw [←pow_mul,←pow_mul] at extra
    dsimp [A,M];rw [ht,Nat.mul_add,Nat.mul_add,pow_add,pow_add,←Nat.mul_assoc]
    exact Nat.mul_le_mul base extra
  have add : (2*budget)*A ≤ B := by
    have small : (2*budget)*A ≤ (18*budget)*A := Nat.mul_le_mul_right _ (by omega)
    have order : M ≤ 2^(300*n) := Nat.pow_le_pow_right (by decide) (by omega : 100*n ≤ 300*n)
    exact small.trans (mul.trans (order.trans size))
  have cap : x < M*(x/M+1) := by
    rw [Nat.mul_add,Nat.mul_one];have eq:=Nat.mod_add_div x M;have lt:=Nat.mod_lt x mp;omega
  have close:=(shortcutIterate_lt_slope_mul_iff (100*n) x (x/M+1)).mpr cap
  rw [shortcutSlope_eq_three_pow] at close
  have more:=close.trans_le (Nat.mul_le_mul_right (x/M+1) (Nat.pow_le_pow_right (by decide) odds))
  have quotient : (2*budget)*A*(x/M) ≤ B := by
    have h1:=Nat.mul_le_mul_left ((2*budget)*A) (Nat.div_mul_le_self x M)
    have h2:=Nat.mul_le_mul_left ((2*budget)*A) bound
    have h3:=Nat.mul_le_mul_right B mul
    apply Nat.le_of_mul_le_mul_right _ mp
    nlinarith only [h1,h2,h3]
  constructor
  · obtain ⟨i,hi⟩:=exists_collatzIterate_eq_shortcutIterate (100*n) x
    rw [←hi];exact iterate_collatzStep_pos px i
  · have paid : budget*(shortcutStep^[100*n] x)<budget*(A*(x/M+1)) :=
      Nat.mul_lt_mul_of_pos_left more (by decide)
    nlinarith only [paid,add,quotient]

/-- Explicit majorant for all positive parents failing either prefix, with
no assumption about correlations between the two trajectories. -/
def bad (n X : ℕ) := (Icc 1 X).filter fun b =>
  60*n < shortcutOddCount (100*n) b ∨ 60*n < shortcutOddCount (100*n) (9*b-1)

theorem counts (n X : ℕ) : 4^n*(bad n X).card ≤ 2*(X+1+2^(100*n)) := by
  let M:=(2:ℕ)^(100*n)
  have direct := arm_count (A:=1) (by decide) n (X+1)
  have upper := arm_count (A:=9) (by decide) n X
  let left := (Icc 1 X).filter fun b => 60*n < shortcutOddCount (100*n) b
  have inject : left.card ≤ (badArm n 1 (X+1)).card := by
    apply card_le_card_of_injOn (fun b => b+1) _ (by intro a _ b _ eq;exact Nat.add_right_cancel eq)
    intro b hb
    obtain ⟨hi,odd⟩:=mem_filter.mp hb
    obtain ⟨_,hX⟩:=mem_Icc.mp hi
    change b+1 ∈ badArm n 1 (X+1)
    apply mem_filter.mpr
    exact ⟨mem_Icc.mpr ⟨by omega,by omega⟩,by simpa [arm] using odd⟩
  have union : bad n X ⊆ left ∪ badArm n 9 X := by
    intro b hb
    obtain ⟨hi,a|a⟩:=mem_filter.mp hb
    · exact mem_union_left _ (mem_filter.mpr ⟨hi,a⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hi,a⟩)
  have one (Y : ℕ) : 4^n*((Y/M+1)*(rare n).card) ≤ Y+M := by
    have rhs:=Nat.mul_le_mul_left (Y/M+1) (rare_bound n)
    have room:=Nat.div_mul_le_self Y M
    change (Y/M+1)*(4^n*(rare n).card) ≤ (Y/M+1)*M at rhs
    nlinarith only [rhs,room]
  have lhs:=Nat.mul_le_mul_left (4^n) (inject.trans direct)
  have rhs:=Nat.mul_le_mul_left (4^n) upper
  have l:=(lhs.trans (one (X+1)))
  have r:=(rhs.trans (one X))
  have ub:=(card_le_card union).trans (card_union_le _ _)
  have sum:=Nat.mul_le_mul_left (4^n) ub
  change 4^n*(bad n X).card ≤ 2*(X+1+M)
  nlinarith only [l,r,sum]
#print axioms endpoint
#print axioms counts
end CollatzConjecture.CommonRankParentTail
