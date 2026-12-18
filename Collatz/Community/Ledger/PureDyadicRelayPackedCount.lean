import Collatz.Community.Ledger.PureDyadicRelayPacked
import Mathlib.Data.Nat.Log
import Collatz.Community.Ledger.ThreeLow224FirstLower

namespace CollatzConjecture.PureDyadicRelayPackedCount
open Function TriplingNineStackedThree
open Row224LowerOrbit
open private block block_eq slopeAdd from Collatz.Community.Ledger.PureDyadicRelayPacked

set_option maxRecDepth 160000
set_option maxHeartbeats 16000000

private theorem slopeOne (x : ℕ) :
    shortcutSlope 1 x = if x%2=0 then 1 else 3 := by
  have step := shortcutIterate_add_pow 1 x 1
  simp only [pow_one, Nat.mul_one, iterate_one] at step
  by_cases even : x%2=0
  · rw [if_pos even]
    rw [step_even' (x+2) (by omega), step_even' x even] at step
    omega
  · have odd : x%2=1 := by omega
    rw [if_neg even]
    rw [step_odd' (x+2) (by omega), step_odd' x odd] at step
    omega

private theorem slopePower (r x : ℕ) : ∃ o : ℕ, shortcutSlope r x=3^o := by
  induction r with
  | zero => exact ⟨0,rfl⟩
  | succ r ih =>
    obtain ⟨o,ho⟩ := ih
    have key := slopeOne (shortcutStep^[r] x)
    rw [show r+1=1+r by omega, slopeAdd, key, ho]
    split
    · exact ⟨o, by simp⟩
    · exact ⟨o+1, by rw [pow_succ]; ring⟩

private def Correct (r x : ℕ) (w : ℕ×ℕ) : Prop :=
  w.1=shortcutStep^[r] x ∧ 3^w.2=shortcutSlope r x

private def countedBlock (r x : ℕ) : ℕ×ℕ :=
  let w := block r x
  (w.1, Nat.log 3 w.2)

private theorem countedBlock_correct (r x : ℕ) : Correct r x (countedBlock r x) := by
  obtain ⟨o,ho⟩ := slopePower r x
  unfold Correct countedBlock
  rw [block_eq,ho]
  refine ⟨rfl, ?_⟩
  change (3:ℕ)^(Nat.log 3 (3^o))=3^o
  rw [Nat.log_pow (by decide : 1<(3:ℕ))]

private def append (next : ℕ → ℕ×ℕ) (prev : ℕ×ℕ) : ℕ×ℕ :=
  let tail := next prev.1
  (tail.1,tail.2+prev.2)

private theorem append_correct {m n x : ℕ} {prev : ℕ×ℕ} (next : ℕ → ℕ×ℕ)
    (earlier : Correct n x prev) (later : ∀ y, Correct m y (next y)) :
    Correct (m+n) x (append next prev) := by
  obtain ⟨pv,pc⟩ := earlier
  obtain ⟨nv,nc⟩ := later prev.1
  change (next prev.1).1=shortcutStep^[m+n] x ∧
    3^((next prev.1).2+prev.2)=shortcutSlope (m+n) x
  constructor
  · rw [nv,pv,iterate_add_apply]
  · rw [pow_add,nc,pc,pv,slopeAdd]

private def many : ℕ → ℕ → ℕ×ℕ
  | 0, x => (x,0)
  | n+1, x => append (many n) (countedBlock 128 x)

private theorem many_correct (n x : ℕ) : Correct (128*n) x (many n x) := by
  induction n generalizing x with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    rw [many,show 128*(n+1)=128*n+128 by omega]
    exact append_correct _ (countedBlock_correct 128 x) ih

def evaluate (r x : ℕ) : ℕ×ℕ := append (countedBlock (r%128)) (many (r/128) x)

theorem evaluate_correct (r x : ℕ) :
    (evaluate r x).1=shortcutStep^[r] x ∧
    3^(evaluate r x).2=shortcutSlope r x := by
  have main := append_correct _ (many_correct (r/128) x) (countedBlock_correct (r%128))
  rw [Nat.mod_add_div] at main
  exact main

theorem exactContact (r x y e f : ℕ)
    (checked : let a := evaluate r x
               let b := evaluate r y
               a.1=b.1 ∧ a.2+e=b.2+f) :
    shortcutStep^[r] x=shortcutStep^[r] y ∧
    shortcutSlope r x*3^e=shortcutSlope r y*3^f := by
  obtain ⟨av,ac⟩ := evaluate_correct r x
  obtain ⟨bv,bc⟩ := evaluate_correct r y
  obtain ⟨equal,force⟩ := checked
  refine ⟨av.symm.trans (equal.trans bv),?_⟩
  rw [←ac,←bc,←pow_add,←pow_add,force]

#print axioms evaluate_correct
#print axioms exactContact
end CollatzConjecture.PureDyadicRelayPackedCount
