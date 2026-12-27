import Collatz.Community.Ledger.OneFamilyThirdOrdinarySources

namespace CollatzConjecture.OneFamilyOwnerSevenStepMeetings
open Function
open private run from Collatz.Community.Ledger.OneFamilyThirdOrdinarySources

/-- On either complete residue class the two ordinary arms meet after seven steps. -/
theorem seven_steps (x : ℕ) (hit : x%128=73 ∨ x%128=95) :
    shortcutStep^[7] x = shortcutStep^[7] (3*x-1) := by
  let j := x/128
  rcases hit with h|h
  · have low : x=73+128*j := by dsimp [j];omega
    have high : 3*x-1=218+384*j := by rw [low];omega
    rw [high,low]
    exact (run 7 73 128 47 81 j (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans
      (run 7 218 384 47 81 j (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm
  · have low : x=95+128*j := by dsimp [j];omega
    have high : 3*x-1=284+384*j := by rw [low];omega
    rw [high,low]
    exact (run 7 95 128 182 243 j (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans
      (run 7 284 384 182 243 j (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm

/-- The physical Sparse request parent and its comparison arm meet on the two owner phases. -/
theorem original_meeting (m : ℕ) (phase : m%128=29 ∨ m%128=107) :
    shortcutStep^[21] (512*(83619938584277113228935+94538006609626678356576*m)+394) =
      shortcutStep^[21] (9*(512*(83619938584277113228935+94538006609626678356576*m)+394)-1) := by
  let E := 211662969541451442860744+239299329230617529590083*m
  let c := 512*(83619938584277113228935+94538006609626678356576*m)+394
  have low : shortcutStep^[14] c=E := by
    rw [show c=42813408555149881973215114+48403459384128859318566912*m by dsimp [c];omega]
    exact run 14 42813408555149881973215114 48403459384128859318566912 211662969541451442860744 239299329230617529590083 m (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have high : shortcutStep^[14] (9*c-1)=3*E-1 := by
    rw [show 9*c-1=385320676996348937758936025+435631134457159733867102208*m by dsimp [c];omega,
        show 3*E-1=634988908624354328582231+717897987691852588770249*m by dsimp [E];omega]
    exact run 14 385320676996348937758936025 435631134457159733867102208 634988908624354328582231 717897987691852588770249 m
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have tile : E%128=73 ∨ E%128=95 := by
    dsimp [E]
    rw [Nat.add_mod,Nat.mul_mod]
    rcases phase with h|h <;> rw [h] <;> decide
  change shortcutStep^[7+14] c=shortcutStep^[7+14] (9*c-1)
  rw [Function.iterate_add_apply,Function.iterate_add_apply,low,high]
  exact seven_steps E tile

#print axioms seven_steps
#print axioms original_meeting
end CollatzConjecture.OneFamilyOwnerSevenStepMeetings
