import Collatz.Community.Ledger.OriginalSharpTowerPlacedChoice

/-! # Both exit phases on the same arbitrarily large residual block -/
namespace CollatzConjecture.OriginalSharpTowerPhaseBlocks

open Function Filter
open OriginalSharpTowerRequestDescent (Funded)
open OriginalSharpTowerObservation (Node parent)
open OriginalSharpTowerObservationBlock (Placed origin spec)
open OriginalSharpTowerPairDescent (laps)
open OriginalSharpTowerCofactorChoice (Normalized)
open WidePaidDiophantine (CZRational23)
open private classes from Collatz.Community.Ledger.OriginalSharpTowerCofactorChoice
open private floor short from Collatz.Community.Ledger.OriginalSharpTowerObservation
open private upgrade from Collatz.Community.Ledger.OriginalSharpTowerRequestDescent
set_option Elab.async false

/-- The same scale supplies each possible low two-bit cofactor without
losing membership in the historical fourth residual. -/
theorem simultaneous (cz : CZRational23) (L : ℕ) : ∃ m>L,∀ r<4,∃ B>L,∃ u w,
    Placed m B ∧ Node m B u ∧ Normalized m B w ∧ w%4=r := by
  have net:=OriginalSparseBlockResidues.all_residues cz floor short
    (fun m t=>Funded m (parent m t)) upgrade 8 (by decide)
  obtain ⟨m,late,all⟩:=((eventually_ge_atTop (max 200 (L+1))).and net).exists
  have big : 200 ≤ m := (le_max_left 200 (L+1)).trans late
  have after : L < m := (le_max_right 200 (L+1)).trans late
  refine ⟨m,after,?_⟩
  intro r small
  obtain ⟨a,ab,select⟩:=classes big 2 r small
  obtain ⟨t,inside,congruent,full⟩:=all a ab
  obtain ⟨w,addr,phase⟩:=select t congruent
  obtain ⟨u,_,node,_,_,_⟩:=full.witness
  have high : L<parent m t := calc
    L < m := after
    _ < 2^(1000*m) := Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right (by decide) (by omega : m ≤ 1000*m))
    _ ≤ origin m := (spec big).large
    _ ≤ _ := Nat.le_add_right ..
  have unit : 3^(laps m) ≡ 1 [MOD 4] := by
    rw [show laps m=2*(250*m+18) by dsimp only [laps];ring,pow_mul]
    simpa only [one_pow] using (by decide : 3^2 ≡ 1 [MOD 4]).pow (250*m+18)
  have same : 3^(laps m)*w ≡ w [MOD 4] := by simpa only [one_mul] using unit.mul_right w
  exact ⟨_,high,u,w,(spec big).points t inside,node,addr,Eq.trans same.symm phase⟩

#print axioms simultaneous
end CollatzConjecture.OriginalSharpTowerPhaseBlocks
