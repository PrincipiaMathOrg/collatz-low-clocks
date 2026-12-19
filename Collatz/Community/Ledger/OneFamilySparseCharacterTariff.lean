import Collatz.Community.Ledger.OneFamilySparseCharacterWords
namespace CollatzConjecture.OneFamilySparseCharacterTower

open Function
open OneFamilyChainEndToEnd (V)
open TriplingFullHorizonResidual (Residual4)
open OneFamilyResidual (StepOn)
open TriplingOneFamilySparseRequests (Q)

private theorem tariff_power (k : ℕ) (hk : 67≤k) :
    (9*196609*256*2^50)*2^k < (27*3^22)*3^k := by
  obtain ⟨p,rfl⟩ := Nat.exists_eq_add_of_le hk
  induction p with
  | zero => decide
  | succ p ih =>
    rw [show 67+(p+1)=(67+p)+1 by omega,pow_succ,pow_succ]
    omega

theorem tariff {k t u s : ℕ} (hk : 67≤k) (phase : Phase k t u s) :
    9*196609*donor s < buyer t ∧ donor s%9=1 := by
  obtain ⟨amount,unit⟩ := phase
  have up : 0<u := by
    by_contra! bad
    simp [show u=0 by omega] at unit
    omega
  have e : 6561*donor s+352814=8388608*(2^k*u) := by unfold donor; rw [unit]; omega
  have a : 134217728*degree t=15548057+4782969*(3^k*u) := by change 2^27*degree t = _; rw [amount,pow_add];ring
  have r := Nat.mul_lt_mul_of_pos_right (tariff_power k hk) up
  simp only [Nat.mul_assoc] at r
  have old : 27*degree t<256*buyer t := by unfold degree buyer; omega
  constructor
  · omega
  · unfold donor
    omega


end CollatzConjecture.OneFamilySparseCharacterTower
