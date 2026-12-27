import Collatz.Community.Ledger.WalletFarClockLattice
import Collatz.Community.Ledger.WalletFarClockConstants
namespace CollatzConjecture.WalletFarClockGap
open WalletFarClockConstants
noncomputable def href:ℝ:=Real.log (5471934900862976:ℝ)-Real.log 5471934897717027
local notation "A" => Real.log 3
local notation "D" => Real.log 2
theorem log_above {q p t u:ℕ} (h:WalletFarClockBox.Above q p t u) (ht:0<t) (hu:0<u):
    Real.log (t:ℝ)-Real.log (u:ℝ)<q*A-p*D:=by
  unfold WalletFarClockBox.Above at h
  have hr:(t:ℝ)*2^p<(u:ℝ)*3^q:=by exact_mod_cast h
  have l:=Real.log_lt_log (by positivity) hr
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow] at l
  linarith
theorem log_below {q p t u:ℕ} (h:WalletFarClockBox.Below q p t u) (ht:0<t) (hu:0<u):
    q*A-p*D<Real.log (t:ℝ)-Real.log (u:ℝ):=by
  unfold WalletFarClockBox.Below at h
  have hr:(u:ℝ)*3^q<(t:ℝ)*2^p:=by exact_mod_cast h
  have l:=Real.log_lt_log (by positivity) hr
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow] at l
  linarith
theorem clocks {K L:ℤ} (K0: -397573379<K)
    (pos:0<K*A-L*D) (small:K*A-L*D<href):
    4598951775≤K ∧ 7289166106≤L:=by
  have threshold:0<href:=by unfold href;apply sub_pos.mpr;apply Real.log_lt_log <;> norm_num
  have lb:=log_above before (by decide) (by decide)
  have ub:=log_below after (by decide) (by decide)
  norm_num at ub
  apply WalletFarClockLattice.bound (q:=4201378396) (p:=6659027209) (Q:=397573379) (P:=630138897)
    (x:=A) (y:=D) (t:=href) (by decide) (by decide) (by decide) (by decide) (by decide) K0 threshold _ _ pos small
  · exact_mod_cast le_of_lt lb
  · norm_num;exact ub
theorem shortest:4598951775*A-7289166106*D<href:=by
  have h:=log_below first (by decide) (by decide)
  exact_mod_cast h
#print axioms clocks
#print axioms shortest
end CollatzConjecture.WalletFarClockGap
