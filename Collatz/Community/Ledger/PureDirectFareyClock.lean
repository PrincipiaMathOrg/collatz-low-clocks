import Collatz.Community.Ledger.DirectRelativeGapSync
import Collatz.Community.Ledger.DirectFareyGap

namespace CollatzConjecture.PureDirectFareyClock

open Function PureDirectArbitraryShrink DirectPrefixPackets

/-- The two checked exact rational bounds certify every paired relative gap
below denominator 15601, without enumerating parity words. -/
theorem fixed_separated {M : ℕ} (hm : M ≤ 15600) :
    DirectRelativeGapSync.Separated M 16 := by
  intro r n hr hn hrm hnm hratio1 hratio2
  let D := (2:ℕ)^r-3^n+(3^n-2^r)
  have h : (2:ℕ)^r ≤ 32532*D := DirectFareyGap.fixed_bound hn (hnm.trans hm)
  change 10*2^r ≤ 9*2^16*D
  calc
    _ ≤ 10*(32532*D) := Nat.mul_le_mul_left _ h
    _ = (10*32532)*D := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (by decide)

private theorem wedge_room {t M : ℕ} (h : 24*M ≤ 32635+2706*t) :
    M ≤ 1384+564*t/5 := by omega

/-- Pure raw direct contacts must synchronize within the exact small
Farey bracket wedge. It is an obstruction/normalization, not existence. -/
theorem sync {t H J C : ℕ} (hc : 0<C)
    (hm : max H J ≤ 15600)
    (h : 24*max H J ≤ 32635+2706*t)
    (lo : shortcutStep^[H] C=parent t)
    (hi : shortcutStep^[J] (9*C-1)=9*parent t-1) :
    H=J ∧ shortcutOddCount H C=shortcutOddCount J (9*C-1) := by
  exact DirectRelativeGapSync.pure_sync hc (wedge_room h) (fixed_separated hm) (by omega) lo hi

/-- Within the same wedge, strict power-of-two shrink admits the exact
finite same-clock Atom-and-lift criterion. Row and tariff are separate. -/
theorem atom_iff {t H J C d : ℕ} (hd : 0<d)
    (hm : max H J ≤ 15600)
    (h : 24*max H J ≤ 32635+2706*t) :
    (0<C ∧ 2^d*C<parent t ∧ shortcutStep^[H] C=parent t ∧
      shortcutStep^[J] (9*C-1)=9*parent t-1) ↔
    H=J ∧ ∃ o r x z : ℕ, Atom H o r x ∧ C=r+2^H*z ∧
      parent t=x+3^o*z ∧ (2:ℕ)^(H+d)<3^o := by
  apply DirectRelativeGapSync.pure_atom_iff (wedge_room h) (fixed_separated hm) (by omega)
  intro o ho hle
  exact DirectFareyGap.fixed_shrink_separation (by omega) (ho.trans ((Nat.le_max_left H J).trans hm)) hle

/-- At the first pure grade, no independent raw clock search is needed
up to 1359, conditional on actual direct contacts. -/
theorem grade_zero_sync {H J C : ℕ} (hc : 0<C) (hm : max H J ≤ 1359)
    (lo : shortcutStep^[H] C=parent 0)
    (hi : shortcutStep^[J] (9*C-1)=9*parent 0-1) :
    H=J ∧ shortcutOddCount H C=shortcutOddCount J (9*C-1) := by
  exact sync hc (by omega) (by omega) lo hi

#print axioms fixed_separated
#print axioms sync
#print axioms atom_iff
#print axioms grade_zero_sync
end CollatzConjecture.PureDirectFareyClock
