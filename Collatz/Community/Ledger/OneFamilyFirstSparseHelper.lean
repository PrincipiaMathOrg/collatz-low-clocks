import Collatz.Community.Ledger.OneFamilySharedTerminalReturn

namespace CollatzConjecture.OneFamilyFirstSparseHelper
open private affine_run from Collatz.Community.Ledger.OneFamilySharedTerminalReturn
set_option maxRecDepth 40000
set_option maxHeartbeats 1000000

private theorem labels {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n))
    (k n : ℕ) : P n ↔ P (shortcutStep^[k] n) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply'];exact ih.trans (inv _)

private theorem lower_return (t : ℕ) :
    shortcutStep^[24] (2188+294912*(291360545503889819293+295147905179352825856*t))=
      3733626052834025594495+3782158995862761504768*t := by
  have start : 2188+294912*(291360545503889819293+295147905179352825856*t)=
      85925721195643154387339404+87042659012253300578844672*t := by ring
  have clock : shortcutStep^[24] 85925721195643154387339404=3733626052834025594495 := by decide +kernel
  have slope : shortcutSlope 24 85925721195643154387339404*
      (87042659012253300578844672/2^24)=3782158995862761504768 := by decide +kernel
  rw [start,affine_run 24 _ _ t (by decide +kernel),clock,slope]

theorem first_helper_of_source_earlier {P : ℕ → Prop}
    (inv : ∀ n,P n ↔ P (shortcutStep n)) (t : ℕ)
    (earlier : ∀ y : ℕ,0<y →
      y<76211539649138025927327+86162309624498535530496*(8+9*t) →
      y%3≠0 → (P y ↔ P 1)) :
    let z := 291360545503889819293+295147905179352825856*t
    P (2188+294912*z) ↔ P (9*(2188+294912*z)-1) := by
  dsimp only
  have source_eq : 76211539649138025927327+86162309624498535530496*(8+9*t)=
      765510016645126310171295+775460786620486819774464*t := by ring
  have low := earlier (3733626052834025594495+3782158995862761504768*t)
    (by omega) (by rw [source_eq];omega) (by omega)
  obtain ⟨_,run,pos,small,unit⟩ := OneFamilySharedTerminalReturn.shared_terminal_return t
  have high := earlier _ pos (by rw [source_eq];exact small) unit
  have left := labels inv 24 (2188+294912*(291360545503889819293+295147905179352825856*t))
  rw [lower_return] at left
  have right := labels inv 47 (9*(2188+294912*(291360545503889819293+295147905179352825856*t))-1)
  rw [run] at right
  exact (left.trans low).trans (right.trans high).symm

#print axioms first_helper_of_source_earlier
end CollatzConjecture.OneFamilyFirstSparseHelper
