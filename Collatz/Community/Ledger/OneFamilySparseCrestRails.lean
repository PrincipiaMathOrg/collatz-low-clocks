import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Positivity
import Collatz.Community.Ledger.OneFamilySparseSixGatePrice

namespace CollatzConjecture.OneFamilySparseCrestRails
open private port from Collatz.Community.Ledger.OneFamilySparseSixGatePrice
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000

private theorem odd_run {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (h u : ℕ) (pos : 0<u) : P (2^h*u-1) ↔ P (3^h*u-1) := by
  induction h generalizing u with
  | zero => simp
  | succ h ih =>
    let y := 2^h*u
    have yp : 0<y := by dsimp [y]; positivity
    have step : shortcutStep (2*y-1)=3*y-1 := by
      rw [shortcutStep, if_neg (by rw [Nat.even_iff]; omega)]
      omega
    have a : 2^(h+1)*u=2*y := by dsimp [y]; rw [pow_succ]; ring
    have b : 3*y=2^h*(3*u) := by dsimp [y]; ring
    have c : 3^(h+1)*u=3^h*(3*u) := by rw [pow_succ]; ring
    rw [a,c]
    exact (inv _).trans (by rw [step,b]; exact ih (3*u) (by omega))

private theorem positive_post {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (j t : ℕ) (bound : j≤5) : P (3^j*(35883735481+137438953472*t)-1) ↔ P (33717017+129140163*t) := by
  interval_cases j
  · have word := port inv 35883735480 137438953472 37 33717017 129140163 t (by decide +kernel) (by decide +kernel)
    convert word using 2 <;> norm_num <;> omega
  · have word := port inv 107651206442 412316860416 37 33717017 129140163 t (by decide +kernel) (by decide +kernel)
    convert word using 2 <;> norm_num <;> omega
  · have word := port inv 322953619328 1236950581248 37 33717017 129140163 t (by decide +kernel) (by decide +kernel)
    convert word using 2 <;> norm_num <;> omega
  · have word := port inv 968860857986 3710851743744 37 33717017 129140163 t (by decide +kernel) (by decide +kernel)
    convert word using 2 <;> norm_num <;> omega
  · have word := port inv 2906582573960 11132555231232 37 33717017 129140163 t (by decide +kernel) (by decide +kernel)
    convert word using 2 <;> norm_num <;> omega
  · have word := port inv 8719747721882 33397665693696 37 33717017 129140163 t (by decide +kernel) (by decide +kernel)
    convert word using 2 <;> norm_num <;> omega

theorem positive_rails {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {L u t : ℕ} (pos : 0<u) (phase : 3^L*u=35883735481+137438953472*t)
    (j : ℕ) (bound : j≤5) : P (3^j*(2^L*u)-1) ↔ P (33717017+129140163*t) := by
  have eq0 : 3^j*(2^L*u)=2^L*(3^j*u) := by ring
  have eq1 : 3^L*(3^j*u)=3^j*(35883735481+137438953472*t) := by rw [← phase]; ring
  rw [eq0]
  exact (odd_run inv L (3^j*u) (by positivity)).trans (by rw [eq1]; exact positive_post inv j t bound)

private theorem negative_post {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (j t : ℕ) (bound : j≤5) : P (3^j*(51347+65536*t)-1) ↔ P (5141+6561*t) := by
  interval_cases j
  · have word := port inv 51346 65536 16 5141 6561 t (by decide +kernel) (by decide +kernel)
    convert word using 2 <;> norm_num <;> omega
  · have word := port inv 154040 196608 16 5141 6561 t (by decide +kernel) (by decide +kernel)
    convert word using 2 <;> norm_num <;> omega
  · have word := port inv 462122 589824 16 5141 6561 t (by decide +kernel) (by decide +kernel)
    convert word using 2 <;> norm_num <;> omega
  · have word := port inv 1386368 1769472 16 5141 6561 t (by decide +kernel) (by decide +kernel)
    convert word using 2 <;> norm_num <;> omega
  · have word := port inv 4159106 5308416 16 5141 6561 t (by decide +kernel) (by decide +kernel)
    convert word using 2 <;> norm_num <;> omega
  · have word := port inv 12477320 15925248 16 5141 6561 t (by decide +kernel) (by decide +kernel)
    convert word using 2 <;> norm_num <;> omega

theorem negative_rails {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {L u t : ℕ} (pos : 0<u) (phase : 3^L*u=51347+65536*t)
    (j : ℕ) (bound : j≤5) : P (3^j*(2^L*u)-1) ↔ P (5141+6561*t) := by
  have eq0 : 3^j*(2^L*u)=2^L*(3^j*u) := by ring
  have eq1 : 3^L*(3^j*u)=3^j*(51347+65536*t) := by rw [← phase]; ring
  rw [eq0]
  exact (odd_run inv L (3^j*u) (by positivity)).trans (by rw [eq1]; exact negative_post inv j t bound)

theorem q240_positive {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {t L u s : ℕ} (base : 241647+177147*t=2^L*u) (pos : 0<u)
    (phase : 3^L*u=35883735481+137438953472*s) :
    TriplingOneFamilySparseRequests.Q P (4827466+3538944*t) := by
  have left := port inv 4827466 3538944 17 724940 531441 t (by decide +kernel) (by decide +kernel)
  have right := port inv 43447193 31850496 17 241646 177147 t (by decide +kernel) (by decide +kernel)
  have a := positive_rails inv pos phase 1 (by decide)
  have b := positive_rails inv pos phase 0 (by decide)
  rw [← base] at a b
  have rail : P (724940+531441*t) ↔ P (241646+177147*t) := by
    convert a.trans b.symm using 2 <;> norm_num <;> omega
  unfold TriplingOneFamilySparseRequests.Q
  convert left.trans (rail.trans right.symm) using 2 <;> omega

end CollatzConjecture.OneFamilySparseCrestRails
#print axioms CollatzConjecture.OneFamilySparseCrestRails.positive_rails
#print axioms CollatzConjecture.OneFamilySparseCrestRails.negative_rails
#print axioms CollatzConjecture.OneFamilySparseCrestRails.q240_positive
