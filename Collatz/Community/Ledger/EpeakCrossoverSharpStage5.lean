import Mathlib
import Collatz.Community.Ledger.EpeakCrossoverSharpStage4

/-! EpeakCrossoverSharpStage5 for lean-b1b399ea888b: abstract
deficit numerator bounds, i>=5 and i=4 cases of Lemma1 in
n-d99bff0169, explicit hypotheses only. Land2: hx:0<=x added
(land1 linarith fail; without hx statement false for x<0 at
equality bounds; coefficients 6943/17280, 42599351/110592000
both >3/8, exact). Application stage6 has hx. E_peak/Gamma NOT established. -/
namespace EpeakCrossoverSharpStage5

theorem numerator_ge_i5 {x u v K e : ℝ}
    (hx : 0 ≤ x) (hu : u ≤ 2 * x / 9) (hv : v ≤ x / 40)
    (hK : K ≤ x / 32) (he : e ≤ 4 * x / 81) :
    3 * x / 8 ≤ x - u - v - 7 * K / 4 - 6 * e := by
  linarith only [hx, hu, hv, hK, he]

theorem numerator_ge_i4 {x u v K e : ℝ}
    (hx : 0 ≤ x) (hu : u ≤ 4 * x / 27) (hv : v ≤ 22 * x / 1000)
    (hK : K ≤ x / 8192) (he : e ≤ 2 * x / 27) :
    3 * x / 8 ≤ x - u - v - 7 * K / 4 - 6 * e := by
  linarith only [hx, hu, hv, hK, he]

end EpeakCrossoverSharpStage5
