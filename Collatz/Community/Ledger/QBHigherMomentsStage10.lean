import Mathlib

/-! [lean-i] lean-deee864d6161 stage10 BACKUP do-not-submit:
generic conditional moment-interval assembly. If an unnormalized
moment lies in (loU,hiU) (stage9, conditional on log-prime
bounds) and log(3/2) lies in (loL,hiL), the normalized moment
unnorm/log(3/2) lies in (loU/hiL, hiU/loL). Numeric corollaries
use stage9 endpoints and the tight conditional bound
0.405465 < log(3/2) < 0.405466 (consumer must supply/prove it;
stage8 gives only 0.405..0.406 from Mathlib d9 bounds).
Exact mirror: E3 in (0.00775606037453839, 0.007757843127552829),
true 0.007756914255035; E4 in
(0.0015376866804275898, 0.0015385660755216119), true
0.001538101921037. FTC/integral assembly remains a later stage;
Q(B) moments are NOT established by this file alone.
Proof hardened 2026-12-21: div_lt_div_iff name flagged FALSE in
TASKQUEUE (bc54) -> lt_div_iff₀/div_lt_iff₀; mul_lt_mul'' args are 0 ≤ a and 0 ≤ b (both lower factors):
land1 fe3360d4 + land2 ebc34624 failed on arg order, land3
 hloU.le/hlog.le and (hloU.trans hU.1).le/hloL.le, statements identical. -/

namespace CollatzConjecture.QBHigherMomentsStage10

theorem div_interval {unnorm loU hiU loL hiL : ℝ}
    (hloU : 0 < loU) (hU : loU < unnorm ∧ unnorm < hiU)
    (hloL : 0 < loL) (hL : loL < Real.log (3 / 2) ∧ Real.log (3 / 2) < hiL) :
    loU / hiL < unnorm / Real.log (3 / 2)
      ∧ unnorm / Real.log (3 / 2) < hiU / loL := by
  have hlog : 0 < Real.log (3 / 2 : ℝ) := hloL.trans hL.1
  have hhiL : 0 < hiL := hlog.trans hL.2
  constructor
  · rw [lt_div_iff₀ hlog, div_mul_eq_mul_div, div_lt_iff₀ hhiL]
    exact mul_lt_mul'' hU.1 hL.2 hloU.le hlog.le
  · rw [div_lt_iff₀ hlog, div_mul_eq_mul_div, lt_div_iff₀ hloL]
    exact mul_lt_mul'' hU.2 hL.1 (hloU.trans hU.1).le hloL.le

theorem moment3_interval {unnorm3 : ℝ}
    (hU : 3161134976689433757349 / 1005188280161734656000000 < unnorm3
      ∧ unnorm3 < 1580926887328187791859 / 502594140080867328000000)
    (hL : 405465 / 1000000 < Real.log (3 / 2)
      ∧ Real.log (3 / 2) < 405466 / 1000000) :
    3161134976689433757349 / 407569671204057904029696
        < unnorm3 / Real.log (3 / 2)
      ∧ unnorm3 / Real.log (3 / 2)
        < 1580926887328187791859 / 203784333007888871147520 := by
  have h := div_interval (loU :=
      3161134976689433757349 / 1005188280161734656000000)
    (hiU := 1580926887328187791859 / 502594140080867328000000)
    (loL := 405465 / 1000000) (hiL := 405466 / 1000000)
    (by norm_num) hU (by norm_num) hL
  convert h using 2 <;> norm_num

theorem moment4_interval {unnorm4 : ℝ}
    (hU : 235626801202006703383034557411
        / 377922189703111948334628864000000 < unnorm4
      ∧ unnorm4 < 471521946995926929278944536263
        / 755844379406223896669257728000000)
    (hL : 405465 / 1000000 < Real.log (3 / 2)
      ∧ Real.log (3 / 2) < 405466 / 1000000) :
    235626801202006703383034557411 / 153234598570161989243448626970624
        < unnorm4 / Real.log (3 / 2)
      ∧ unnorm4 / Real.log (3 / 2)
        < 471521946995926929278944536263
          / 306468441295944572263000584683520 := by
  have h := div_interval (loU :=
      235626801202006703383034557411 / 377922189703111948334628864000000)
    (hiU := 471521946995926929278944536263
      / 755844379406223896669257728000000)
    (loL := 405465 / 1000000) (hiL := 405466 / 1000000)
    (by norm_num) hU (by norm_num) hL
  convert h using 2 <;> norm_num

end CollatzConjecture.QBHigherMomentsStage10
