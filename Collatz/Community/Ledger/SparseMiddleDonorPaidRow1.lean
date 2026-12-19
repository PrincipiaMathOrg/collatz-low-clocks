import Collatz.Community.Ledger.Row314CommonRank
import Collatz.Community.Ledger.Row314CostedPointed
import Collatz.Community.Ledger.Row314TwoFamilyIndependentPointed
import Collatz.Community.Ledger.Row314TwoFamilyIndependentFootprints
import Collatz.Community.Ledger.Row314TwoFamilyPrice
import Collatz.Community.Ledger.Row314FlexiblePrice
import Collatz.Community.Ledger.Row314StratifiedPrice
import Collatz.Community.Ledger.Row314JointPrice
import Collatz.Community.Ledger.Row314FootData
import Collatz.Community.Ledger.Row314FootCallerCheapCatalog
import Collatz.Community.Ledger.Row314JointInteriorCore
import Collatz.Community.Ledger.Row314DirectSupport
import Collatz.Community.Ledger.Row314VirtualLocalRays
import Collatz.Community.Ledger.Row314LocalizedFootprints
import Collatz.Community.Ledger.Row314OwnThreeCore
import Collatz.Community.Ledger.ThreeRow314Price
import Collatz.Community.Ledger.ThreeRow224Price
import Collatz.Community.Ledger.ThreeLowPairRank
import Collatz.Community.Ledger.ThreeHeightSixGateCertificates
import Collatz.Community.Ledger.Row314FootCore
import Collatz.Ledger.MixedResiduesMore

set_option maxRecDepth 10000
set_option maxHeartbeats 0

/- Exact old-stock Middle donor purchases on three owner-2815 lanes
(note n-36f9a52b6e): for `u = u0 + step*z`, `B = 62972722+241864704u`,
`D = 53133490+204073344u`, the buyer `B` is `parent h` with
`h = (B-82)/288`, the donor `D` meets both arms at the stated clocks,
and `Row314CommonRank.Paid stock h` holds via the straight unequal-clock
witness `c = D`.  Both `B` and `D` have Foot from gate 0 of `b243_97`,
are not Raised, and satisfy `%2304 = 2098`; `B` is not Floor (all four
LowDonors components are gcd-disjoint from the lane, checked by omega
over the landed catalogues), so the old stock fee at `B` is `2^65` while
at `D` it is at most `2^65`, and `D < B` gives the strict stock
comparison.  This `Paid` is the contradiction ingredient against the
owner-2815 Base field; the field refutation itself is caller's assembly. -/

namespace SparseMiddleDonorPaid

theorem armB1_lo (z : ℕ) : CollatzConjecture.shortcutStep^[30] (63403380965376 * z + 2300438172466) = 31381059609 * z + 1138585772 := by
  have T0 : ∀ z : ℕ, CollatzConjecture.shortcutStep (63403380965376 * z + 2300438172466) = 31701690482688 * z + 1150219086233 := by
    intro z
    have hev : Even (63403380965376 * z + 2300438172466) := by
      have hm : (63403380965376 * z + 2300438172466) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 63403380965376 * z + 2300438172466 = 2 * (31701690482688 * z + 1150219086233) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T1 : ∀ z : ℕ, CollatzConjecture.shortcutStep (31701690482688 * z + 1150219086233) = 47552535724032 * z + 1725328629350 := by
    intro z
    have hodd : Odd (31701690482688 * z + 1150219086233) := by
      have hm : (31701690482688 * z + 1150219086233) % 2 = 1 := by omega
      exact Nat.odd_iff.mpr hm
    have hne : ¬ Even (31701690482688 * z + 1150219086233) := by
      rintro ⟨r, hr⟩
      obtain ⟨k, hk⟩ := hodd
      omega
    unfold CollatzConjecture.shortcutStep
    rw [if_neg hne, show 3 * (31701690482688 * z + 1150219086233) + 1 = 2 * (47552535724032 * z + 1725328629350) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T2 : ∀ z : ℕ, CollatzConjecture.shortcutStep (47552535724032 * z + 1725328629350) = 23776267862016 * z + 862664314675 := by
    intro z
    have hev : Even (47552535724032 * z + 1725328629350) := by
      have hm : (47552535724032 * z + 1725328629350) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 47552535724032 * z + 1725328629350 = 2 * (23776267862016 * z + 862664314675) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T3 : ∀ z : ℕ, CollatzConjecture.shortcutStep (23776267862016 * z + 862664314675) = 35664401793024 * z + 1293996472013 := by
    intro z
    have hodd : Odd (23776267862016 * z + 862664314675) := by
      have hm : (23776267862016 * z + 862664314675) % 2 = 1 := by omega
      exact Nat.odd_iff.mpr hm
    have hne : ¬ Even (23776267862016 * z + 862664314675) := by
      rintro ⟨r, hr⟩
      obtain ⟨k, hk⟩ := hodd
      omega
    unfold CollatzConjecture.shortcutStep
    rw [if_neg hne, show 3 * (23776267862016 * z + 862664314675) + 1 = 2 * (35664401793024 * z + 1293996472013) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T4 : ∀ z : ℕ, CollatzConjecture.shortcutStep (35664401793024 * z + 1293996472013) = 53496602689536 * z + 1940994708020 := by
    intro z
    have hodd : Odd (35664401793024 * z + 1293996472013) := by
      have hm : (35664401793024 * z + 1293996472013) % 2 = 1 := by omega
      exact Nat.odd_iff.mpr hm
    have hne : ¬ Even (35664401793024 * z + 1293996472013) := by
      rintro ⟨r, hr⟩
      obtain ⟨k, hk⟩ := hodd
      omega
    unfold CollatzConjecture.shortcutStep
    rw [if_neg hne, show 3 * (35664401793024 * z + 1293996472013) + 1 = 2 * (53496602689536 * z + 1940994708020) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T5 : ∀ z : ℕ, CollatzConjecture.shortcutStep (53496602689536 * z + 1940994708020) = 26748301344768 * z + 970497354010 := by
    intro z
    have hev : Even (53496602689536 * z + 1940994708020) := by
      have hm : (53496602689536 * z + 1940994708020) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 53496602689536 * z + 1940994708020 = 2 * (26748301344768 * z + 970497354010) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T6 : ∀ z : ℕ, CollatzConjecture.shortcutStep (26748301344768 * z + 970497354010) = 13374150672384 * z + 485248677005 := by
    intro z
    have hev : Even (26748301344768 * z + 970497354010) := by
      have hm : (26748301344768 * z + 970497354010) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 26748301344768 * z + 970497354010 = 2 * (13374150672384 * z + 485248677005) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T7 : ∀ z : ℕ, CollatzConjecture.shortcutStep (13374150672384 * z + 485248677005) = 20061226008576 * z + 727873015508 := by
    intro z
    have hodd : Odd (13374150672384 * z + 485248677005) := by
      have hm : (13374150672384 * z + 485248677005) % 2 = 1 := by omega
      exact Nat.odd_iff.mpr hm
    have hne : ¬ Even (13374150672384 * z + 485248677005) := by
      rintro ⟨r, hr⟩
      obtain ⟨k, hk⟩ := hodd
      omega
    unfold CollatzConjecture.shortcutStep
    rw [if_neg hne, show 3 * (13374150672384 * z + 485248677005) + 1 = 2 * (20061226008576 * z + 727873015508) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T8 : ∀ z : ℕ, CollatzConjecture.shortcutStep (20061226008576 * z + 727873015508) = 10030613004288 * z + 363936507754 := by
    intro z
    have hev : Even (20061226008576 * z + 727873015508) := by
      have hm : (20061226008576 * z + 727873015508) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 20061226008576 * z + 727873015508 = 2 * (10030613004288 * z + 363936507754) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T9 : ∀ z : ℕ, CollatzConjecture.shortcutStep (10030613004288 * z + 363936507754) = 5015306502144 * z + 181968253877 := by
    intro z
    have hev : Even (10030613004288 * z + 363936507754) := by
      have hm : (10030613004288 * z + 363936507754) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 10030613004288 * z + 363936507754 = 2 * (5015306502144 * z + 181968253877) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T10 : ∀ z : ℕ, CollatzConjecture.shortcutStep (5015306502144 * z + 181968253877) = 7522959753216 * z + 272952380816 := by
    intro z
    have hodd : Odd (5015306502144 * z + 181968253877) := by
      have hm : (5015306502144 * z + 181968253877) % 2 = 1 := by omega
      exact Nat.odd_iff.mpr hm
    have hne : ¬ Even (5015306502144 * z + 181968253877) := by
      rintro ⟨r, hr⟩
      obtain ⟨k, hk⟩ := hodd
      omega
    unfold CollatzConjecture.shortcutStep
    rw [if_neg hne, show 3 * (5015306502144 * z + 181968253877) + 1 = 2 * (7522959753216 * z + 272952380816) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T11 : ∀ z : ℕ, CollatzConjecture.shortcutStep (7522959753216 * z + 272952380816) = 3761479876608 * z + 136476190408 := by
    intro z
    have hev : Even (7522959753216 * z + 272952380816) := by
      have hm : (7522959753216 * z + 272952380816) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 7522959753216 * z + 272952380816 = 2 * (3761479876608 * z + 136476190408) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T12 : ∀ z : ℕ, CollatzConjecture.shortcutStep (3761479876608 * z + 136476190408) = 1880739938304 * z + 68238095204 := by
    intro z
    have hev : Even (3761479876608 * z + 136476190408) := by
      have hm : (3761479876608 * z + 136476190408) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 3761479876608 * z + 136476190408 = 2 * (1880739938304 * z + 68238095204) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T13 : ∀ z : ℕ, CollatzConjecture.shortcutStep (1880739938304 * z + 68238095204) = 940369969152 * z + 34119047602 := by
    intro z
    have hev : Even (1880739938304 * z + 68238095204) := by
      have hm : (1880739938304 * z + 68238095204) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 1880739938304 * z + 68238095204 = 2 * (940369969152 * z + 34119047602) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T14 : ∀ z : ℕ, CollatzConjecture.shortcutStep (940369969152 * z + 34119047602) = 470184984576 * z + 17059523801 := by
    intro z
    have hev : Even (940369969152 * z + 34119047602) := by
      have hm : (940369969152 * z + 34119047602) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 940369969152 * z + 34119047602 = 2 * (470184984576 * z + 17059523801) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T15 : ∀ z : ℕ, CollatzConjecture.shortcutStep (470184984576 * z + 17059523801) = 705277476864 * z + 25589285702 := by
    intro z
    have hodd : Odd (470184984576 * z + 17059523801) := by
      have hm : (470184984576 * z + 17059523801) % 2 = 1 := by omega
      exact Nat.odd_iff.mpr hm
    have hne : ¬ Even (470184984576 * z + 17059523801) := by
      rintro ⟨r, hr⟩
      obtain ⟨k, hk⟩ := hodd
      omega
    unfold CollatzConjecture.shortcutStep
    rw [if_neg hne, show 3 * (470184984576 * z + 17059523801) + 1 = 2 * (705277476864 * z + 25589285702) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T16 : ∀ z : ℕ, CollatzConjecture.shortcutStep (705277476864 * z + 25589285702) = 352638738432 * z + 12794642851 := by
    intro z
    have hev : Even (705277476864 * z + 25589285702) := by
      have hm : (705277476864 * z + 25589285702) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 705277476864 * z + 25589285702 = 2 * (352638738432 * z + 12794642851) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T17 : ∀ z : ℕ, CollatzConjecture.shortcutStep (352638738432 * z + 12794642851) = 528958107648 * z + 19191964277 := by
    intro z
    have hodd : Odd (352638738432 * z + 12794642851) := by
      have hm : (352638738432 * z + 12794642851) % 2 = 1 := by omega
      exact Nat.odd_iff.mpr hm
    have hne : ¬ Even (352638738432 * z + 12794642851) := by
      rintro ⟨r, hr⟩
      obtain ⟨k, hk⟩ := hodd
      omega
    unfold CollatzConjecture.shortcutStep
    rw [if_neg hne, show 3 * (352638738432 * z + 12794642851) + 1 = 2 * (528958107648 * z + 19191964277) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T18 : ∀ z : ℕ, CollatzConjecture.shortcutStep (528958107648 * z + 19191964277) = 793437161472 * z + 28787946416 := by
    intro z
    have hodd : Odd (528958107648 * z + 19191964277) := by
      have hm : (528958107648 * z + 19191964277) % 2 = 1 := by omega
      exact Nat.odd_iff.mpr hm
    have hne : ¬ Even (528958107648 * z + 19191964277) := by
      rintro ⟨r, hr⟩
      obtain ⟨k, hk⟩ := hodd
      omega
    unfold CollatzConjecture.shortcutStep
    rw [if_neg hne, show 3 * (528958107648 * z + 19191964277) + 1 = 2 * (793437161472 * z + 28787946416) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T19 : ∀ z : ℕ, CollatzConjecture.shortcutStep (793437161472 * z + 28787946416) = 396718580736 * z + 14393973208 := by
    intro z
    have hev : Even (793437161472 * z + 28787946416) := by
      have hm : (793437161472 * z + 28787946416) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 793437161472 * z + 28787946416 = 2 * (396718580736 * z + 14393973208) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T20 : ∀ z : ℕ, CollatzConjecture.shortcutStep (396718580736 * z + 14393973208) = 198359290368 * z + 7196986604 := by
    intro z
    have hev : Even (396718580736 * z + 14393973208) := by
      have hm : (396718580736 * z + 14393973208) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 396718580736 * z + 14393973208 = 2 * (198359290368 * z + 7196986604) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T21 : ∀ z : ℕ, CollatzConjecture.shortcutStep (198359290368 * z + 7196986604) = 99179645184 * z + 3598493302 := by
    intro z
    have hev : Even (198359290368 * z + 7196986604) := by
      have hm : (198359290368 * z + 7196986604) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 198359290368 * z + 7196986604 = 2 * (99179645184 * z + 3598493302) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T22 : ∀ z : ℕ, CollatzConjecture.shortcutStep (99179645184 * z + 3598493302) = 49589822592 * z + 1799246651 := by
    intro z
    have hev : Even (99179645184 * z + 3598493302) := by
      have hm : (99179645184 * z + 3598493302) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 99179645184 * z + 3598493302 = 2 * (49589822592 * z + 1799246651) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T23 : ∀ z : ℕ, CollatzConjecture.shortcutStep (49589822592 * z + 1799246651) = 74384733888 * z + 2698869977 := by
    intro z
    have hodd : Odd (49589822592 * z + 1799246651) := by
      have hm : (49589822592 * z + 1799246651) % 2 = 1 := by omega
      exact Nat.odd_iff.mpr hm
    have hne : ¬ Even (49589822592 * z + 1799246651) := by
      rintro ⟨r, hr⟩
      obtain ⟨k, hk⟩ := hodd
      omega
    unfold CollatzConjecture.shortcutStep
    rw [if_neg hne, show 3 * (49589822592 * z + 1799246651) + 1 = 2 * (74384733888 * z + 2698869977) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T24 : ∀ z : ℕ, CollatzConjecture.shortcutStep (74384733888 * z + 2698869977) = 111577100832 * z + 4048304966 := by
    intro z
    have hodd : Odd (74384733888 * z + 2698869977) := by
      have hm : (74384733888 * z + 2698869977) % 2 = 1 := by omega
      exact Nat.odd_iff.mpr hm
    have hne : ¬ Even (74384733888 * z + 2698869977) := by
      rintro ⟨r, hr⟩
      obtain ⟨k, hk⟩ := hodd
      omega
    unfold CollatzConjecture.shortcutStep
    rw [if_neg hne, show 3 * (74384733888 * z + 2698869977) + 1 = 2 * (111577100832 * z + 4048304966) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T25 : ∀ z : ℕ, CollatzConjecture.shortcutStep (111577100832 * z + 4048304966) = 55788550416 * z + 2024152483 := by
    intro z
    have hev : Even (111577100832 * z + 4048304966) := by
      have hm : (111577100832 * z + 4048304966) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 111577100832 * z + 4048304966 = 2 * (55788550416 * z + 2024152483) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T26 : ∀ z : ℕ, CollatzConjecture.shortcutStep (55788550416 * z + 2024152483) = 83682825624 * z + 3036228725 := by
    intro z
    have hodd : Odd (55788550416 * z + 2024152483) := by
      have hm : (55788550416 * z + 2024152483) % 2 = 1 := by omega
      exact Nat.odd_iff.mpr hm
    have hne : ¬ Even (55788550416 * z + 2024152483) := by
      rintro ⟨r, hr⟩
      obtain ⟨k, hk⟩ := hodd
      omega
    unfold CollatzConjecture.shortcutStep
    rw [if_neg hne, show 3 * (55788550416 * z + 2024152483) + 1 = 2 * (83682825624 * z + 3036228725) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T27 : ∀ z : ℕ, CollatzConjecture.shortcutStep (83682825624 * z + 3036228725) = 125524238436 * z + 4554343088 := by
    intro z
    have hodd : Odd (83682825624 * z + 3036228725) := by
      have hm : (83682825624 * z + 3036228725) % 2 = 1 := by omega
      exact Nat.odd_iff.mpr hm
    have hne : ¬ Even (83682825624 * z + 3036228725) := by
      rintro ⟨r, hr⟩
      obtain ⟨k, hk⟩ := hodd
      omega
    unfold CollatzConjecture.shortcutStep
    rw [if_neg hne, show 3 * (83682825624 * z + 3036228725) + 1 = 2 * (125524238436 * z + 4554343088) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T28 : ∀ z : ℕ, CollatzConjecture.shortcutStep (125524238436 * z + 4554343088) = 62762119218 * z + 2277171544 := by
    intro z
    have hev : Even (125524238436 * z + 4554343088) := by
      have hm : (125524238436 * z + 4554343088) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 125524238436 * z + 4554343088 = 2 * (62762119218 * z + 2277171544) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T29 : ∀ z : ℕ, CollatzConjecture.shortcutStep (62762119218 * z + 2277171544) = 31381059609 * z + 1138585772 := by
    intro z
    have hev : Even (62762119218 * z + 2277171544) := by
      have hm : (62762119218 * z + 2277171544) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 62762119218 * z + 2277171544 = 2 * (31381059609 * z + 1138585772) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  rw [show (30:ℕ) = 29+1 from rfl, Function.iterate_succ_apply, T0, show (29:ℕ) = 28+1 from rfl, Function.iterate_succ_apply, T1, show (28:ℕ) = 27+1 from rfl, Function.iterate_succ_apply, T2, show (27:ℕ) = 26+1 from rfl, Function.iterate_succ_apply, T3, show (26:ℕ) = 25+1 from rfl, Function.iterate_succ_apply, T4, show (25:ℕ) = 24+1 from rfl, Function.iterate_succ_apply, T5, show (24:ℕ) = 23+1 from rfl, Function.iterate_succ_apply, T6, show (23:ℕ) = 22+1 from rfl, Function.iterate_succ_apply, T7, show (22:ℕ) = 21+1 from rfl, Function.iterate_succ_apply, T8, show (21:ℕ) = 20+1 from rfl, Function.iterate_succ_apply, T9, show (20:ℕ) = 19+1 from rfl, Function.iterate_succ_apply, T10, show (19:ℕ) = 18+1 from rfl, Function.iterate_succ_apply, T11, show (18:ℕ) = 17+1 from rfl, Function.iterate_succ_apply, T12, show (17:ℕ) = 16+1 from rfl, Function.iterate_succ_apply, T13, show (16:ℕ) = 15+1 from rfl, Function.iterate_succ_apply, T14, show (15:ℕ) = 14+1 from rfl, Function.iterate_succ_apply, T15, show (14:ℕ) = 13+1 from rfl, Function.iterate_succ_apply, T16, show (13:ℕ) = 12+1 from rfl, Function.iterate_succ_apply, T17, show (12:ℕ) = 11+1 from rfl, Function.iterate_succ_apply, T18, show (11:ℕ) = 10+1 from rfl, Function.iterate_succ_apply, T19, show (10:ℕ) = 9+1 from rfl, Function.iterate_succ_apply, T20, show (9:ℕ) = 8+1 from rfl, Function.iterate_succ_apply, T21, show (8:ℕ) = 7+1 from rfl, Function.iterate_succ_apply, T22, show (7:ℕ) = 6+1 from rfl, Function.iterate_succ_apply, T23, show (6:ℕ) = 5+1 from rfl, Function.iterate_succ_apply, T24, show (5:ℕ) = 4+1 from rfl, Function.iterate_succ_apply, T25, show (4:ℕ) = 3+1 from rfl, Function.iterate_succ_apply, T26, show (3:ℕ) = 2+1 from rfl, Function.iterate_succ_apply, T27, show (2:ℕ) = 1+1 from rfl, Function.iterate_succ_apply, T28, show (1:ℕ) = 0+1 from rfl, Function.iterate_succ_apply, T29, Function.iterate_zero_apply]

theorem armD1_lo (z : ℕ) : CollatzConjecture.shortcutStep^[25] (53496602689536 * z + 1940994708274) = 31381059609 * z + 1138585772 := by
  have T0 : ∀ z : ℕ, CollatzConjecture.shortcutStep (53496602689536 * z + 1940994708274) = 26748301344768 * z + 970497354137 := by
    intro z
    have hev : Even (53496602689536 * z + 1940994708274) := by
      have hm : (53496602689536 * z + 1940994708274) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 53496602689536 * z + 1940994708274 = 2 * (26748301344768 * z + 970497354137) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T1 : ∀ z : ℕ, CollatzConjecture.shortcutStep (26748301344768 * z + 970497354137) = 40122452017152 * z + 1455746031206 := by
    intro z
    have hodd : Odd (26748301344768 * z + 970497354137) := by
      have hm : (26748301344768 * z + 970497354137) % 2 = 1 := by omega
      exact Nat.odd_iff.mpr hm
    have hne : ¬ Even (26748301344768 * z + 970497354137) := by
      rintro ⟨r, hr⟩
      obtain ⟨k, hk⟩ := hodd
      omega
    unfold CollatzConjecture.shortcutStep
    rw [if_neg hne, show 3 * (26748301344768 * z + 970497354137) + 1 = 2 * (40122452017152 * z + 1455746031206) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T2 : ∀ z : ℕ, CollatzConjecture.shortcutStep (40122452017152 * z + 1455746031206) = 20061226008576 * z + 727873015603 := by
    intro z
    have hev : Even (40122452017152 * z + 1455746031206) := by
      have hm : (40122452017152 * z + 1455746031206) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 40122452017152 * z + 1455746031206 = 2 * (20061226008576 * z + 727873015603) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T3 : ∀ z : ℕ, CollatzConjecture.shortcutStep (20061226008576 * z + 727873015603) = 30091839012864 * z + 1091809523405 := by
    intro z
    have hodd : Odd (20061226008576 * z + 727873015603) := by
      have hm : (20061226008576 * z + 727873015603) % 2 = 1 := by omega
      exact Nat.odd_iff.mpr hm
    have hne : ¬ Even (20061226008576 * z + 727873015603) := by
      rintro ⟨r, hr⟩
      obtain ⟨k, hk⟩ := hodd
      omega
    unfold CollatzConjecture.shortcutStep
    rw [if_neg hne, show 3 * (20061226008576 * z + 727873015603) + 1 = 2 * (30091839012864 * z + 1091809523405) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T4 : ∀ z : ℕ, CollatzConjecture.shortcutStep (30091839012864 * z + 1091809523405) = 45137758519296 * z + 1637714285108 := by
    intro z
    have hodd : Odd (30091839012864 * z + 1091809523405) := by
      have hm : (30091839012864 * z + 1091809523405) % 2 = 1 := by omega
      exact Nat.odd_iff.mpr hm
    have hne : ¬ Even (30091839012864 * z + 1091809523405) := by
      rintro ⟨r, hr⟩
      obtain ⟨k, hk⟩ := hodd
      omega
    unfold CollatzConjecture.shortcutStep
    rw [if_neg hne, show 3 * (30091839012864 * z + 1091809523405) + 1 = 2 * (45137758519296 * z + 1637714285108) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T5 : ∀ z : ℕ, CollatzConjecture.shortcutStep (45137758519296 * z + 1637714285108) = 22568879259648 * z + 818857142554 := by
    intro z
    have hev : Even (45137758519296 * z + 1637714285108) := by
      have hm : (45137758519296 * z + 1637714285108) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 45137758519296 * z + 1637714285108 = 2 * (22568879259648 * z + 818857142554) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T6 : ∀ z : ℕ, CollatzConjecture.shortcutStep (22568879259648 * z + 818857142554) = 11284439629824 * z + 409428571277 := by
    intro z
    have hev : Even (22568879259648 * z + 818857142554) := by
      have hm : (22568879259648 * z + 818857142554) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 22568879259648 * z + 818857142554 = 2 * (11284439629824 * z + 409428571277) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T7 : ∀ z : ℕ, CollatzConjecture.shortcutStep (11284439629824 * z + 409428571277) = 16926659444736 * z + 614142856916 := by
    intro z
    have hodd : Odd (11284439629824 * z + 409428571277) := by
      have hm : (11284439629824 * z + 409428571277) % 2 = 1 := by omega
      exact Nat.odd_iff.mpr hm
    have hne : ¬ Even (11284439629824 * z + 409428571277) := by
      rintro ⟨r, hr⟩
      obtain ⟨k, hk⟩ := hodd
      omega
    unfold CollatzConjecture.shortcutStep
    rw [if_neg hne, show 3 * (11284439629824 * z + 409428571277) + 1 = 2 * (16926659444736 * z + 614142856916) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T8 : ∀ z : ℕ, CollatzConjecture.shortcutStep (16926659444736 * z + 614142856916) = 8463329722368 * z + 307071428458 := by
    intro z
    have hev : Even (16926659444736 * z + 614142856916) := by
      have hm : (16926659444736 * z + 614142856916) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 16926659444736 * z + 614142856916 = 2 * (8463329722368 * z + 307071428458) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T9 : ∀ z : ℕ, CollatzConjecture.shortcutStep (8463329722368 * z + 307071428458) = 4231664861184 * z + 153535714229 := by
    intro z
    have hev : Even (8463329722368 * z + 307071428458) := by
      have hm : (8463329722368 * z + 307071428458) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 8463329722368 * z + 307071428458 = 2 * (4231664861184 * z + 153535714229) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T10 : ∀ z : ℕ, CollatzConjecture.shortcutStep (4231664861184 * z + 153535714229) = 6347497291776 * z + 230303571344 := by
    intro z
    have hodd : Odd (4231664861184 * z + 153535714229) := by
      have hm : (4231664861184 * z + 153535714229) % 2 = 1 := by omega
      exact Nat.odd_iff.mpr hm
    have hne : ¬ Even (4231664861184 * z + 153535714229) := by
      rintro ⟨r, hr⟩
      obtain ⟨k, hk⟩ := hodd
      omega
    unfold CollatzConjecture.shortcutStep
    rw [if_neg hne, show 3 * (4231664861184 * z + 153535714229) + 1 = 2 * (6347497291776 * z + 230303571344) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T11 : ∀ z : ℕ, CollatzConjecture.shortcutStep (6347497291776 * z + 230303571344) = 3173748645888 * z + 115151785672 := by
    intro z
    have hev : Even (6347497291776 * z + 230303571344) := by
      have hm : (6347497291776 * z + 230303571344) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 6347497291776 * z + 230303571344 = 2 * (3173748645888 * z + 115151785672) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T12 : ∀ z : ℕ, CollatzConjecture.shortcutStep (3173748645888 * z + 115151785672) = 1586874322944 * z + 57575892836 := by
    intro z
    have hev : Even (3173748645888 * z + 115151785672) := by
      have hm : (3173748645888 * z + 115151785672) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 3173748645888 * z + 115151785672 = 2 * (1586874322944 * z + 57575892836) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T13 : ∀ z : ℕ, CollatzConjecture.shortcutStep (1586874322944 * z + 57575892836) = 793437161472 * z + 28787946418 := by
    intro z
    have hev : Even (1586874322944 * z + 57575892836) := by
      have hm : (1586874322944 * z + 57575892836) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 1586874322944 * z + 57575892836 = 2 * (793437161472 * z + 28787946418) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T14 : ∀ z : ℕ, CollatzConjecture.shortcutStep (793437161472 * z + 28787946418) = 396718580736 * z + 14393973209 := by
    intro z
    have hev : Even (793437161472 * z + 28787946418) := by
      have hm : (793437161472 * z + 28787946418) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 793437161472 * z + 28787946418 = 2 * (396718580736 * z + 14393973209) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T15 : ∀ z : ℕ, CollatzConjecture.shortcutStep (396718580736 * z + 14393973209) = 595077871104 * z + 21590959814 := by
    intro z
    have hodd : Odd (396718580736 * z + 14393973209) := by
      have hm : (396718580736 * z + 14393973209) % 2 = 1 := by omega
      exact Nat.odd_iff.mpr hm
    have hne : ¬ Even (396718580736 * z + 14393973209) := by
      rintro ⟨r, hr⟩
      obtain ⟨k, hk⟩ := hodd
      omega
    unfold CollatzConjecture.shortcutStep
    rw [if_neg hne, show 3 * (396718580736 * z + 14393973209) + 1 = 2 * (595077871104 * z + 21590959814) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T16 : ∀ z : ℕ, CollatzConjecture.shortcutStep (595077871104 * z + 21590959814) = 297538935552 * z + 10795479907 := by
    intro z
    have hev : Even (595077871104 * z + 21590959814) := by
      have hm : (595077871104 * z + 21590959814) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 595077871104 * z + 21590959814 = 2 * (297538935552 * z + 10795479907) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T17 : ∀ z : ℕ, CollatzConjecture.shortcutStep (297538935552 * z + 10795479907) = 446308403328 * z + 16193219861 := by
    intro z
    have hodd : Odd (297538935552 * z + 10795479907) := by
      have hm : (297538935552 * z + 10795479907) % 2 = 1 := by omega
      exact Nat.odd_iff.mpr hm
    have hne : ¬ Even (297538935552 * z + 10795479907) := by
      rintro ⟨r, hr⟩
      obtain ⟨k, hk⟩ := hodd
      omega
    unfold CollatzConjecture.shortcutStep
    rw [if_neg hne, show 3 * (297538935552 * z + 10795479907) + 1 = 2 * (446308403328 * z + 16193219861) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T18 : ∀ z : ℕ, CollatzConjecture.shortcutStep (446308403328 * z + 16193219861) = 669462604992 * z + 24289829792 := by
    intro z
    have hodd : Odd (446308403328 * z + 16193219861) := by
      have hm : (446308403328 * z + 16193219861) % 2 = 1 := by omega
      exact Nat.odd_iff.mpr hm
    have hne : ¬ Even (446308403328 * z + 16193219861) := by
      rintro ⟨r, hr⟩
      obtain ⟨k, hk⟩ := hodd
      omega
    unfold CollatzConjecture.shortcutStep
    rw [if_neg hne, show 3 * (446308403328 * z + 16193219861) + 1 = 2 * (669462604992 * z + 24289829792) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T19 : ∀ z : ℕ, CollatzConjecture.shortcutStep (669462604992 * z + 24289829792) = 334731302496 * z + 12144914896 := by
    intro z
    have hev : Even (669462604992 * z + 24289829792) := by
      have hm : (669462604992 * z + 24289829792) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 669462604992 * z + 24289829792 = 2 * (334731302496 * z + 12144914896) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T20 : ∀ z : ℕ, CollatzConjecture.shortcutStep (334731302496 * z + 12144914896) = 167365651248 * z + 6072457448 := by
    intro z
    have hev : Even (334731302496 * z + 12144914896) := by
      have hm : (334731302496 * z + 12144914896) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 334731302496 * z + 12144914896 = 2 * (167365651248 * z + 6072457448) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T21 : ∀ z : ℕ, CollatzConjecture.shortcutStep (167365651248 * z + 6072457448) = 83682825624 * z + 3036228724 := by
    intro z
    have hev : Even (167365651248 * z + 6072457448) := by
      have hm : (167365651248 * z + 6072457448) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 167365651248 * z + 6072457448 = 2 * (83682825624 * z + 3036228724) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T22 : ∀ z : ℕ, CollatzConjecture.shortcutStep (83682825624 * z + 3036228724) = 41841412812 * z + 1518114362 := by
    intro z
    have hev : Even (83682825624 * z + 3036228724) := by
      have hm : (83682825624 * z + 3036228724) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 83682825624 * z + 3036228724 = 2 * (41841412812 * z + 1518114362) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T23 : ∀ z : ℕ, CollatzConjecture.shortcutStep (41841412812 * z + 1518114362) = 20920706406 * z + 759057181 := by
    intro z
    have hev : Even (41841412812 * z + 1518114362) := by
      have hm : (41841412812 * z + 1518114362) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 41841412812 * z + 1518114362 = 2 * (20920706406 * z + 759057181) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T24 : ∀ z : ℕ, CollatzConjecture.shortcutStep (20920706406 * z + 759057181) = 31381059609 * z + 1138585772 := by
    intro z
    have hodd : Odd (20920706406 * z + 759057181) := by
      have hm : (20920706406 * z + 759057181) % 2 = 1 := by omega
      exact Nat.odd_iff.mpr hm
    have hne : ¬ Even (20920706406 * z + 759057181) := by
      rintro ⟨r, hr⟩
      obtain ⟨k, hk⟩ := hodd
      omega
    unfold CollatzConjecture.shortcutStep
    rw [if_neg hne, show 3 * (20920706406 * z + 759057181) + 1 = 2 * (31381059609 * z + 1138585772) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  rw [show (25:ℕ) = 24+1 from rfl, Function.iterate_succ_apply, T0, show (24:ℕ) = 23+1 from rfl, Function.iterate_succ_apply, T1, show (23:ℕ) = 22+1 from rfl, Function.iterate_succ_apply, T2, show (22:ℕ) = 21+1 from rfl, Function.iterate_succ_apply, T3, show (21:ℕ) = 20+1 from rfl, Function.iterate_succ_apply, T4, show (20:ℕ) = 19+1 from rfl, Function.iterate_succ_apply, T5, show (19:ℕ) = 18+1 from rfl, Function.iterate_succ_apply, T6, show (18:ℕ) = 17+1 from rfl, Function.iterate_succ_apply, T7, show (17:ℕ) = 16+1 from rfl, Function.iterate_succ_apply, T8, show (16:ℕ) = 15+1 from rfl, Function.iterate_succ_apply, T9, show (15:ℕ) = 14+1 from rfl, Function.iterate_succ_apply, T10, show (14:ℕ) = 13+1 from rfl, Function.iterate_succ_apply, T11, show (13:ℕ) = 12+1 from rfl, Function.iterate_succ_apply, T12, show (12:ℕ) = 11+1 from rfl, Function.iterate_succ_apply, T13, show (11:ℕ) = 10+1 from rfl, Function.iterate_succ_apply, T14, show (10:ℕ) = 9+1 from rfl, Function.iterate_succ_apply, T15, show (9:ℕ) = 8+1 from rfl, Function.iterate_succ_apply, T16, show (8:ℕ) = 7+1 from rfl, Function.iterate_succ_apply, T17, show (7:ℕ) = 6+1 from rfl, Function.iterate_succ_apply, T18, show (6:ℕ) = 5+1 from rfl, Function.iterate_succ_apply, T19, show (5:ℕ) = 4+1 from rfl, Function.iterate_succ_apply, T20, show (4:ℕ) = 3+1 from rfl, Function.iterate_succ_apply, T21, show (3:ℕ) = 2+1 from rfl, Function.iterate_succ_apply, T22, show (2:ℕ) = 1+1 from rfl, Function.iterate_succ_apply, T23, show (1:ℕ) = 0+1 from rfl, Function.iterate_succ_apply, T24, Function.iterate_zero_apply]

theorem armB1_up (z : ℕ) : CollatzConjecture.shortcutStep^[30] (570630428688384 * z + 20703943552193) = 282429536481 * z + 10247271943 := by
  have T0 : ∀ z : ℕ, CollatzConjecture.shortcutStep (570630428688384 * z + 20703943552193) = 855945643032576 * z + 31055915328290 := by
    intro z
    have hodd : Odd (570630428688384 * z + 20703943552193) := by
      have hm : (570630428688384 * z + 20703943552193) % 2 = 1 := by omega
      exact Nat.odd_iff.mpr hm
    have hne : ¬ Even (570630428688384 * z + 20703943552193) := by
      rintro ⟨r, hr⟩
      obtain ⟨k, hk⟩ := hodd
      omega
    unfold CollatzConjecture.shortcutStep
    rw [if_neg hne, show 3 * (570630428688384 * z + 20703943552193) + 1 = 2 * (855945643032576 * z + 31055915328290) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T1 : ∀ z : ℕ, CollatzConjecture.shortcutStep (855945643032576 * z + 31055915328290) = 427972821516288 * z + 15527957664145 := by
    intro z
    have hev : Even (855945643032576 * z + 31055915328290) := by
      have hm : (855945643032576 * z + 31055915328290) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 855945643032576 * z + 31055915328290 = 2 * (427972821516288 * z + 15527957664145) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T2 : ∀ z : ℕ, CollatzConjecture.shortcutStep (427972821516288 * z + 15527957664145) = 641959232274432 * z + 23291936496218 := by
    intro z
    have hodd : Odd (427972821516288 * z + 15527957664145) := by
      have hm : (427972821516288 * z + 15527957664145) % 2 = 1 := by omega
      exact Nat.odd_iff.mpr hm
    have hne : ¬ Even (427972821516288 * z + 15527957664145) := by
      rintro ⟨r, hr⟩
      obtain ⟨k, hk⟩ := hodd
      omega
    unfold CollatzConjecture.shortcutStep
    rw [if_neg hne, show 3 * (427972821516288 * z + 15527957664145) + 1 = 2 * (641959232274432 * z + 23291936496218) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T3 : ∀ z : ℕ, CollatzConjecture.shortcutStep (641959232274432 * z + 23291936496218) = 320979616137216 * z + 11645968248109 := by
    intro z
    have hev : Even (641959232274432 * z + 23291936496218) := by
      have hm : (641959232274432 * z + 23291936496218) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 641959232274432 * z + 23291936496218 = 2 * (320979616137216 * z + 11645968248109) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T4 : ∀ z : ℕ, CollatzConjecture.shortcutStep (320979616137216 * z + 11645968248109) = 481469424205824 * z + 17468952372164 := by
    intro z
    have hodd : Odd (320979616137216 * z + 11645968248109) := by
      have hm : (320979616137216 * z + 11645968248109) % 2 = 1 := by omega
      exact Nat.odd_iff.mpr hm
    have hne : ¬ Even (320979616137216 * z + 11645968248109) := by
      rintro ⟨r, hr⟩
      obtain ⟨k, hk⟩ := hodd
      omega
    unfold CollatzConjecture.shortcutStep
    rw [if_neg hne, show 3 * (320979616137216 * z + 11645968248109) + 1 = 2 * (481469424205824 * z + 17468952372164) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T5 : ∀ z : ℕ, CollatzConjecture.shortcutStep (481469424205824 * z + 17468952372164) = 240734712102912 * z + 8734476186082 := by
    intro z
    have hev : Even (481469424205824 * z + 17468952372164) := by
      have hm : (481469424205824 * z + 17468952372164) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 481469424205824 * z + 17468952372164 = 2 * (240734712102912 * z + 8734476186082) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T6 : ∀ z : ℕ, CollatzConjecture.shortcutStep (240734712102912 * z + 8734476186082) = 120367356051456 * z + 4367238093041 := by
    intro z
    have hev : Even (240734712102912 * z + 8734476186082) := by
      have hm : (240734712102912 * z + 8734476186082) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 240734712102912 * z + 8734476186082 = 2 * (120367356051456 * z + 4367238093041) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T7 : ∀ z : ℕ, CollatzConjecture.shortcutStep (120367356051456 * z + 4367238093041) = 180551034077184 * z + 6550857139562 := by
    intro z
    have hodd : Odd (120367356051456 * z + 4367238093041) := by
      have hm : (120367356051456 * z + 4367238093041) % 2 = 1 := by omega
      exact Nat.odd_iff.mpr hm
    have hne : ¬ Even (120367356051456 * z + 4367238093041) := by
      rintro ⟨r, hr⟩
      obtain ⟨k, hk⟩ := hodd
      omega
    unfold CollatzConjecture.shortcutStep
    rw [if_neg hne, show 3 * (120367356051456 * z + 4367238093041) + 1 = 2 * (180551034077184 * z + 6550857139562) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T8 : ∀ z : ℕ, CollatzConjecture.shortcutStep (180551034077184 * z + 6550857139562) = 90275517038592 * z + 3275428569781 := by
    intro z
    have hev : Even (180551034077184 * z + 6550857139562) := by
      have hm : (180551034077184 * z + 6550857139562) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 180551034077184 * z + 6550857139562 = 2 * (90275517038592 * z + 3275428569781) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T9 : ∀ z : ℕ, CollatzConjecture.shortcutStep (90275517038592 * z + 3275428569781) = 135413275557888 * z + 4913142854672 := by
    intro z
    have hodd : Odd (90275517038592 * z + 3275428569781) := by
      have hm : (90275517038592 * z + 3275428569781) % 2 = 1 := by omega
      exact Nat.odd_iff.mpr hm
    have hne : ¬ Even (90275517038592 * z + 3275428569781) := by
      rintro ⟨r, hr⟩
      obtain ⟨k, hk⟩ := hodd
      omega
    unfold CollatzConjecture.shortcutStep
    rw [if_neg hne, show 3 * (90275517038592 * z + 3275428569781) + 1 = 2 * (135413275557888 * z + 4913142854672) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T10 : ∀ z : ℕ, CollatzConjecture.shortcutStep (135413275557888 * z + 4913142854672) = 67706637778944 * z + 2456571427336 := by
    intro z
    have hev : Even (135413275557888 * z + 4913142854672) := by
      have hm : (135413275557888 * z + 4913142854672) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 135413275557888 * z + 4913142854672 = 2 * (67706637778944 * z + 2456571427336) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T11 : ∀ z : ℕ, CollatzConjecture.shortcutStep (67706637778944 * z + 2456571427336) = 33853318889472 * z + 1228285713668 := by
    intro z
    have hev : Even (67706637778944 * z + 2456571427336) := by
      have hm : (67706637778944 * z + 2456571427336) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 67706637778944 * z + 2456571427336 = 2 * (33853318889472 * z + 1228285713668) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T12 : ∀ z : ℕ, CollatzConjecture.shortcutStep (33853318889472 * z + 1228285713668) = 16926659444736 * z + 614142856834 := by
    intro z
    have hev : Even (33853318889472 * z + 1228285713668) := by
      have hm : (33853318889472 * z + 1228285713668) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 33853318889472 * z + 1228285713668 = 2 * (16926659444736 * z + 614142856834) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T13 : ∀ z : ℕ, CollatzConjecture.shortcutStep (16926659444736 * z + 614142856834) = 8463329722368 * z + 307071428417 := by
    intro z
    have hev : Even (16926659444736 * z + 614142856834) := by
      have hm : (16926659444736 * z + 614142856834) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 16926659444736 * z + 614142856834 = 2 * (8463329722368 * z + 307071428417) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T14 : ∀ z : ℕ, CollatzConjecture.shortcutStep (8463329722368 * z + 307071428417) = 12694994583552 * z + 460607142626 := by
    intro z
    have hodd : Odd (8463329722368 * z + 307071428417) := by
      have hm : (8463329722368 * z + 307071428417) % 2 = 1 := by omega
      exact Nat.odd_iff.mpr hm
    have hne : ¬ Even (8463329722368 * z + 307071428417) := by
      rintro ⟨r, hr⟩
      obtain ⟨k, hk⟩ := hodd
      omega
    unfold CollatzConjecture.shortcutStep
    rw [if_neg hne, show 3 * (8463329722368 * z + 307071428417) + 1 = 2 * (12694994583552 * z + 460607142626) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T15 : ∀ z : ℕ, CollatzConjecture.shortcutStep (12694994583552 * z + 460607142626) = 6347497291776 * z + 230303571313 := by
    intro z
    have hev : Even (12694994583552 * z + 460607142626) := by
      have hm : (12694994583552 * z + 460607142626) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 12694994583552 * z + 460607142626 = 2 * (6347497291776 * z + 230303571313) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T16 : ∀ z : ℕ, CollatzConjecture.shortcutStep (6347497291776 * z + 230303571313) = 9521245937664 * z + 345455356970 := by
    intro z
    have hodd : Odd (6347497291776 * z + 230303571313) := by
      have hm : (6347497291776 * z + 230303571313) % 2 = 1 := by omega
      exact Nat.odd_iff.mpr hm
    have hne : ¬ Even (6347497291776 * z + 230303571313) := by
      rintro ⟨r, hr⟩
      obtain ⟨k, hk⟩ := hodd
      omega
    unfold CollatzConjecture.shortcutStep
    rw [if_neg hne, show 3 * (6347497291776 * z + 230303571313) + 1 = 2 * (9521245937664 * z + 345455356970) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T17 : ∀ z : ℕ, CollatzConjecture.shortcutStep (9521245937664 * z + 345455356970) = 4760622968832 * z + 172727678485 := by
    intro z
    have hev : Even (9521245937664 * z + 345455356970) := by
      have hm : (9521245937664 * z + 345455356970) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 9521245937664 * z + 345455356970 = 2 * (4760622968832 * z + 172727678485) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T18 : ∀ z : ℕ, CollatzConjecture.shortcutStep (4760622968832 * z + 172727678485) = 7140934453248 * z + 259091517728 := by
    intro z
    have hodd : Odd (4760622968832 * z + 172727678485) := by
      have hm : (4760622968832 * z + 172727678485) % 2 = 1 := by omega
      exact Nat.odd_iff.mpr hm
    have hne : ¬ Even (4760622968832 * z + 172727678485) := by
      rintro ⟨r, hr⟩
      obtain ⟨k, hk⟩ := hodd
      omega
    unfold CollatzConjecture.shortcutStep
    rw [if_neg hne, show 3 * (4760622968832 * z + 172727678485) + 1 = 2 * (7140934453248 * z + 259091517728) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T19 : ∀ z : ℕ, CollatzConjecture.shortcutStep (7140934453248 * z + 259091517728) = 3570467226624 * z + 129545758864 := by
    intro z
    have hev : Even (7140934453248 * z + 259091517728) := by
      have hm : (7140934453248 * z + 259091517728) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 7140934453248 * z + 259091517728 = 2 * (3570467226624 * z + 129545758864) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T20 : ∀ z : ℕ, CollatzConjecture.shortcutStep (3570467226624 * z + 129545758864) = 1785233613312 * z + 64772879432 := by
    intro z
    have hev : Even (3570467226624 * z + 129545758864) := by
      have hm : (3570467226624 * z + 129545758864) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 3570467226624 * z + 129545758864 = 2 * (1785233613312 * z + 64772879432) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T21 : ∀ z : ℕ, CollatzConjecture.shortcutStep (1785233613312 * z + 64772879432) = 892616806656 * z + 32386439716 := by
    intro z
    have hev : Even (1785233613312 * z + 64772879432) := by
      have hm : (1785233613312 * z + 64772879432) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 1785233613312 * z + 64772879432 = 2 * (892616806656 * z + 32386439716) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T22 : ∀ z : ℕ, CollatzConjecture.shortcutStep (892616806656 * z + 32386439716) = 446308403328 * z + 16193219858 := by
    intro z
    have hev : Even (892616806656 * z + 32386439716) := by
      have hm : (892616806656 * z + 32386439716) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 892616806656 * z + 32386439716 = 2 * (446308403328 * z + 16193219858) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T23 : ∀ z : ℕ, CollatzConjecture.shortcutStep (446308403328 * z + 16193219858) = 223154201664 * z + 8096609929 := by
    intro z
    have hev : Even (446308403328 * z + 16193219858) := by
      have hm : (446308403328 * z + 16193219858) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 446308403328 * z + 16193219858 = 2 * (223154201664 * z + 8096609929) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T24 : ∀ z : ℕ, CollatzConjecture.shortcutStep (223154201664 * z + 8096609929) = 334731302496 * z + 12144914894 := by
    intro z
    have hodd : Odd (223154201664 * z + 8096609929) := by
      have hm : (223154201664 * z + 8096609929) % 2 = 1 := by omega
      exact Nat.odd_iff.mpr hm
    have hne : ¬ Even (223154201664 * z + 8096609929) := by
      rintro ⟨r, hr⟩
      obtain ⟨k, hk⟩ := hodd
      omega
    unfold CollatzConjecture.shortcutStep
    rw [if_neg hne, show 3 * (223154201664 * z + 8096609929) + 1 = 2 * (334731302496 * z + 12144914894) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T25 : ∀ z : ℕ, CollatzConjecture.shortcutStep (334731302496 * z + 12144914894) = 167365651248 * z + 6072457447 := by
    intro z
    have hev : Even (334731302496 * z + 12144914894) := by
      have hm : (334731302496 * z + 12144914894) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 334731302496 * z + 12144914894 = 2 * (167365651248 * z + 6072457447) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T26 : ∀ z : ℕ, CollatzConjecture.shortcutStep (167365651248 * z + 6072457447) = 251048476872 * z + 9108686171 := by
    intro z
    have hodd : Odd (167365651248 * z + 6072457447) := by
      have hm : (167365651248 * z + 6072457447) % 2 = 1 := by omega
      exact Nat.odd_iff.mpr hm
    have hne : ¬ Even (167365651248 * z + 6072457447) := by
      rintro ⟨r, hr⟩
      obtain ⟨k, hk⟩ := hodd
      omega
    unfold CollatzConjecture.shortcutStep
    rw [if_neg hne, show 3 * (167365651248 * z + 6072457447) + 1 = 2 * (251048476872 * z + 9108686171) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T27 : ∀ z : ℕ, CollatzConjecture.shortcutStep (251048476872 * z + 9108686171) = 376572715308 * z + 13663029257 := by
    intro z
    have hodd : Odd (251048476872 * z + 9108686171) := by
      have hm : (251048476872 * z + 9108686171) % 2 = 1 := by omega
      exact Nat.odd_iff.mpr hm
    have hne : ¬ Even (251048476872 * z + 9108686171) := by
      rintro ⟨r, hr⟩
      obtain ⟨k, hk⟩ := hodd
      omega
    unfold CollatzConjecture.shortcutStep
    rw [if_neg hne, show 3 * (251048476872 * z + 9108686171) + 1 = 2 * (376572715308 * z + 13663029257) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T28 : ∀ z : ℕ, CollatzConjecture.shortcutStep (376572715308 * z + 13663029257) = 564859072962 * z + 20494543886 := by
    intro z
    have hodd : Odd (376572715308 * z + 13663029257) := by
      have hm : (376572715308 * z + 13663029257) % 2 = 1 := by omega
      exact Nat.odd_iff.mpr hm
    have hne : ¬ Even (376572715308 * z + 13663029257) := by
      rintro ⟨r, hr⟩
      obtain ⟨k, hk⟩ := hodd
      omega
    unfold CollatzConjecture.shortcutStep
    rw [if_neg hne, show 3 * (376572715308 * z + 13663029257) + 1 = 2 * (564859072962 * z + 20494543886) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T29 : ∀ z : ℕ, CollatzConjecture.shortcutStep (564859072962 * z + 20494543886) = 282429536481 * z + 10247271943 := by
    intro z
    have hev : Even (564859072962 * z + 20494543886) := by
      have hm : (564859072962 * z + 20494543886) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 564859072962 * z + 20494543886 = 2 * (282429536481 * z + 10247271943) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  rw [show (30:ℕ) = 29+1 from rfl, Function.iterate_succ_apply, T0, show (29:ℕ) = 28+1 from rfl, Function.iterate_succ_apply, T1, show (28:ℕ) = 27+1 from rfl, Function.iterate_succ_apply, T2, show (27:ℕ) = 26+1 from rfl, Function.iterate_succ_apply, T3, show (26:ℕ) = 25+1 from rfl, Function.iterate_succ_apply, T4, show (25:ℕ) = 24+1 from rfl, Function.iterate_succ_apply, T5, show (24:ℕ) = 23+1 from rfl, Function.iterate_succ_apply, T6, show (23:ℕ) = 22+1 from rfl, Function.iterate_succ_apply, T7, show (22:ℕ) = 21+1 from rfl, Function.iterate_succ_apply, T8, show (21:ℕ) = 20+1 from rfl, Function.iterate_succ_apply, T9, show (20:ℕ) = 19+1 from rfl, Function.iterate_succ_apply, T10, show (19:ℕ) = 18+1 from rfl, Function.iterate_succ_apply, T11, show (18:ℕ) = 17+1 from rfl, Function.iterate_succ_apply, T12, show (17:ℕ) = 16+1 from rfl, Function.iterate_succ_apply, T13, show (16:ℕ) = 15+1 from rfl, Function.iterate_succ_apply, T14, show (15:ℕ) = 14+1 from rfl, Function.iterate_succ_apply, T15, show (14:ℕ) = 13+1 from rfl, Function.iterate_succ_apply, T16, show (13:ℕ) = 12+1 from rfl, Function.iterate_succ_apply, T17, show (12:ℕ) = 11+1 from rfl, Function.iterate_succ_apply, T18, show (11:ℕ) = 10+1 from rfl, Function.iterate_succ_apply, T19, show (10:ℕ) = 9+1 from rfl, Function.iterate_succ_apply, T20, show (9:ℕ) = 8+1 from rfl, Function.iterate_succ_apply, T21, show (8:ℕ) = 7+1 from rfl, Function.iterate_succ_apply, T22, show (7:ℕ) = 6+1 from rfl, Function.iterate_succ_apply, T23, show (6:ℕ) = 5+1 from rfl, Function.iterate_succ_apply, T24, show (5:ℕ) = 4+1 from rfl, Function.iterate_succ_apply, T25, show (4:ℕ) = 3+1 from rfl, Function.iterate_succ_apply, T26, show (3:ℕ) = 2+1 from rfl, Function.iterate_succ_apply, T27, show (2:ℕ) = 1+1 from rfl, Function.iterate_succ_apply, T28, show (1:ℕ) = 0+1 from rfl, Function.iterate_succ_apply, T29, Function.iterate_zero_apply]

theorem armD1_up (z : ℕ) : CollatzConjecture.shortcutStep^[25] (481469424205824 * z + 17468952374465) = 282429536481 * z + 10247271943 := by
  have T0 : ∀ z : ℕ, CollatzConjecture.shortcutStep (481469424205824 * z + 17468952374465) = 722204136308736 * z + 26203428561698 := by
    intro z
    have hodd : Odd (481469424205824 * z + 17468952374465) := by
      have hm : (481469424205824 * z + 17468952374465) % 2 = 1 := by omega
      exact Nat.odd_iff.mpr hm
    have hne : ¬ Even (481469424205824 * z + 17468952374465) := by
      rintro ⟨r, hr⟩
      obtain ⟨k, hk⟩ := hodd
      omega
    unfold CollatzConjecture.shortcutStep
    rw [if_neg hne, show 3 * (481469424205824 * z + 17468952374465) + 1 = 2 * (722204136308736 * z + 26203428561698) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T1 : ∀ z : ℕ, CollatzConjecture.shortcutStep (722204136308736 * z + 26203428561698) = 361102068154368 * z + 13101714280849 := by
    intro z
    have hev : Even (722204136308736 * z + 26203428561698) := by
      have hm : (722204136308736 * z + 26203428561698) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 722204136308736 * z + 26203428561698 = 2 * (361102068154368 * z + 13101714280849) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T2 : ∀ z : ℕ, CollatzConjecture.shortcutStep (361102068154368 * z + 13101714280849) = 541653102231552 * z + 19652571421274 := by
    intro z
    have hodd : Odd (361102068154368 * z + 13101714280849) := by
      have hm : (361102068154368 * z + 13101714280849) % 2 = 1 := by omega
      exact Nat.odd_iff.mpr hm
    have hne : ¬ Even (361102068154368 * z + 13101714280849) := by
      rintro ⟨r, hr⟩
      obtain ⟨k, hk⟩ := hodd
      omega
    unfold CollatzConjecture.shortcutStep
    rw [if_neg hne, show 3 * (361102068154368 * z + 13101714280849) + 1 = 2 * (541653102231552 * z + 19652571421274) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T3 : ∀ z : ℕ, CollatzConjecture.shortcutStep (541653102231552 * z + 19652571421274) = 270826551115776 * z + 9826285710637 := by
    intro z
    have hev : Even (541653102231552 * z + 19652571421274) := by
      have hm : (541653102231552 * z + 19652571421274) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 541653102231552 * z + 19652571421274 = 2 * (270826551115776 * z + 9826285710637) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T4 : ∀ z : ℕ, CollatzConjecture.shortcutStep (270826551115776 * z + 9826285710637) = 406239826673664 * z + 14739428565956 := by
    intro z
    have hodd : Odd (270826551115776 * z + 9826285710637) := by
      have hm : (270826551115776 * z + 9826285710637) % 2 = 1 := by omega
      exact Nat.odd_iff.mpr hm
    have hne : ¬ Even (270826551115776 * z + 9826285710637) := by
      rintro ⟨r, hr⟩
      obtain ⟨k, hk⟩ := hodd
      omega
    unfold CollatzConjecture.shortcutStep
    rw [if_neg hne, show 3 * (270826551115776 * z + 9826285710637) + 1 = 2 * (406239826673664 * z + 14739428565956) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T5 : ∀ z : ℕ, CollatzConjecture.shortcutStep (406239826673664 * z + 14739428565956) = 203119913336832 * z + 7369714282978 := by
    intro z
    have hev : Even (406239826673664 * z + 14739428565956) := by
      have hm : (406239826673664 * z + 14739428565956) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 406239826673664 * z + 14739428565956 = 2 * (203119913336832 * z + 7369714282978) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T6 : ∀ z : ℕ, CollatzConjecture.shortcutStep (203119913336832 * z + 7369714282978) = 101559956668416 * z + 3684857141489 := by
    intro z
    have hev : Even (203119913336832 * z + 7369714282978) := by
      have hm : (203119913336832 * z + 7369714282978) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 203119913336832 * z + 7369714282978 = 2 * (101559956668416 * z + 3684857141489) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T7 : ∀ z : ℕ, CollatzConjecture.shortcutStep (101559956668416 * z + 3684857141489) = 152339935002624 * z + 5527285712234 := by
    intro z
    have hodd : Odd (101559956668416 * z + 3684857141489) := by
      have hm : (101559956668416 * z + 3684857141489) % 2 = 1 := by omega
      exact Nat.odd_iff.mpr hm
    have hne : ¬ Even (101559956668416 * z + 3684857141489) := by
      rintro ⟨r, hr⟩
      obtain ⟨k, hk⟩ := hodd
      omega
    unfold CollatzConjecture.shortcutStep
    rw [if_neg hne, show 3 * (101559956668416 * z + 3684857141489) + 1 = 2 * (152339935002624 * z + 5527285712234) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T8 : ∀ z : ℕ, CollatzConjecture.shortcutStep (152339935002624 * z + 5527285712234) = 76169967501312 * z + 2763642856117 := by
    intro z
    have hev : Even (152339935002624 * z + 5527285712234) := by
      have hm : (152339935002624 * z + 5527285712234) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 152339935002624 * z + 5527285712234 = 2 * (76169967501312 * z + 2763642856117) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T9 : ∀ z : ℕ, CollatzConjecture.shortcutStep (76169967501312 * z + 2763642856117) = 114254951251968 * z + 4145464284176 := by
    intro z
    have hodd : Odd (76169967501312 * z + 2763642856117) := by
      have hm : (76169967501312 * z + 2763642856117) % 2 = 1 := by omega
      exact Nat.odd_iff.mpr hm
    have hne : ¬ Even (76169967501312 * z + 2763642856117) := by
      rintro ⟨r, hr⟩
      obtain ⟨k, hk⟩ := hodd
      omega
    unfold CollatzConjecture.shortcutStep
    rw [if_neg hne, show 3 * (76169967501312 * z + 2763642856117) + 1 = 2 * (114254951251968 * z + 4145464284176) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T10 : ∀ z : ℕ, CollatzConjecture.shortcutStep (114254951251968 * z + 4145464284176) = 57127475625984 * z + 2072732142088 := by
    intro z
    have hev : Even (114254951251968 * z + 4145464284176) := by
      have hm : (114254951251968 * z + 4145464284176) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 114254951251968 * z + 4145464284176 = 2 * (57127475625984 * z + 2072732142088) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T11 : ∀ z : ℕ, CollatzConjecture.shortcutStep (57127475625984 * z + 2072732142088) = 28563737812992 * z + 1036366071044 := by
    intro z
    have hev : Even (57127475625984 * z + 2072732142088) := by
      have hm : (57127475625984 * z + 2072732142088) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 57127475625984 * z + 2072732142088 = 2 * (28563737812992 * z + 1036366071044) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T12 : ∀ z : ℕ, CollatzConjecture.shortcutStep (28563737812992 * z + 1036366071044) = 14281868906496 * z + 518183035522 := by
    intro z
    have hev : Even (28563737812992 * z + 1036366071044) := by
      have hm : (28563737812992 * z + 1036366071044) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 28563737812992 * z + 1036366071044 = 2 * (14281868906496 * z + 518183035522) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T13 : ∀ z : ℕ, CollatzConjecture.shortcutStep (14281868906496 * z + 518183035522) = 7140934453248 * z + 259091517761 := by
    intro z
    have hev : Even (14281868906496 * z + 518183035522) := by
      have hm : (14281868906496 * z + 518183035522) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 14281868906496 * z + 518183035522 = 2 * (7140934453248 * z + 259091517761) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T14 : ∀ z : ℕ, CollatzConjecture.shortcutStep (7140934453248 * z + 259091517761) = 10711401679872 * z + 388637276642 := by
    intro z
    have hodd : Odd (7140934453248 * z + 259091517761) := by
      have hm : (7140934453248 * z + 259091517761) % 2 = 1 := by omega
      exact Nat.odd_iff.mpr hm
    have hne : ¬ Even (7140934453248 * z + 259091517761) := by
      rintro ⟨r, hr⟩
      obtain ⟨k, hk⟩ := hodd
      omega
    unfold CollatzConjecture.shortcutStep
    rw [if_neg hne, show 3 * (7140934453248 * z + 259091517761) + 1 = 2 * (10711401679872 * z + 388637276642) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T15 : ∀ z : ℕ, CollatzConjecture.shortcutStep (10711401679872 * z + 388637276642) = 5355700839936 * z + 194318638321 := by
    intro z
    have hev : Even (10711401679872 * z + 388637276642) := by
      have hm : (10711401679872 * z + 388637276642) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 10711401679872 * z + 388637276642 = 2 * (5355700839936 * z + 194318638321) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T16 : ∀ z : ℕ, CollatzConjecture.shortcutStep (5355700839936 * z + 194318638321) = 8033551259904 * z + 291477957482 := by
    intro z
    have hodd : Odd (5355700839936 * z + 194318638321) := by
      have hm : (5355700839936 * z + 194318638321) % 2 = 1 := by omega
      exact Nat.odd_iff.mpr hm
    have hne : ¬ Even (5355700839936 * z + 194318638321) := by
      rintro ⟨r, hr⟩
      obtain ⟨k, hk⟩ := hodd
      omega
    unfold CollatzConjecture.shortcutStep
    rw [if_neg hne, show 3 * (5355700839936 * z + 194318638321) + 1 = 2 * (8033551259904 * z + 291477957482) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T17 : ∀ z : ℕ, CollatzConjecture.shortcutStep (8033551259904 * z + 291477957482) = 4016775629952 * z + 145738978741 := by
    intro z
    have hev : Even (8033551259904 * z + 291477957482) := by
      have hm : (8033551259904 * z + 291477957482) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 8033551259904 * z + 291477957482 = 2 * (4016775629952 * z + 145738978741) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T18 : ∀ z : ℕ, CollatzConjecture.shortcutStep (4016775629952 * z + 145738978741) = 6025163444928 * z + 218608468112 := by
    intro z
    have hodd : Odd (4016775629952 * z + 145738978741) := by
      have hm : (4016775629952 * z + 145738978741) % 2 = 1 := by omega
      exact Nat.odd_iff.mpr hm
    have hne : ¬ Even (4016775629952 * z + 145738978741) := by
      rintro ⟨r, hr⟩
      obtain ⟨k, hk⟩ := hodd
      omega
    unfold CollatzConjecture.shortcutStep
    rw [if_neg hne, show 3 * (4016775629952 * z + 145738978741) + 1 = 2 * (6025163444928 * z + 218608468112) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T19 : ∀ z : ℕ, CollatzConjecture.shortcutStep (6025163444928 * z + 218608468112) = 3012581722464 * z + 109304234056 := by
    intro z
    have hev : Even (6025163444928 * z + 218608468112) := by
      have hm : (6025163444928 * z + 218608468112) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 6025163444928 * z + 218608468112 = 2 * (3012581722464 * z + 109304234056) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T20 : ∀ z : ℕ, CollatzConjecture.shortcutStep (3012581722464 * z + 109304234056) = 1506290861232 * z + 54652117028 := by
    intro z
    have hev : Even (3012581722464 * z + 109304234056) := by
      have hm : (3012581722464 * z + 109304234056) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 3012581722464 * z + 109304234056 = 2 * (1506290861232 * z + 54652117028) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T21 : ∀ z : ℕ, CollatzConjecture.shortcutStep (1506290861232 * z + 54652117028) = 753145430616 * z + 27326058514 := by
    intro z
    have hev : Even (1506290861232 * z + 54652117028) := by
      have hm : (1506290861232 * z + 54652117028) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 1506290861232 * z + 54652117028 = 2 * (753145430616 * z + 27326058514) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T22 : ∀ z : ℕ, CollatzConjecture.shortcutStep (753145430616 * z + 27326058514) = 376572715308 * z + 13663029257 := by
    intro z
    have hev : Even (753145430616 * z + 27326058514) := by
      have hm : (753145430616 * z + 27326058514) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 753145430616 * z + 27326058514 = 2 * (376572715308 * z + 13663029257) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T23 : ∀ z : ℕ, CollatzConjecture.shortcutStep (376572715308 * z + 13663029257) = 564859072962 * z + 20494543886 := by
    intro z
    have hodd : Odd (376572715308 * z + 13663029257) := by
      have hm : (376572715308 * z + 13663029257) % 2 = 1 := by omega
      exact Nat.odd_iff.mpr hm
    have hne : ¬ Even (376572715308 * z + 13663029257) := by
      rintro ⟨r, hr⟩
      obtain ⟨k, hk⟩ := hodd
      omega
    unfold CollatzConjecture.shortcutStep
    rw [if_neg hne, show 3 * (376572715308 * z + 13663029257) + 1 = 2 * (564859072962 * z + 20494543886) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T24 : ∀ z : ℕ, CollatzConjecture.shortcutStep (564859072962 * z + 20494543886) = 282429536481 * z + 10247271943 := by
    intro z
    have hev : Even (564859072962 * z + 20494543886) := by
      have hm : (564859072962 * z + 20494543886) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 564859072962 * z + 20494543886 = 2 * (282429536481 * z + 10247271943) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  rw [show (25:ℕ) = 24+1 from rfl, Function.iterate_succ_apply, T0, show (24:ℕ) = 23+1 from rfl, Function.iterate_succ_apply, T1, show (23:ℕ) = 22+1 from rfl, Function.iterate_succ_apply, T2, show (22:ℕ) = 21+1 from rfl, Function.iterate_succ_apply, T3, show (21:ℕ) = 20+1 from rfl, Function.iterate_succ_apply, T4, show (20:ℕ) = 19+1 from rfl, Function.iterate_succ_apply, T5, show (19:ℕ) = 18+1 from rfl, Function.iterate_succ_apply, T6, show (18:ℕ) = 17+1 from rfl, Function.iterate_succ_apply, T7, show (17:ℕ) = 16+1 from rfl, Function.iterate_succ_apply, T8, show (16:ℕ) = 15+1 from rfl, Function.iterate_succ_apply, T9, show (15:ℕ) = 14+1 from rfl, Function.iterate_succ_apply, T10, show (14:ℕ) = 13+1 from rfl, Function.iterate_succ_apply, T11, show (13:ℕ) = 12+1 from rfl, Function.iterate_succ_apply, T12, show (12:ℕ) = 11+1 from rfl, Function.iterate_succ_apply, T13, show (11:ℕ) = 10+1 from rfl, Function.iterate_succ_apply, T14, show (10:ℕ) = 9+1 from rfl, Function.iterate_succ_apply, T15, show (9:ℕ) = 8+1 from rfl, Function.iterate_succ_apply, T16, show (8:ℕ) = 7+1 from rfl, Function.iterate_succ_apply, T17, show (7:ℕ) = 6+1 from rfl, Function.iterate_succ_apply, T18, show (6:ℕ) = 5+1 from rfl, Function.iterate_succ_apply, T19, show (5:ℕ) = 4+1 from rfl, Function.iterate_succ_apply, T20, show (4:ℕ) = 3+1 from rfl, Function.iterate_succ_apply, T21, show (3:ℕ) = 2+1 from rfl, Function.iterate_succ_apply, T22, show (2:ℕ) = 1+1 from rfl, Function.iterate_succ_apply, T23, show (1:ℕ) = 0+1 from rfl, Function.iterate_succ_apply, T24, Function.iterate_zero_apply]

theorem foot_B1 (z : ℕ) : CollatzConjecture.Row314FootRank.Foot (63403380965376 * z + 2300438172466) := by
  refine ⟨CollatzConjecture.Row314FootRank.b243_97,
    CollatzConjecture.Row314FootRank.CompanionBook.of243_97,
    ⟨⟨105698098, 75497472⟩, 23, false⟩, ?_, ?_⟩
  · simp [CollatzConjecture.Row314FootRank.b243_97]
  · dsimp only
    omega


theorem foot_D1 (z : ℕ) : CollatzConjecture.Row314FootRank.Foot (53496602689536 * z + 1940994708274) := by
  refine ⟨CollatzConjecture.Row314FootRank.b243_97,
    CollatzConjecture.Row314FootRank.CompanionBook.of243_97,
    ⟨⟨105698098, 75497472⟩, 23, false⟩, ?_, ?_⟩
  · simp [CollatzConjecture.Row314FootRank.b243_97]
  · dsimp only
    omega


theorem not_raised_B1 (z : ℕ) :
    ¬ CollatzConjecture.Row314OwnThreeFourFive.Raised (63403380965376 * z + 2300438172466) := by
  unfold CollatzConjecture.Row314OwnThreeFourFive.Raised
  simp only [not_or]
  exact ⟨by omega, by omega, by omega, by omega⟩


theorem not_raised_D1 (z : ℕ) :
    ¬ CollatzConjecture.Row314OwnThreeFourFive.Raised (53496602689536 * z + 1940994708274) := by
  unfold CollatzConjecture.Row314OwnThreeFourFive.Raised
  simp only [not_or]
  exact ⟨by omega, by omega, by omega, by omega⟩


theorem not_called_1 (z : ℕ) :
    ¬ CollatzConjecture.Row314FootCallerCheap.Called (63403380965376 * z + 2300438172466) := by
  intro hcall
  obtain ⟨F, gs, hp, g, hg, t, hfoot, hb⟩ := hcall
  cases hp with
  | of243_123 =>
      rw [show CollatzConjecture.Row314JointCheap.book243_123 = [⟨⟨116486627122,77309411328⟩,33,false⟩,⟨⟨43682485042,28991029248⟩,30,false⟩,⟨⟨1397839523122,927712935936⟩,35,true⟩,⟨⟨698919761458,463856467968⟩,34,true⟩,⟨⟨4193518569778,2783138807808⟩,35,true⟩,⟨⟨767856178,509607936⟩,21,false⟩,⟨⟨10614843822898,7044820107264⟩,30,false⟩,⟨⟨21841242418,14495514624⟩,29,true⟩,⟨⟨2358854189362,1565515579392⟩,31,true⟩,⟨⟨10920621106,7247757312⟩,28,false⟩,⟨⟨232973249842,154618822656⟩,34,true⟩,⟨⟨1572569434162,1043677052928⟩,32,false⟩,⟨⟨1048379622706,695784701952⟩,33,false⟩,⟨⟨24571397170,16307453952⟩,26,true⟩,⟨⟨116486620210,77309411328⟩,33,false⟩,⟨⟨232973226802,154618822656⟩,34,false⟩,⟨⟨73714185010,48922361856⟩,26,true⟩,⟨⟨116486613298,77309411328⟩,33,true⟩] from rfl] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of729_13 =>
      rw [show CollatzConjecture.Row314JointCheap.book729_13 = [⟨⟨614868274,603979776⟩,26,false⟩,⟨⟨378201634354,371504185344⟩,21,true⟩,⟨⟨9562431446578,9393093476352⟩,32,false⟩,⟨⟨8499939063346,8349416423424⟩,35,true⟩,⟨⟨172123766032690,169075682574336⟩,33,false⟩,⟨⟨12749908593970,12524124635136⟩,34,false⟩,⟨⟨531246191410,521838526464⟩,31,true⟩,⟨⟨78703137586,77309411328⟩,33,false⟩,⟨⟨583644466,573308928⟩,18,false⟩,⟨⟨132811540786,130459631616⟩,29,true⟩] from rfl] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of729_48 =>
      rw [show CollatzConjecture.Row314JointCheap.book729_48 = [⟨⟨160966450,150994944⟩,24,false⟩,⟨⟨208612521010,195689447424⟩,28,true⟩,⟨⟨417225042226,391378894848⟩,29,false⟩,⟨⟨329659291954,309237645312⟩,35,false⟩,⟨⟨139075020082,130459631616⟩,29,false⟩,⟨⟨5794792498,5435817984⟩,26,true⟩,⟨⟨23179170610,21743271936⟩,28,false⟩,⟨⟨61811121970,57982058496⟩,31,true⟩] from rfl] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of729_67 =>
      rw [show CollatzConjecture.Row314JointCheap.book729_67 = [⟨⟨3957645106,3623878656⟩,27,false⟩,⟨⟨1484116786,1358954496⟩,24,false⟩,⟨⟨189966942514,173946175488⟩,31,false⟩,⟨⟨1519735541554,1391569403904⟩,34,true⟩,⟨⟨2885122946098,2641807540224⟩,27,false⟩,⟨⟨42214876210,38654705664⟩,32,true⟩] from rfl] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of729_76 =>
      rw [show CollatzConjecture.Row314JointCheap.book729_76 = [⟨⟨5211442,4718592⟩,19,false⟩,⟨⟨341536923442,309237645312⟩,35,false⟩,⟨⟨5835478528306,5283615080448⟩,28,false⟩,⟨⟨82993472402482,75144747810816⟩,35,false⟩,⟨⟨384229038898,347892350976⟩,32,true⟩,⟨⟨170768461618,154618822656⟩,34,false⟩,⟨⟨128076346162,115964116992⟩,32,false⟩,⟨⟨1458869635378,1320903770112⟩,26,true⟩,⟨⟨2917739270962,2641807540224⟩,27,true⟩,⟨⟨31122552227122,28179280429056⟩,32,true⟩,⟨⟨2305374239026,2087354105856⟩,33,true⟩,⟨⟨3458061360946,3131031158784⟩,32,true⟩,⟨⟨9005368114,8153726976⟩,25,false⟩,⟨⟨4502683954,4076863488⟩,24,false⟩,⟨⟨384229031986,347892350976⟩,32,true⟩,⟨⟨62537266,56623104⟩,21,false⟩] from rfl] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of729_87 =>
      rw [show CollatzConjecture.Row314JointCheap.book729_87 = [⟨⟨338088754,301989888⟩,25,false⟩,⟨⟨346202901298,309237645312⟩,35,false⟩,⟨⟨438163047730,391378894848⟩,29,true⟩,⟨⟨876326095666,782757789696⟩,30,true⟩,⟨⟨389478260530,347892350976⟩,32,false⟩,⟨⟨438163043122,391378894848⟩,29,true⟩,⟨⟨97369564978,86973087744⟩,30,false⟩,⟨⟨1168434779698,1043677052928⟩,32,true⟩,⟨⟨1314489127474,1174136684544⟩,29,false⟩,⟨⟨20538892594,18345885696⟩,23,false⟩,⟨⟨7010608665394,6262062317568⟩,33,false⟩,⟨⟨89837116120882,80244904034304⟩,24,true⟩,⟨⟨1752652166194,1565515579392⟩,31,false⟩,⟨⟨70982412730930,63403380965376⟩,30,false⟩,⟨⟨1168434777394,1043677052928⟩,32,false⟩,⟨⟨48684782386,43486543872⟩,29,true⟩] from rfl] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of729_90 =>
      rw [show CollatzConjecture.Row314JointCheap.book729_90 = [⟨⟨42416434,37748736⟩,22,false⟩] from rfl] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of729_114 =>
      rw [show CollatzConjecture.Row314JointCheap.book729_114 = [⟨⟨130977586,113246208⟩,22,false⟩] from rfl] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of729_131 =>
      rw [show CollatzConjecture.Row314JointCheap.book729_131 = [⟨⟨22804217650,19327352832⟩,31,false⟩,⟨⟨51309489970,43486543872⟩,29,true⟩,⟨⟨230892705586,195689447424⟩,28,true⟩,⟨⟨17103163186,14495514624⟩,29,true⟩,⟨⟨11402108722,9663676416⟩,30,false⟩,⟨⟨5701054258,4831838208⟩,29,false⟩,⟨⟨1641903611698,1391569403904⟩,34,false⟩,⟨⟨820951805746,695784701952⟩,33,false⟩,⟨⟨265988385072946,225434243432448⟩,35,false⟩,⟨⟨1753341405490,1486016741376⟩,23,true⟩,⟨⟨10823095090,9172942848⟩,22,true⟩] from rfl] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of729_170 =>
      rw [show CollatzConjecture.Row314JointCheap.book729_170 = [⟨⟨34919218,28311552⟩,20,false⟩] from rfl] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of729_185 =>
      rw [show CollatzConjecture.Row314JointCheap.book729_185 = [⟨⟨3029483314,2415919104⟩,28,false⟩,⟨⟨70671786785074,56358560858112⟩,33,false⟩,⟨⟨141343573570354,112717121716224⟩,34,false⟩,⟨⟨23557262261554,18786186952704⟩,33,true⟩,⟨⟨6625480011058,5283615080448⟩,28,true⟩,⟨⟨276061667122,220150628352⟩,25,true⟩,⟨⟨145415208754,115964116992⟩,32,false⟩,⟨⟨207046264114,165112971264⟩,23,true⟩,⟨⟨31409685107506,25048249270272⟩,35,true⟩,⟨⟨22360996527922,17832200896512⟩,25,false⟩,⟨⟨318023061730354,253613523861504⟩,32,false⟩,⟨⟨245388164914,195689447424⟩,28,true⟩,⟨⟨290830429234,231928233984⟩,33,true⟩,⟨⟨981552697138,782757789696⟩,30,false⟩,⟨⟨89443989533746,71328803586048⟩,27,false⟩,⟨⟨212015382598450,169075682574336⟩,33,true⟩,⟨⟨290830426930,231928233984⟩,33,false⟩,⟨⟨1308736921906,1043677052928⟩,32,false⟩,⟨⟨94229058378034,75144747810816⟩,35,false⟩,⟨⟨1163321708338,927712935936⟩,35,true⟩,⟨⟨436245663538,347892350976⟩,32,true⟩] from rfl] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of729_212 =>
      rw [show CollatzConjecture.Row314JointCheap.book729_212 = [⟨⟨24366898,18874368⟩,21,false⟩,⟨⟨1197681861682,927712935936⟩,35,false⟩,⟨⟨291036692385586,225434243432448⟩,35,false⟩,⟨⟨24253057702450,18786186952704⟩,33,true⟩,⟨⟨6821172479026,5283615080448⟩,28,true⟩,⟨⟨1347392095282,1043677052928⟩,32,true⟩,⟨⟨37427558194,28991029248⟩,30,true⟩] from rfl] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of729_218 =>
      rw [show CollatzConjecture.Row314JointCheap.book729_218 = [⟨⟨2354134834,1811939328⟩,26,false⟩,⟨⟨1986301234,1528823808⟩,21,false⟩,⟨⟨112998470194,86973087744⟩,30,false⟩,⟨⟨24407669567026,18786186952704⟩,33,false⟩,⟨⟨602658507826,463856467968⟩,34,true⟩,⟨⟨4067944929586,3131031158784⟩,32,false⟩,⟨⟨451993881394,347892350976⟩,32,true⟩,⟨⟨225996935986,173946175488⟩,31,false⟩,⟨⟨100443082546,77309411328⟩,33,false⟩,⟨⟨1355981614642,1043677052928⟩,32,true⟩,⟨⟨97630676255026,75144747810816⟩,35,true⟩,⟨⟨75332311858,57982058496⟩,31,false⟩,⟨⟨2033972416306,1565515579392⟩,31,false⟩,⟨⟨1144109484082,880602513408⟩,27,true⟩,⟨⟨90500847922,69657034752⟩,17,true⟩,⟨⟨10296985365298,7925422620672⟩,27,true⟩,⟨⟨13729313820466,10567230160896⟩,29,true⟩,⟨⟨50221541170,38654705664⟩,32,true⟩] from rfl] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of729_220 =>
      rw [show CollatzConjecture.Row314JointCheap.book729_220 = [⟨⟨12287026,9437184⟩,20,false⟩,⟨⟨150982838578,115964116992⟩,32,false⟩,⟨⟨663498802,509607936⟩,21,true⟩,⟨⟨786368818,603979776⟩,26,false⟩] from rfl] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of729_222 =>
      rw [show CollatzConjecture.Row314JointCheap.book729_222 = [⟨⟨50433638194,38654705664⟩,32,false⟩,⟨⟨151300914994,115964116992⟩,32,true⟩] from rfl] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of729_256 =>
      rw [show CollatzConjecture.Row314JointCheap.book729_256 = [⟨⟨13059117874,9663676416⟩,30,false⟩,⟨⟨470128243762,347892350976⟩,32,false⟩,⟨⟨4131986482,3057647616⟩,22,false⟩,⟨⟨6529558834,4831838208⟩,29,true⟩,⟨⟨313418831410,231928233984⟩,33,true⟩,⟨⟨74375757874,55037657088⟩,23,true⟩,⟨⟨26118235954,19327352832⟩,31,true⟩,⟨⟨470128250674,347892350976⟩,32,true⟩,⟨⟨14280145617970,10567230160896⟩,29,false⟩,⟨⟨940256501554,695784701952⟩,33,true⟩,⟨⟨132223573810,97844723712⟩,27,false⟩,⟨⟨3173365771570,2348273369088⟩,30,true⟩,⟨⟨228482335553842,169075682574336⟩,33,false⟩,⟨⟨33849234897202,25048249270272⟩,35,true⟩,⟨⟨8462308722994,6262062317568⟩,33,false⟩,⟨⟨1880513049394,1391569403904⟩,34,false⟩,⟨⟨626837681458,463856467968⟩,34,false⟩,⟨⟨44074524466,32614907904⟩,27,true⟩] from rfl] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of729_259 =>
      rw [show CollatzConjecture.Row314JointCheap.book729_259 = [⟨⟨6549442354,4831838208⟩,29,false⟩,⟨⟨419164312114,309237645312⟩,35,true⟩,⟨⟨7368122674,5435817984⟩,26,true⟩,⟨⟨12732116071474,9393093476352⟩,32,false⟩,⟨⟨9824163634,7247757312⟩,28,true⟩] from rfl] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of729_357 =>
      rw [show CollatzConjecture.Row314JointCheap.book729_357 = [⟨⟨55480114,113246208⟩,22,false⟩] from rfl] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of729_413 =>
      rw [show CollatzConjecture.Row314JointCheap.book729_413 = [⟨⟨16044850,28311552⟩,20,false⟩] from rfl] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of729_548 =>
      rw [show CollatzConjecture.Row314JointCheap.book729_548 = [⟨⟨8266546,4718592⟩,19,false⟩] from rfl] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of729_600 =>
      rw [show CollatzConjecture.Row314JointCheap.book729_600 = [⟨⟨93228850,113246208⟩,22,false⟩] from rfl] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of729_653 =>
      rw [show CollatzConjecture.Row314JointCheap.book729_653 = [⟨⟨36643553074,19327352832⟩,31,false⟩,⟨⟨20034862681906,10567230160896⟩,29,false⟩,⟨⟨15026147011378,7925422620672⟩,27,false⟩,⟨⟨54965329714,28991029248⟩,30,true⟩] from rfl] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of729_656 =>
      rw [show CollatzConjecture.Row314JointCheap.book729_656 = [⟨⟨25482034,28311552⟩,20,false⟩] from rfl] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of729_110 =>
      rw [show CollatzConjecture.Row314JointCheap.book729_110 = [⟨⟨5561865010,4831838208⟩,29,false⟩,⟨⟨400454281522,347892350976⟩,32,false⟩,⟨⟨34638317682994,30091839012864⟩,21,false⟩,⟨⟨492633851491378,427972821516288⟩,28,true⟩,⟨⟨13684273652530,11888133931008⟩,26,true⟩,⟨⟨129747187224370,112717121716224⟩,34,true⟩,⟨⟨16218398402866,14089640214528⟩,31,false⟩,⟨⟨34172098744114,29686813949952⟩,40,true⟩,⟨⟨75085177906,65229815808⟩,28,true⟩,⟨⟨28832708519218,25048249270272⟩,35,false⟩,⟨⟨194620782507058,169075682574336⟩,33,true⟩,⟨⟨40090645810,34828517376⟩,16,true⟩,⟨⟨9610902839602,8349416423424⟩,35,false⟩,⟨⟨43249062776626,37572373905408⟩,34,false⟩,⟨⟨109474190152498,95105071448064⟩,29,false⟩,⟨⟨16218398541106,14089640214528⟩,31,true⟩,⟨⟨28832708510002,25048249270272⟩,35,true⟩,⟨⟨266969523250,231928233984⟩,33,true⟩,⟨⟨355959364402,309237645312⟩,35,true⟩,⟨⟨2346411826,2038431744⟩,23,true⟩] from rfl] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of6561_3669 =>
      rw [show CollatzConjecture.Row314JointCheap.book6561_3669 = [⟨⟨60271778098,38654705664⟩,32,true⟩] from rfl] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of19683_6061 =>
      rw [show CollatzConjecture.Row314JointCheap.book19683_6061 = [⟨⟨101115910450,77309411328⟩,33,true⟩] from rfl] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of19683_9545 =>
      rw [show CollatzConjecture.Row314JointCheap.book19683_9545 = [⟨⟨459200420146,309237645312⟩,35,true⟩] from rfl] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of19683_11339 =>
      rw [show CollatzConjecture.Row314JointCheap.book19683_11339 = [⟨⟨243692886322,154618822656⟩,34,true⟩] from rfl] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of19683_19383 =>
      rw [show CollatzConjecture.Row314JointCheap.book19683_19383 = [⟨⟨153441063730,77309411328⟩,33,false⟩] from rfl] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of59049_1907 =>
      rw [show CollatzConjecture.Row314JointCheap.book59049_1907 = [⟨⟨2553802283314,2473901162496⟩,38,true⟩] from rfl] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of59049_11040 =>
      rw [show CollatzConjecture.Row314JointCheap.book59049_11040 = [⟨⟨367054502194,309237645312⟩,35,false⟩] from rfl] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of59049_13283 =>
      rw [show CollatzConjecture.Row314JointCheap.book59049_13283 = [⟨⟨378801017650,309237645312⟩,35,false⟩] from rfl] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of59049_17342 =>
      rw [show CollatzConjecture.Row314JointCheap.book59049_17342 = [⟨⟨1600231463218,1236950581248⟩,37,true⟩] from rfl] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of59049_28383 =>
      rw [show CollatzConjecture.Row314JointCheap.book59049_28383 = [⟨⟨457879214386,309237645312⟩,35,true⟩] from rfl] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of59049_30996 =>
      rw [show CollatzConjecture.Row314JointCheap.book59049_30996 = [⟨⟨1886253635890,1236950581248⟩,37,true⟩] from rfl] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of59049_34558 =>
      rw [show CollatzConjecture.Row314JointCheap.book59049_34558 = [⟨⟨980434966834,618475290624⟩,36,true⟩] from rfl] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of59049_35429 =>
      rw [show CollatzConjecture.Row314JointCheap.book59049_35429 = [⟨⟨1979115526450,1236950581248⟩,37,true⟩] from rfl] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of59049_39862 =>
      rw [show CollatzConjecture.Row314JointCheap.book59049_39862 = [⟨⟨2071977417010,1236950581248⟩,37,false⟩] from rfl] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of59049_49315 =>
      rw [show CollatzConjecture.Row314JointCheap.book59049_49315 = [⟨⟨283749700402,154618822656⟩,34,false⟩] from rfl] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of59049_49883 =>
      rw [show CollatzConjecture.Row314JointCheap.book59049_49883 = [⟨⟨1140947997490,618475290624⟩,36,false⟩] from rfl] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of59049_50163 =>
      rw [show CollatzConjecture.Row314JointCheap.book59049_50163 = [⟨⟨571940349490,309237645312⟩,35,true⟩] from rfl] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of177147_1320 =>
      rw [show CollatzConjecture.Row314JointCheap.book177147_1320 = [⟨⟨311542158898,309237645312⟩,35,true⟩] from rfl] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of177147_26511 =>
      rw [show CollatzConjecture.Row314JointCheap.book177147_26511 = [⟨⟨11376542978866,9895604649984⟩,40,true⟩] from rfl] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of177147_31299 =>
      rw [show CollatzConjecture.Row314JointCheap.book177147_31299 = [⟨⟨727750333234,618475290624⟩,36,false⟩] from rfl] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of177147_31725 =>
      rw [show CollatzConjecture.Row314JointCheap.book177147_31725 = [⟨⟨2916950528818,2473901162496⟩,38,false⟩] from rfl] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of177147_36158 =>
      rw [show CollatzConjecture.Row314JointCheap.book177147_36158 = [⟨⟨2978858455858,2473901162496⟩,38,false⟩] from rfl] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of177147_36368 =>
      rw [show CollatzConjecture.Row314JointCheap.book177147_36368 = [⟨⟨1490895578674,1236950581248⟩,37,true⟩] from rfl] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of177147_40591 =>
      rw [show CollatzConjecture.Row314JointCheap.book177147_40591 = [⟨⟨3040766382898,2473901162496⟩,38,true⟩] from rfl] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of177147_45450 =>
      rw [show CollatzConjecture.Row314JointCheap.book177147_45450 = [⟨⟨6217247019826,4947802324992⟩,39,false⟩,⟨⟨77803340338,61917364224⟩,20,false⟩,⟨⟨13988805792562,11132555231232⟩,37,true⟩] from rfl] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of177147_77120 =>
      rw [show CollatzConjecture.Row314JointCheap.book177147_77120 = [⟨⟨3550902801202,2473901162496⟩,38,false⟩] from rfl] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of177147_90211 =>
      rw [show CollatzConjecture.Row314JointCheap.book177147_90211 = [⟨⟨29869774525234,19791209299968⟩,41,false⟩,⟨⟨477916392379186,316659348799488⟩,45,true⟩,⟨⟨179218647143218,118747255799808⟩,42,true⟩] from rfl] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of177147_90845 =>
      rw [show CollatzConjecture.Row314JointCheap.book177147_90845 = [⟨⟨7485151564594,4947802324992⟩,39,false⟩] from rfl] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of177147_90950 =>
      rw [show CollatzConjecture.Row314JointCheap.book177147_90950 = [⟨⟨3744042133042,2473901162496⟩,38,true⟩] from rfl] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of177147_95065 =>
      rw [show CollatzConjecture.Row314JointCheap.book177147_95065 = [⟨⟨1900754555698,1236950581248⟩,37,false⟩] from rfl] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of177147_95485 =>
      rw [show CollatzConjecture.Row314JointCheap.book177147_95485 = [⟨⟨951843628594,618475290624⟩,36,true⟩] from rfl] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of177147_118716 =>
      rw [show CollatzConjecture.Row314JointCheap.book177147_118716 = [⟨⟨33054408889138,19791209299968⟩,41,false⟩,⟨⟨528870542201650,316659348799488⟩,45,true⟩,⟨⟨198326453326642,118747255799808⟩,42,true⟩] from rfl] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of177147_125374 =>
      rw [show CollatzConjecture.Row314JointCheap.book177147_125374 = [⟨⟨1056195426610,618475290624⟩,36,false⟩] from rfl] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of177147_139886 =>
      rw [show CollatzConjecture.Row314JointCheap.book177147_139886 = [⟨⟨2213722667314,1236950581248⟩,37,false⟩] from rfl] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of177147_142709 =>
      rw [show CollatzConjecture.Row314JointCheap.book177147_142709 = [⟨⟨4466869221682,2473901162496⟩,38,false⟩] from rfl] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of177147_161154 =>
      rw [show CollatzConjecture.Row314JointCheap.book177147_161154 = [⟨⟨9448916308786,4947802324992⟩,39,false⟩,⟨⟨56693497844530,29686813949952⟩,40,false⟩] from rfl] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of531441_12771 =>
      rw [show CollatzConjecture.Row314JointCheap.book531441_12771 = [⟨⟨10133407480114,9895604649984⟩,40,false⟩] from rfl] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of531441_39815 =>
      rw [show CollatzConjecture.Row314JointCheap.book531441_39815 = [⟨⟨21273951151666,19791209299968⟩,41,true⟩] from rfl] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of531441_58166 =>
      rw [show CollatzConjecture.Row314JointCheap.book531441_58166 = [⟨⟨10978677176626,9895604649984⟩,40,false⟩] from rfl] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of531441_60007 =>
      rw [show CollatzConjecture.Row314JointCheap.book531441_60007 = [⟨⟨22025914389298,19791209299968⟩,41,true⟩] from rfl] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of531441_70251 =>
      rw [show CollatzConjecture.Row314JointCheap.book531441_70251 = [⟨⟨700231488562,618475290624⟩,36,false⟩,⟨⟨8402777862706,7421703487488⟩,38,true⟩] from rfl] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of531441_106812 =>
      rw [show CollatzConjecture.Row314JointCheap.book531441_106812 = [⟨⟨11884481553970,9895604649984⟩,40,true⟩] from rfl] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of531441_132630 =>
      rw [show CollatzConjecture.Row314JointCheap.book531441_132630 = [⟨⟨3091305281842,2473901162496⟩,38,false⟩] from rfl] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of531441_139064 =>
      rw [show CollatzConjecture.Row314JointCheap.book531441_139064 = [⟨⟨3121256076850,2473901162496⟩,38,true⟩] from rfl] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of531441_152207 =>
      rw [show CollatzConjecture.Row314JointCheap.book531441_152207 = [⟨⟨12729751250482,9895604649984⟩,40,true⟩] from rfl] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of531441_194351 =>
      rw [show CollatzConjecture.Row314JointCheap.book531441_194351 = [⟨⟨13514486266162,9895604649984⟩,40,false⟩] from rfl] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of531441_234304 =>
      rw [show CollatzConjecture.Row314JointCheap.book531441_234304 = [⟨⟨7129212074290,4947802324992⟩,39,false⟩] from rfl] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of531441_243024 =>
      rw [show CollatzConjecture.Row314JointCheap.book531441_243024 = [⟨⟨28841586789682,19791209299968⟩,41,false⟩,⟨⟨61598193661234,42268920643584⟩,31,false⟩,⟨⟨1752126397475122,1202315964973056⟩,39,true⟩] from rfl] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of531441_247398 =>
      rw [show CollatzConjecture.Row314JointCheap.book531441_247398 = [⟨⟨14502238700338,9895604649984⟩,40,false⟩,⟨⟨10876679025202,7421703487488⟩,38,true⟩] from rfl] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of531441_258515 =>
      rw [show CollatzConjecture.Row314JointCheap.book531441_258515 = [⟨⟨29418481727794,19791209299968⟩,41,false⟩] from rfl] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of531441_287941 =>
      rw [show CollatzConjecture.Row314JointCheap.book531441_287941 = [⟨⟨953572660786,618475290624⟩,36,true⟩] from rfl] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of531441_288392 =>
      rw [show CollatzConjecture.Row314JointCheap.book531441_288392 = [⟨⟨15265560340018,9895604649984⟩,40,true⟩] from rfl] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of531441_301344 =>
      rw [show CollatzConjecture.Row314JointCheap.book531441_301344 = [⟨⟨7753365402418,4947802324992⟩,39,false⟩,⟨⟨3876682701106,2473901162496⟩,38,true⟩] from rfl] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of531441_347801 =>
      rw [show CollatzConjecture.Row314JointCheap.book531441_347801 = [⟨⟨130974202303282,79164837199872⟩,43,true⟩] from rfl] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of531441_372923 =>
      rw [show CollatzConjecture.Row314JointCheap.book531441_372923 = [⟨⟨67358220456754,39582418599936⟩,42,true⟩] from rfl] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of531441_375931 =>
      rw [show CollatzConjecture.Row314JointCheap.book531441_375931 = [⟨⟨16895565052210,9895604649984⟩,40,true⟩] from rfl] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of531441_422386 =>
      rw [show CollatzConjecture.Row314JointCheap.book531441_422386 = [⟨⟨8880286148146,4947802324992⟩,39,true⟩] from rfl] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of531441_469824 =>
      rw [show CollatzConjecture.Row314JointCheap.book531441_469824 = [⟨⟨37287766646578,19791209299968⟩,41,false⟩,⟨⟨31461553108018,16698832846848⟩,36,false⟩,⟨⟨18643883323186,9895604649984⟩,40,false⟩] from rfl] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of531441_469972 =>
      rw [show CollatzConjecture.Row314JointCheap.book531441_469972 = [⟨⟨18646639126066,9895604649984⟩,40,false⟩] from rfl] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of531441_486890 =>
      rw [show CollatzConjecture.Row314JointCheap.book531441_486890 = [⟨⟨2370207225394,1236950581248⟩,37,true⟩] from rfl] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of531441_508794 =>
      rw [show CollatzConjecture.Row314JointCheap.book531441_508794 = [⟨⟨4842379355698,2473901162496⟩,38,true⟩] from rfl] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of1594323_58757 =>
      rw [show CollatzConjecture.Row314JointCheap.book1594323_58757 = [⟨⟨10260297029170,9895604649984⟩,40,true⟩] from rfl] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of1594323_69704 =>
      rw [show CollatzConjecture.Row314JointCheap.book1594323_69704 = [⟨⟨661007526368050,633318697598976⟩,46,true⟩] from rfl] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of1594323_125617 =>
      rw [show CollatzConjecture.Row314JointCheap.book1594323_125617 = [⟨⟨1334410253362,1236950581248⟩,37,false⟩,⟨⟨16012923040306,14843406974976⟩,39,true⟩] from rfl] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of1594323_136727 =>
      rw [show CollatzConjecture.Row314JointCheap.book1594323_136727 = [⟨⟨85953914408242,79164837199872⟩,43,false⟩,⟨⟨183575401182514,169075682574336⟩,33,false⟩,⟨⟨5221700300302642,4809263859892224⟩,41,true⟩] from rfl] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of1594323_180467 =>
      rw [show CollatzConjecture.Row314JointCheap.book1594323_180467 = [⟨⟨22031447307058,19791209299968⟩,41,false⟩,⟨⟨11015723653426,9895604649984⟩,40,true⟩] from rfl] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of1594323_190718 =>
      rw [show CollatzConjecture.Row314JointCheap.book1594323_190718 = [⟨⟨22158698616370,19791209299968⟩,41,true⟩] from rfl] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of1594323_216465 =>
      rw [show CollatzConjecture.Row314JointCheap.book1594323_216465 = [⟨⟨89913241211698,79164837199872⟩,43,true⟩] from rfl] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of1594323_229703 =>
      rw [show CollatzConjecture.Row314JointCheap.book1594323_229703 = [⟨⟨181141127105842,158329674399744⟩,44,false⟩,⟨⟨386870747051314,338151365148672⟩,34,false⟩,⟨⟨11004323471681842,9618527719784448⟩,42,true⟩] from rfl] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of1594323_240337 =>
      rw [show CollatzConjecture.Row314JointCheap.book1594323_240337 = [⟨⟨11387323291186,9895604649984⟩,40,false⟩] from rfl] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of1594323_251573 =>
      rw [show CollatzConjecture.Row314JointCheap.book1594323_251573 = [⟨⟨45828250481458,39582418599936⟩,42,false⟩,⟨⟨22914125240626,19791209299968⟩,41,true⟩] from rfl] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of1594323_253554 =>
      rw [show CollatzConjecture.Row314JointCheap.book1594323_253554 = [⟨⟨45877432969522,39582418599936⟩,42,true⟩] from rfl] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of1594323_306827 =>
      rw [show CollatzConjecture.Row314JointCheap.book1594323_306827 = [⟨⟨94400094265138,79164837199872⟩,43,false⟩,⟨⟨79650079536178,66795331387392⟩,38,false⟩,⟨⟨47200047132466,39582418599936⟩,42,false⟩] from rfl] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of1594323_314753 =>
      rw [show CollatzConjecture.Row314JointCheap.book1594323_314753 = [⟨⟨189587306962738,158329674399744⟩,44,false⟩,⟨⟨159964290249778,133590662774784⟩,39,false⟩,⟨⟨94793653481266,79164837199872⟩,43,false⟩] from rfl] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of1594323_405728 =>
      rw [show CollatzConjecture.Row314JointCheap.book1594323_405728 = [⟨⟨3103467017266,2473901162496⟩,38,false⟩,⟨⟨37241604207154,29686813949952⟩,40,true⟩] from rfl] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of1594323_541942 =>
      rw [show CollatzConjecture.Row314JointCheap.book1594323_541942 = [⟨⟨212149084197682,158329674399744⟩,44,true⟩] from rfl] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of1594323_617193 =>
      rw [show CollatzConjecture.Row314JointCheap.book1594323_617193 = [⟨⟨878488564110130,633318697598976⟩,46,false⟩,⟨⟨2223674178033970,1603087953297408⟩,41,false⟩] from rfl] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of1594323_629924 =>
      rw [show CollatzConjecture.Row314JointCheap.book1594323_629924 = [⟨⟨110443218158386,79164837199872⟩,43,false⟩,⟨⟨82832413618738,59373627899904⟩,41,true⟩] from rfl] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of1594323_937169 =>
      rw [show CollatzConjecture.Row314JointCheap.book1594323_937169 = [⟨⟨62849611809586,39582418599936⟩,42,false⟩,⟨⟨47137208857138,29686813949952⟩,40,true⟩] from rfl] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of1594323_1025998 =>
      rw [show CollatzConjecture.Row314JointCheap.book1594323_1025998 = [⟨⟨8131872298546,4947802324992⟩,39,true⟩] from rfl] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of1594323_1086558 =>
      rw [show CollatzConjecture.Row314JointCheap.book1594323_1086558 = [⟨⟨4159906727986,2473901162496⟩,38,true⟩,⟨⟨18719580275506,11132555231232⟩,37,false⟩] from rfl] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of1594323_1103357 =>
      rw [show CollatzConjecture.Row314JointCheap.book1594323_1103357 = [⟨⟨113021288077618,66795331387392⟩,38,true⟩,⟨⟨362076499551538,213986410758144⟩,27,false⟩,⟨⟨2143218499851826,1266637395197952⟩,47,true⟩] from rfl] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of1594323_1161365 =>
      rw [show CollatzConjecture.Row314JointCheap.book1594323_1161365 = [⟨⟨8551968576562,4947802324992⟩,39,false⟩,⟨⟨102623622918706,59373627899904⟩,41,true⟩] from rfl] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of1594323_1181938 =>
      rw [show CollatzConjecture.Row314JointCheap.book1594323_1181938 = [⟨⟨68926516563250,39582418599936⟩,42,false⟩,⟨⟨147209269261618,84537841287168⟩,32,false⟩,⟨⟨4187285881219378,2404631929946112⟩,40,true⟩] from rfl] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of1594323_1184577 =>
      rw [show CollatzConjecture.Row314JointCheap.book1594323_1184577 = [⟨⟨4312002205234,2473901162496⟩,38,true⟩] from rfl] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of1594323_1188499 =>
      rw [show CollatzConjecture.Row314JointCheap.book1594323_1188499 = [⟨⟨34544703587122,19791209299968⟩,41,false⟩,⟨⟨25908527690290,14843406974976⟩,39,true⟩] from rfl] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of1594323_1229472 =>
      rw [show CollatzConjecture.Row314JointCheap.book1594323_1229472 = [⟨⟨560853183992626,316659348799488⟩,45,true⟩] from rfl] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of1594323_1269418 =>
      rw [show CollatzConjecture.Row314JointCheap.book1594323_1269418 = [⟨⟨17774597845810,9895604649984⟩,40,false⟩,⟨⟨8887298922802,4947802324992⟩,39,true⟩] from rfl] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of1594323_1274867 =>
      rw [show CollatzConjecture.Row314JointCheap.book1594323_1274867 = [⟨⟨569869394088754,316659348799488⟩,45,true⟩] from rfl] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of1594323_1411052 =>
      rw [show CollatzConjecture.Row314JointCheap.book1594323_1411052 = [⟨⟨596918024377138,316659348799488⟩,45,true⟩] from rfl] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of1594323_1471500 =>
      rw [show CollatzConjecture.Row314JointCheap.book1594323_1471500 = [⟨⟨19028875417138,9895604649984⟩,40,true⟩] from rfl] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of1594323_1516895 =>
      rw [show CollatzConjecture.Row314JointCheap.book1594323_1516895 = [⟨⟨19310631982642,9895604649984⟩,40,true⟩] from rfl] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of1594323_1522138 =>
      rw [show CollatzConjecture.Row314JointCheap.book1594323_1522138 = [⟨⟨77372696420146,39582418599936⟩,42,false⟩,⟨⟨65283212604466,33397665693696⟩,37,false⟩,⟨⟨38686348209970,19791209299968⟩,41,false⟩] from rfl] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of1594323_1592632 =>
      rw [show CollatzConjecture.Row314JointCheap.book1594323_1592632 = [⟨⟨632982864761650,316659348799488⟩,45,false⟩] from rfl] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of4782969_57311 =>
      rw [show CollatzConjecture.Row314JointCheap.book4782969_57311 = [⟨⟨1281814670204722,1266637395197952⟩,47,false⟩,⟨⟨1081531127985202,1068725302198272⟩,42,false⟩,⟨⟨640907335102258,633318697598976⟩,46,false⟩] from rfl] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of4782969_125118 =>
      rw [show CollatzConjecture.Row314JointCheap.book4782969_125118 = [⟨⟨487414306370098,474989023199232⟩,44,false⟩,⟨⟨40617858864178,39582418599936⟩,42,true⟩,⟨⟨4935069852129586,4809263859892224⟩,41,false⟩] from rfl] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of4782969_167965 =>
      rw [show CollatzConjecture.Row314JointCheap.book4782969_167965 = [⟨⟨10243111949362,9895604649984⟩,40,false⟩,⟨⟨122917343392306,118747255799808⟩,42,true⟩] from rfl] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of4782969_245322 =>
      rw [show CollatzConjecture.Row314JointCheap.book4782969_245322 = [⟨⟨332901049254706,316659348799488⟩,45,false⟩,⟨⟨249675786940978,237494511599616⟩,43,true⟩] from rfl] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of4782969_290717 =>
      rw [show CollatzConjecture.Row314JointCheap.book4782969_290717 = [⟨⟨335906452620082,316659348799488⟩,45,false⟩,⟨⟨251929839465010,237494511599616⟩,43,true⟩] from rfl] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of4782969_426902 =>
      rw [show CollatzConjecture.Row314JointCheap.book4782969_426902 = [⟨⟨344922662716210,316659348799488⟩,45,false⟩,⟨⟨258691997037106,237494511599616⟩,43,true⟩] from rfl] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of4782969_608482 =>
      rw [show CollatzConjecture.Row314JointCheap.book4782969_608482 = [⟨⟨267708207133234,237494511599616⟩,43,false⟩,⟨⟨356944276177714,316659348799488⟩,45,true⟩] from rfl] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of4782969_944609 =>
      rw [show CollatzConjecture.Row314JointCheap.book4782969_944609 = [⟨⟨23699860441138,19791209299968⟩,41,true⟩,⟨⟨106649371984690,89060441849856⟩,40,false⟩] from rfl] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of4782969_971487 =>
      rw [show CollatzConjecture.Row314JointCheap.book4782969_971487 = [⟨⟨92577469630376242,76948221758275584⟩,45,false⟩,⟨⟨3254676666692914,2705210921189376⟩,37,true⟩,⟨⟨1523908965109042,1266637395197952⟩,47,true⟩,⟨⟨5786091852028210,4809263859892224⟩,41,false⟩] from rfl] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of4782969_1062834 =>
      rw [show CollatzConjecture.Row314JointCheap.book4782969_1062834 = [⟨⟨6047264445490,4947802324992⟩,39,false⟩,⟨⟨72567173345842,59373627899904⟩,41,true⟩] from rfl] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of4782969_1157301 =>
      rw [show CollatzConjecture.Row314JointCheap.book4782969_1157301 = [⟨⟨196639584629554,158329674399744⟩,44,false⟩,⟨⟨98319792314674,79164837199872⟩,43,true⟩] from rfl] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of4782969_1197733 =>
      rw [show CollatzConjecture.Row314JointCheap.book4782969_1197733 = [⟨⟨98988998551858,79164837199872⟩,43,true⟩] from rfl] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of4782969_1202696 =>
      rw [show CollatzConjecture.Row314JointCheap.book4782969_1202696 = [⟨⟨198142286312242,158329674399744⟩,44,false⟩,⟨⟨99071143156018,79164837199872⟩,43,true⟩] from rfl] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of4782969_1204686 =>
      rw [show CollatzConjecture.Row314JointCheap.book4782969_1204686 = [⟨⟨792832643555122,633318697598976⟩,46,false⟩,⟨⟨668952542999602,534362651099136⟩,41,false⟩,⟨⟨396416321777458,316659348799488⟩,45,false⟩] from rfl] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of4782969_1250081 =>
      rw [show CollatzConjecture.Row314JointCheap.book4782969_1250081 = [⟨⟨798843450285874,633318697598976⟩,46,false⟩,⟨⟨674024161178674,534362651099136⟩,41,false⟩,⟨⟨399421725142834,316659348799488⟩,45,false⟩] from rfl] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of4782969_1338881 =>
      rw [show CollatzConjecture.Row314JointCheap.book4782969_1338881 = [⟨⟨202650391360306,158329674399744⟩,44,false⟩,⟨⟨101325195680050,79164837199872⟩,43,true⟩] from rfl] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of4782969_1386266 =>
      rw [show CollatzConjecture.Row314JointCheap.book4782969_1386266 = [⟨⟨816875870478130,633318697598976⟩,46,false⟩,⟨⟨689239015715890,534362651099136⟩,41,false⟩,⟨⟨408437935238962,316659348799488⟩,45,false⟩] from rfl] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of4782969_1520461 =>
      rw [show CollatzConjecture.Row314JointCheap.book4782969_1520461 = [⟨⟨104330599045426,79164837199872⟩,43,false⟩,⟨⟨208661198091058,158329674399744⟩,44,true⟩] from rfl] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of4782969_1567846 =>
      rw [show CollatzConjecture.Row314JointCheap.book4782969_1567846 = [⟨⟨420459548700466,316659348799488⟩,45,true⟩,⟨⟨709525488432178,534362651099136⟩,41,true⟩,⟨⟨840919097401138,633318697598976⟩,46,true⟩] from rfl] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of4782969_1719441 =>
      rw [show CollatzConjecture.Row314JointCheap.book4782969_1719441 = [⟨⟨645743980769842,474989023199232⟩,44,false⟩,⟨⟨860991974359858,633318697598976⟩,46,true⟩,⟨⟨6538157805426994,4809263859892224⟩,41,false⟩] from rfl] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of4782969_1762288 =>
      rw [show CollatzConjecture.Row314JointCheap.book4782969_1762288 = [⟨⟨216666349323058,158329674399744⟩,44,false⟩,⟨⟨162499761992242,118747255799808⟩,42,true⟩] from rfl] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of4782969_1839645 =>
      rw [show CollatzConjecture.Row314JointCheap.book4782969_1839645 = [⟨⟨27403385345074,19791209299968⟩,41,false⟩,⟨⟨328840624140850,237494511599616⟩,43,true⟩] from rfl] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of4782969_1885040 =>
      rw [show CollatzConjecture.Row314JointCheap.book4782969_1885040 = [⟨⟨27591223055410,19791209299968⟩,41,false⟩,⟨⟨331094676664882,237494511599616⟩,43,true⟩] from rfl] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of4782969_2021225 =>
      rw [show CollatzConjecture.Row314JointCheap.book4782969_2021225 = [⟨⟨28154736186418,19791209299968⟩,41,false⟩,⟨⟨337856834236978,237494511599616⟩,43,true⟩] from rfl] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of4782969_2202805 =>
      rw [show CollatzConjecture.Row314JointCheap.book4782969_2202805 = [⟨⟨346873044333106,237494511599616⟩,43,false⟩,⟨⟨28906087027762,19791209299968⟩,41,true⟩] from rfl] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of4782969_2270373 =>
      rw [show CollatzConjecture.Row314JointCheap.book4782969_2270373 = [⟨⟨58371346584370,39582418599936⟩,42,true⟩,⟨⟨29185673292082,19791209299968⟩,41,true⟩] from rfl] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of4782969_2425103 =>
      rw [show CollatzConjecture.Row314JointCheap.book4782969_2425103 = [⟨⟨477214765691698,316659348799488⟩,45,false⟩,⟨⟨238607382845746,158329674399744⟩,44,true⟩] from rfl] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of4782969_2447239 =>
      rw [show CollatzConjecture.Row314JointCheap.book4782969_2447239 = [⟨⟨7479379576882,4947802324992⟩,39,true⟩,⟨⟨33657208095538,22265110462464⟩,38,false⟩] from rfl] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of4782969_2536109 =>
      rw [show CollatzConjecture.Row314JointCheap.book4782969_2536109 = [⟨⟨242281992448306,158329674399744⟩,44,true⟩] from rfl] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of4782969_2766275 =>
      rw [show CollatzConjecture.Row314JointCheap.book4782969_2766275 = [⟨⟨62475282977842,39582418599936⟩,42,false⟩,⟨⟨749703395734066,474989023199232⟩,44,true⟩] from rfl] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of4782969_3023717 =>
      rw [show CollatzConjecture.Row314JointCheap.book4782969_3023717 = [⟨⟨516846366779698,316659348799488⟩,45,true⟩] from rfl] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of4782969_3050817 =>
      rw [show CollatzConjecture.Row314JointCheap.book4782969_3050817 = [⟨⟨259320269311282,158329674399744⟩,44,false⟩,⟨⟨553841239242034,338151365148672⟩,34,false⟩,⟨⟨15753706360662322,9618527719784448⟩,42,true⟩] from rfl] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of4782969_3116427 =>
      rw [show CollatzConjecture.Row314JointCheap.book4782969_3116427 = [⟨⟨65373036032818,39582418599936⟩,42,false⟩,⟨⟨32686518016306,19791209299968⟩,41,true⟩] from rfl] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of4782969_3160862 =>
      rw [show CollatzConjecture.Row314JointCheap.book4782969_3160862 = [⟨⟨16435191695410,9895604649984⟩,40,true⟩,⟨⟨73958362628914,44530220924928⟩,39,false⟩] from rfl] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of4782969_3305967 =>
      rw [show CollatzConjecture.Row314JointCheap.book4782969_3305967 = [⟨⟨267766449168178,158329674399744⟩,44,false⟩,⟨⟨225927941485618,133590662774784⟩,39,false⟩,⟨⟨133883224583986,79164837199872⟩,43,false⟩] from rfl] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of4782969_3532383 =>
      rw [show CollatzConjecture.Row314JointCheap.book4782969_3532383 = [⟨⟨1101045812497714,633318697598976⟩,46,false⟩,⟨⟨2351549992121650,1352605460594688⟩,36,false⟩,⟨⟨66888533109238066,38474110879137792⟩,44,true⟩] from rfl] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of4782969_3553441 =>
      rw [show CollatzConjecture.Row314JointCheap.book4782969_3553441 = [⟨⟨551917063834930,316659348799488⟩,45,false⟩,⟨⟨1178752557233458,676302730297344⟩,35,false⟩,⟨⟨33528961627973938,19237055439568896⟩,43,true⟩] from rfl] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of4782969_3577778 =>
      rw [show CollatzConjecture.Row314JointCheap.book4782969_3577778 = [⟨⟨1107056619228466,633318697598976⟩,46,false⟩,⟨⟨2364387525637426,1352605460594688⟩,36,false⟩,⟨⟨67253689618131250,38474110879137792⟩,44,true⟩] from rfl] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of4782969_3586246 =>
      rw [show CollatzConjecture.Row314JointCheap.book4782969_3586246 = [⟨⟨138522234663730,79164837199872⟩,43,false⟩,⟨⟨69261117331762,39582418599936⟩,42,true⟩] from rfl] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of4782969_3612644 =>
      rw [show CollatzConjecture.Row314JointCheap.book4782969_3612644 = [⟨⟨2223346536746290,1266637395197952⟩,47,false⟩,⟨⟨4748494995961138,2705210921189376⟩,37,false⟩,⟨⟨135068302107339058,76948221758275584⟩,45,true⟩] from rfl] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of4782969_3681016 =>
      rw [show CollatzConjecture.Row314JointCheap.book4782969_3681016 = [⟨⟨560363243691826,316659348799488⟩,45,false⟩,⟨⟨472806486864946,267181325549568⟩,40,false⟩,⟨⟨280181621845810,158329674399744⟩,44,false⟩] from rfl] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of4782969_3713963 =>
      rw [show CollatzConjecture.Row314JointCheap.book4782969_3713963 = [⟨⟨1125089039420722,633318697598976⟩,46,false⟩,⟨⟨2402900126184754,1352605460594688⟩,36,false⟩,⟨⟨68349159144810802,38474110879137792⟩,44,true⟩] from rfl] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of4782969_3895543 =>
      rw [show CollatzConjecture.Row314JointCheap.book4782969_3895543 = [⟨⟨69809785180383538,38474110879137792⟩,44,false⟩,⟨⟨2454250260247858,1352605460594688⟩,36,true⟩,⟨⟨1149132266343730,633318697598976⟩,46,true⟩] from rfl] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of4782969_4251480 =>
      rw [show CollatzConjecture.Row314JointCheap.book4782969_4251480 = [⟨⟨149532789261106,79164837199872⟩,43,false⟩,⟨⟨112149591945778,59373627899904⟩,41,true⟩] from rfl] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of4782969_4360598 =>
      rw [show CollatzConjecture.Row314JointCheap.book4782969_4360598 = [⟨⟨1210710760178482,633318697598976⟩,46,false⟩,⟨⟨908033070133810,474989023199232⟩,44,true⟩] from rfl] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of4782969_4698510 =>
      rw [show CollatzConjecture.Row314JointCheap.book4782969_4698510 = [⟨⟨9808235124274,4947802324992⟩,39,false⟩] from rfl] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of14348907_1677078 =>
      rw [show CollatzConjecture.Row314JointCheap.book14348907_1677078 = [⟨⟨88417501399090,79164837199872⟩,43,true⟩,⟨⟨397878756295474,356241767399424⟩,42,false⟩] from rfl] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of14348907_1866921 =>
      rw [show CollatzConjecture.Row314JointCheap.book14348907_1866921 = [⟨⟨357859562383666,316659348799488⟩,45,true⟩] from rfl] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of14348907_3082198 =>
      rw [show CollatzConjecture.Row314JointCheap.book14348907_3082198 = [⟨⟨12021217023538,9895604649984⟩,40,false⟩] from rfl] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of14348907_3236409 =>
      rw [show CollatzConjecture.Row314JointCheap.book14348907_3236409 = [⟨⟨1552328622106930,1266637395197952⟩,47,true⟩] from rfl] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of14348907_4625800 =>
      rw [show CollatzConjecture.Row314JointCheap.book14348907_4625800 = [⟨⟨52342997338162,39582418599936⟩,42,true⟩,⟨⟨235543488021298,178120883699712⟩,41,false⟩] from rfl] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of14348907_5076476 =>
      rw [show CollatzConjecture.Row314JointCheap.book14348907_5076476 = [⟨⟨214344868775986,158329674399744⟩,44,true⟩,⟨⟨964551909491506,712483534798848⟩,43,false⟩] from rfl] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of14348907_6614446 =>
      rw [show CollatzConjecture.Row314JointCheap.book14348907_6614446 = [⟨⟨115657620378418,79164837199872⟩,43,true⟩,⟨⟨57828810189106,39582418599936⟩,42,true⟩] from rfl] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of14348907_6823207 =>
      rw [show CollatzConjecture.Row314JointCheap.book14348907_6823207 = [⟨⟨525642222191410,356241767399424⟩,42,true⟩,⟨⟨116809382709298,79164837199872⟩,43,false⟩] from rfl] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of14348907_7744462 =>
      rw [show CollatzConjecture.Row314JointCheap.book14348907_7744462 = [⟨⟨975136557132082,633318697598976⟩,46,true⟩] from rfl] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of14348907_8382538 =>
      rw [show CollatzConjecture.Row314JointCheap.book14348907_8382538 = [⟨⟨2006598723070258,1266637395197952⟩,47,false⟩] from rfl] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of14348907_9978504 =>
      rw [show CollatzConjecture.Row314JointCheap.book14348907_9978504 = [⟨⟨33554394466354,19791209299968⟩,41,true⟩,⟨⟨150994775098162,89060441849856⟩,40,false⟩] from rfl] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of14348907_10652795 =>
      rw [show CollatzConjecture.Row314JointCheap.book14348907_10652795 = [⟨⟨34484432852530,19791209299968⟩,41,false⟩] from rfl] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of14348907_11288411 =>
      rw [show CollatzConjecture.Row314JointCheap.book14348907_11288411 = [⟨⟨141444509812786,79164837199872⟩,43,true⟩,⟨⟨636500294157106,356241767399424⟩,42,false⟩] from rfl] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of14348907_11424596 =>
      rw [show CollatzConjecture.Row314JointCheap.book14348907_11424596 = [⟨⟨142195860654130,79164837199872⟩,43,true⟩,⟨⟨639881372943154,356241767399424⟩,42,false⟩] from rfl] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of14348907_11865029 =>
      rw [show CollatzConjecture.Row314JointCheap.book14348907_11865029 = [⟨⟨72312894182962,39582418599936⟩,42,false⟩] from rfl] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of14348907_12418919 =>
      rw [show CollatzConjecture.Row314JointCheap.book14348907_12418919 = [⟨⟨295363347010354,158329674399744⟩,44,true⟩,⟨⟨147681673505074,79164837199872⟩,43,true⟩] from rfl] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of14348907_12748091 =>
      rw [show CollatzConjecture.Row314JointCheap.book14348907_12748091 = [⟨⟨597991037653810,316659348799488⟩,45,true⟩,⟨⟨298995518826802,158329674399744⟩,44,true⟩] from rfl] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of14348907_12847742 =>
      rw [show CollatzConjecture.Row314JointCheap.book14348907_12847742 = [⟨⟨2400760756726066,1266637395197952⟩,47,true⟩] from rfl] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of14348907_12983927 =>
      rw [show CollatzConjecture.Row314JointCheap.book14348907_12983927 = [⟨⟨2412782370187570,1266637395197952⟩,47,true⟩] from rfl] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of14348907_13030595 =>
      rw [show CollatzConjecture.Row314JointCheap.book14348907_13030595 = [⟨⟨4833803895335218,2533274790395904⟩,48,true⟩] from rfl] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of43046721_664615 =>
      rw [show CollatzConjecture.Row314JointCheap.book43046721_664615 = [⟨⟨160774188095026,158329674399744⟩,44,true⟩] from rfl] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of43046721_3274398 =>
      rw [show CollatzConjecture.Row314JointCheap.book43046721_3274398 = [⟨⟨1362985619581234,1266637395197952⟩,47,false⟩,⟨⟨2725971239162674,2533274790395904⟩,48,false⟩,⟨⟨46575774219262258,43283374739030016⟩,41,false⟩] from rfl] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of43046721_3355236 =>
      rw [show CollatzConjecture.Row314JointCheap.book43046721_3355236 = [⟨⟨1365364254495538,1266637395197952⟩,47,true⟩,⟨⟨682682127247666,633318697598976⟩,46,true⟩] from rfl] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of43046721_5129819 =>
      rw [show CollatzConjecture.Row314JointCheap.book43046721_5129819 = [⟨⟨177197606164018,158329674399744⟩,44,false⟩] from rfl] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of43046721_5915555 =>
      rw [show CollatzConjecture.Row314JointCheap.book43046721_5915555 = [⟨⟨2881401810637618,2533274790395904⟩,48,true⟩,⟨⟨1440700905318706,1266637395197952⟩,47,true⟩] from rfl] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of43046721_6657523 =>
      rw [show CollatzConjecture.Row314JointCheap.book43046721_6657523 = [⟨⟨91408318780978,79164837199872⟩,43,false⟩] from rfl] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of43046721_7982116 =>
      rw [show CollatzConjecture.Row314JointCheap.book43046721_7982116 = [⟨⟨750754434437938,633318697598976⟩,46,true⟩,⟨⟨375377217218866,316659348799488⟩,45,true⟩] from rfl] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of43046721_13102754 =>
      rw [show CollatzConjecture.Row314JointCheap.book43046721_13102754 = [⟨⟨1652182170522418,1266637395197952⟩,47,true⟩,⟨⟨826091085261106,633318697598976⟩,46,true⟩] from rfl] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of43046721_16346087 =>
      rw [show CollatzConjecture.Row314JointCheap.book43046721_16346087 = [⟨⟨436904078005810,316659348799488⟩,45,false⟩] from rfl] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of43046721_22850272 =>
      rw [show CollatzConjecture.Row314JointCheap.book43046721_22850272 = [⟨⟨969500043274546,633318697598976⟩,46,false⟩,⟨⟨1939000086549298,1266637395197952⟩,47,false⟩] from rfl] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of43046721_24216300 =>
      rw [show CollatzConjecture.Row314JointCheap.book43046721_24216300 = [⟨⟨247399383488050,158329674399744⟩,44,false⟩] from rfl] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of43046721_27315476 =>
      rw [show CollatzConjecture.Row314JointCheap.book43046721_27315476 = [⟨⟨2070387431101234,1266637395197952⟩,47,true⟩,⟨⟨1035193715550514,633318697598976⟩,46,true⟩] from rfl] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of43046721_28390857 =>
      rw [show CollatzConjecture.Row314JointCheap.book43046721_28390857 = [⟨⟨65688443999794,39582418599936⟩,42,false⟩] from rfl] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of43046721_31040043 =>
      rw [show CollatzConjecture.Row314JointCheap.book43046721_31040043 = [⟨⟨544995436188466,316659348799488⟩,45,true⟩,⟨⟨272497718094130,158329674399744⟩,44,true⟩] from rfl] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of43046721_33963818 =>
      rw [show CollatzConjecture.Row314JointCheap.book43046721_33963818 = [⟨⟨283251622991410,158329674399744⟩,44,false⟩] from rfl] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega

theorem not_interior_1 (z : ℕ) :
    ¬ CollatzConjecture.Row314JointInterior.Donors (63403380965376 * z + 2300438172466) := by
  intro hdon
  obtain ⟨rs, hp, rec, hr, hmod⟩ := hdon
  cases hp with
  | b4608_1202Path =>
      rw [show CollatzConjecture.Row314JointInterior.b4608_1202 = [⟨⟨⟨1687762,746496⟩,10,false⟩,some (CollatzConjecture.Row314FootInterior.sponsorAt .of81_28 1 (by decide +kernel))⟩,⟨⟨⟨699159234610,309237645312⟩,35,false⟩,none⟩,⟨⟨⟨6913073458,3057647616⟩,22,false⟩,none⟩,⟨⟨⟨21848725810,9663676416⟩,30,true⟩,none⟩,⟨⟨⟨995482570546,440301256704⟩,26,false⟩,none⟩,⟨⟨⟨9438649558066,4174708211712⟩,34,false⟩,none⟩,⟨⟨⟨169895691998002,75144747810816⟩,35,false⟩,none⟩,⟨⟨⟨15927721124914,7044820107264⟩,30,true⟩,none⟩,⟨⟨⟨4719324777778,2087354105856⟩,33,false⟩,none⟩,⟨⟨⟨28315948667698,12524124635136⟩,34,false⟩,none⟩,⟨⟨⟨322536352799026,142657607172096⟩,28,true⟩,none⟩,⟨⟨⟨382265307021106,169075682574336⟩,33,true⟩,none⟩,⟨⟨⟨6719507350066,2972033482752⟩,24,false⟩,none⟩,⟨⟨⟨84947846005810,37572373905408⟩,34,true⟩,none⟩,⟨⟨⟨32773088818,14495514624⟩,29,true⟩,none⟩,⟨⟨⟨47783163635506,21134460321792⟩,30,false⟩,none⟩,⟨⟨⟨56631897642034,25048249270272⟩,35,false⟩,none⟩,⟨⟨⟨18877299213106,8349416423424⟩,35,false⟩,none⟩,⟨⟨⟨2654620201522,1174136684544⟩,29,true⟩,none⟩,⟨⟨⟨2097477688114,927712935936⟩,35,false⟩,none⟩,⟨⟨⟨1327310099506,587068342272⟩,28,true⟩,none⟩,⟨⟨⟨43697451826,19327352832⟩,31,true⟩,none⟩] from rfl] at hr
      fin_cases hr
      · change (63403380965376 * z + 2300438172466) % 746496 = 1687762 % 746496 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 309237645312 = 699159234610 % 309237645312 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 3057647616 = 6913073458 % 3057647616 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 9663676416 = 21848725810 % 9663676416 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 440301256704 = 995482570546 % 440301256704 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 4174708211712 = 9438649558066 % 4174708211712 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 75144747810816 = 169895691998002 % 75144747810816 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 7044820107264 = 15927721124914 % 7044820107264 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 2087354105856 = 4719324777778 % 2087354105856 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 12524124635136 = 28315948667698 % 12524124635136 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 142657607172096 = 322536352799026 % 142657607172096 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 169075682574336 = 382265307021106 % 169075682574336 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 2972033482752 = 6719507350066 % 2972033482752 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 37572373905408 = 84947846005810 % 37572373905408 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 14495514624 = 32773088818 % 14495514624 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 21134460321792 = 47783163635506 % 21134460321792 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 25048249270272 = 56631897642034 % 25048249270272 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 8349416423424 = 18877299213106 % 8349416423424 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 1174136684544 = 2654620201522 % 1174136684544 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 927712935936 = 2097477688114 % 927712935936 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 587068342272 = 1327310099506 % 587068342272 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 19327352832 = 43697451826 % 19327352832 at hmod; omega
  | b4608_2738Path =>
      rw [show CollatzConjecture.Row314JointInterior.b4608_2738 = [⟨⟨⟨1936594,746496⟩,10,false⟩,some (CollatzConjecture.Row314FootInterior.sponsorAt .of81_28 1 (by decide +kernel))⟩,⟨⟨⟨21152772658,8153726976⟩,25,true⟩,none⟩,⟨⟨⟨601678870066,231928233984⟩,33,true⟩,none⟩,⟨⟨⟨64981317973042,25048249270272⟩,35,true⟩,none⟩,⟨⟨⟨61681485420082,23776267862016⟩,27,false⟩,none⟩,⟨⟨⟨50139905842,19327352832⟩,31,true⟩,none⟩] from rfl] at hr
      fin_cases hr
      · change (63403380965376 * z + 2300438172466) % 746496 = 1936594 % 746496 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 8153726976 = 21152772658 % 8153726976 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 231928233984 = 601678870066 % 231928233984 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 25048249270272 = 64981317973042 % 25048249270272 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 23776267862016 = 61681485420082 % 23776267862016 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 19327352832 = 50139905842 % 19327352832 at hmod; omega
  | b13824_178Path =>
      rw [show CollatzConjecture.Row314JointInterior.b13824_178 = [⟨⟨⟨2268370,2239488⟩,10,false⟩,some (CollatzConjecture.Row314FootInterior.sponsorAt .of81_28 1 (by decide +kernel))⟩,⟨⟨⟨19576613170,19327352832⟩,31,true⟩,none⟩,⟨⟨⟨1057137117490,1043677052928⟩,32,false⟩,none⟩,⟨⟨⟨528568558642,521838526464⟩,31,false⟩,none⟩,⟨⟨⟨3010363119154,2972033482752⟩,24,true⟩,none⟩,⟨⟨⟨39153226546,38654705664⟩,32,true⟩,none⟩] from rfl] at hr
      fin_cases hr
      · change (63403380965376 * z + 2300438172466) % 2239488 = 2268370 % 2239488 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 19327352832 = 19576613170 % 19327352832 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 1043677052928 = 1057137117490 % 1043677052928 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 521838526464 = 528568558642 % 521838526464 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 2972033482752 = 3010363119154 % 2972033482752 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 38654705664 = 39153226546 % 38654705664 at hmod; omega
  | b13824_10930Path =>
      rw [show CollatzConjecture.Row314JointInterior.b13824_10930 = [⟨⟨⟨6249682,2239488⟩,10,false⟩,some (CollatzConjecture.Row314FootInterior.sponsorAt .of81_28 1 (by decide +kernel))⟩,⟨⟨⟨862981613362,309237645312⟩,35,false⟩,none⟩,⟨⟨⟨2184422208562,782757789696⟩,30,false⟩,none⟩,⟨⟨⟨26213066502706,9393093476352⟩,32,false⟩,none⟩,⟨⟨⟨33175912292146,11888133931008⟩,26,false⟩,none⟩,⟨⟨⟨431490806578,154618822656⟩,34,true⟩,none⟩] from rfl] at hr
      fin_cases hr
      · change (63403380965376 * z + 2300438172466) % 2239488 = 6249682 % 2239488 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 309237645312 = 862981613362 % 309237645312 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 782757789696 = 2184422208562 % 782757789696 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 9393093476352 = 26213066502706 % 9393093476352 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 11888133931008 = 33175912292146 % 11888133931008 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 154618822656 = 431490806578 % 154618822656 at hmod; omega
  | b13824_12466Path =>
      rw [show CollatzConjecture.Row314JointInterior.b13824_12466 = [⟨⟨⟨6498514,2239488⟩,10,false⟩,some (CollatzConjecture.Row314FootInterior.sponsorAt .of81_28 1 (by decide +kernel))⟩,⟨⟨⟨13628371930930,4696546738176⟩,31,false⟩,none⟩,⟨⟨⟨23660367922,8153726976⟩,25,false⟩,none⟩,⟨⟨⟨897341361202,309237645312⟩,35,true⟩,none⟩] from rfl] at hr
      fin_cases hr
      · change (63403380965376 * z + 2300438172466) % 2239488 = 6498514 % 2239488 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 4696546738176 = 13628371930930 % 4696546738176 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 8153726976 = 23660367922 % 8153726976 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 309237645312 = 897341361202 % 309237645312 at hmod; omega
  | b13824_11442Path =>
      rw [show CollatzConjecture.Row314JointInterior.b13824_11442 = [⟨⟨⟨6332626,2239488⟩,10,false⟩,some (CollatzConjecture.Row314FootInterior.sponsorAt .of81_28 1 (by decide +kernel))⟩,⟨⟨⟨1967478423346,695784701952⟩,33,false⟩,none⟩,⟨⟨⟨4084369924932658,1444408272617472⟩,25,false⟩,none⟩,⟨⟨⟨268929706991410,95105071448064⟩,29,true⟩,none⟩,⟨⟨⟨1912389027471154,676302730297344⟩,35,false⟩,none⟩,⟨⟨⟨1434291770603314,507227047723008⟩,33,false⟩,none⟩,⟨⟨⟨119524314216754,42268920643584⟩,31,true⟩,none⟩,⟨⟨⟨1660059919666,587068342272⟩,28,true⟩,none⟩,⟨⟨⟨983739211570,347892350976⟩,32,false⟩,none⟩,⟨⟨⟨11804870538802,4174708211712⟩,34,false⟩,none⟩,⟨⟨⟨491869605682,173946175488⟩,31,true⟩,none⟩,⟨⟨⟨163956535858,57982058496⟩,31,false⟩,none⟩,⟨⟨⟨13663044658,4831838208⟩,29,true⟩,none⟩] from rfl] at hr
      fin_cases hr
      · change (63403380965376 * z + 2300438172466) % 2239488 = 6332626 % 2239488 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 695784701952 = 1967478423346 % 695784701952 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 1444408272617472 = 4084369924932658 % 1444408272617472 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 95105071448064 = 268929706991410 % 95105071448064 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 676302730297344 = 1912389027471154 % 676302730297344 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 507227047723008 = 1434291770603314 % 507227047723008 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 42268920643584 = 119524314216754 % 42268920643584 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 587068342272 = 1660059919666 % 587068342272 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 347892350976 = 983739211570 % 347892350976 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 4174708211712 = 11804870538802 % 4174708211712 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 173946175488 = 491869605682 % 173946175488 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 57982058496 = 163956535858 % 57982058496 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 4831838208 = 13663044658 % 4831838208 at hmod; omega
  | b13824_12978Path =>
      rw [show CollatzConjecture.Row314JointInterior.b13824_12978 = [⟨⟨⟨6581458,2239488⟩,10,false⟩,some (CollatzConjecture.Row314FootInterior.sponsorAt .of81_28 1 (by decide +kernel))⟩,⟨⟨⟨71887073842,24461180928⟩,25,true⟩,none⟩,⟨⟨⟨1022393940274,347892350976⟩,32,true⟩,none⟩,⟨⟨⟨4089575761714,1391569403904⟩,34,true⟩,none⟩,⟨⟨⟨24537454645042,8349416423424⟩,35,false⟩,none⟩,⟨⟨⟨908794612018,309237645312⟩,35,false⟩,none⟩] from rfl] at hr
      fin_cases hr
      · change (63403380965376 * z + 2300438172466) % 2239488 = 6581458 % 2239488 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 24461180928 = 71887073842 % 24461180928 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 347892350976 = 1022393940274 % 347892350976 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 1391569403904 = 4089575761714 % 1391569403904 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 8349416423424 = 24537454645042 % 8349416423424 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 309237645312 = 908794612018 % 309237645312 at hmod; omega
  | b13824_4274Path =>
      rw [show CollatzConjecture.Row314JointInterior.b13824_4274 = [⟨⟨⟨5171410,2239488⟩,10,false⟩,some (CollatzConjecture.Row314FootInterior.sponsorAt .of81_28 1 (by decide +kernel))⟩,⟨⟨⟨56485589554,24461180928⟩,25,true⟩,none⟩,⟨⟨⟨200837652274,86973087744⟩,30,true⟩,none⟩,⟨⟨⟨401675307058,173946175488⟩,31,true⟩,none⟩,⟨⟨⟨2142268305202,927712935936⟩,35,true⟩,none⟩,⟨⟨⟨10845233289010,4696546738176⟩,31,false⟩,none⟩,⟨⟨⟨267783537970,115964116992⟩,32,false⟩,none⟩,⟨⟨⟨28920622090546,12524124635136⟩,34,true⟩,none⟩,⟨⟨⟨11157647410,4831838208⟩,29,true⟩,none⟩] from rfl] at hr
      fin_cases hr
      · change (63403380965376 * z + 2300438172466) % 2239488 = 5171410 % 2239488 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 24461180928 = 56485589554 % 24461180928 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 86973087744 = 200837652274 % 86973087744 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 173946175488 = 401675307058 % 173946175488 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 927712935936 = 2142268305202 % 927712935936 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 4696546738176 = 10845233289010 % 4696546738176 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 115964116992 = 267783537970 % 115964116992 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 12524124635136 = 28920622090546 % 12524124635136 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 4831838208 = 11157647410 % 4831838208 at hmod; omega
  | b13824_8882Path =>
      rw [show CollatzConjecture.Row314JointInterior.b13824_8882 = [⟨⟨⟨5917906,2239488⟩,10,false⟩,some (CollatzConjecture.Row314FootInterior.sponsorAt .of81_28 1 (by decide +kernel))⟩,⟨⟨⟨28728585010,10871635968⟩,27,true⟩,none⟩,⟨⟨⟨3677258870578,1391569403904⟩,34,false⟩,none⟩,⟨⟨⟨817168637746,309237645312⟩,35,true⟩,none⟩] from rfl] at hr
      fin_cases hr
      · change (63403380965376 * z + 2300438172466) % 2239488 = 5917906 % 2239488 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 10871635968 = 28728585010 % 10871635968 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 1391569403904 = 3677258870578 % 1391569403904 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 309237645312 = 817168637746 % 309237645312 at hmod; omega
  | b41472_18610Path =>
      rw [show CollatzConjecture.Row314JointInterior.b41472_18610 = [⟨⟨⟨831932722,339738624⟩,22,false⟩,none⟩,⟨⟨⟨10222789374514,4174708211712⟩,34,true⟩,none⟩,⟨⟨⟨7667092030258,3131031158784⟩,32,false⟩,none⟩,⟨⟨⟨378621828658,154618822656⟩,34,true⟩,none⟩] from rfl] at hr
      fin_cases hr
      · change (63403380965376 * z + 2300438172466) % 339738624 = 831932722 % 339738624 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 4174708211712 = 10222789374514 % 4174708211712 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 3131031158784 = 7667092030258 % 3131031158784 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 154618822656 = 378621828658 % 154618822656 at hmod; omega
  | b41472_9394Path =>
      rw [show CollatzConjecture.Row314JointInterior.b41472_9394 = [⟨⟨⟨8240338,6718464⟩,10,false⟩,some (CollatzConjecture.Row314FootInterior.sponsorAt .of81_28 1 (by decide +kernel))⟩,⟨⟨⟨284464880434,231928233984⟩,33,false⟩,none⟩,⟨⟨⟨455657734450,371504185344⟩,21,true⟩,none⟩,⟨⟨⟨23041655313202,18786186952704⟩,33,true⟩,none⟩,⟨⟨⟨33752424754,27518828544⟩,22,false⟩,none⟩,⟨⟨⟨1280091958066,1043677052928⟩,32,false⟩,none⟩,⟨⟨⟨47410813234,38654705664⟩,32,false⟩,none⟩] from rfl] at hr
      fin_cases hr
      · change (63403380965376 * z + 2300438172466) % 6718464 = 8240338 % 6718464 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 231928233984 = 284464880434 % 231928233984 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 371504185344 = 455657734450 % 371504185344 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 18786186952704 = 23041655313202 % 18786186952704 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 27518828544 = 33752424754 % 27518828544 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 1043677052928 = 1280091958066 % 1043677052928 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 38654705664 = 47410813234 % 38654705664 at hmod; omega
  | b41472_23218Path =>
      rw [show CollatzConjecture.Row314JointInterior.b41472_23218 = [⟨⟨⟨10479826,6718464⟩,10,false⟩,some (CollatzConjecture.Row314FootInterior.sponsorAt .of81_28 1 (by decide +kernel))⟩,⟨⟨⟨21977788354354,14089640214528⟩,31,false⟩,none⟩,⟨⟨⟨1831482362674,1174136684544⟩,29,false⟩,none⟩,⟨⟨⟨43955576704306,28179280429056⟩,32,false⟩,none⟩,⟨⟨⟨93877779543346,60183678025728⟩,22,false⟩,none⟩,⟨⟨⟨2670301284788530,1711891286065152⟩,30,true⟩,none⟩,⟨⟨⟨915741181234,587068342272⟩,28,false⟩,none⟩,⟨⟨⟨6181252973362,3962711310336⟩,26,true⟩,none⟩,⟨⟨⟨457870590514,293534171136⟩,27,false⟩,none⟩,⟨⟨⟨120591431218,77309411328⟩,33,false⟩,none⟩] from rfl] at hr
      fin_cases hr
      · change (63403380965376 * z + 2300438172466) % 6718464 = 10479826 % 6718464 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 14089640214528 = 21977788354354 % 14089640214528 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 1174136684544 = 1831482362674 % 1174136684544 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 28179280429056 = 43955576704306 % 28179280429056 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 60183678025728 = 93877779543346 % 60183678025728 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 1711891286065152 = 2670301284788530 % 1711891286065152 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 587068342272 = 915741181234 % 587068342272 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 3962711310336 = 6181252973362 % 3962711310336 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 293534171136 = 457870590514 % 293534171136 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 77309411328 = 120591431218 % 77309411328 at hmod; omega
  | b41472_37042Path =>
      rw [show CollatzConjecture.Row314JointInterior.b41472_37042 = [⟨⟨⟨571723570,301989888⟩,25,false⟩,none⟩] from rfl] at hr
      fin_cases hr
      · change (63403380965376 * z + 2300438172466) % 301989888 = 571723570 % 301989888 at hmod; omega
  | b41472_1714Path =>
      rw [show CollatzConjecture.Row314JointInterior.b41472_1714 = [⟨⟨⟨13714642,6718464⟩,10,false⟩,some (CollatzConjecture.Row314FootInterior.sponsorAt .of81_28 1 (by decide +kernel))⟩,⟨⟨⟨299600925490,146767085568⟩,26,false⟩,none⟩,⟨⟨⟨8521981880626,4174708211712⟩,34,false⟩,none⟩,⟨⟨⟨25565945637682,12524124635136⟩,34,false⟩,none⟩,⟨⟨⟨38348918456626,18786186952704⟩,33,true⟩,none⟩,⟨⟨⟨17043963763762,8349416423424⟩,35,true⟩,none⟩,⟨⟨⟨3195743205682,1565515579392⟩,31,false⟩,none⟩,⟨⟨⟨97070699874610,47552535724032⟩,28,true⟩,none⟩,⟨⟨⟨12782972823346,6262062317568⟩,33,true⟩,none⟩,⟨⟨⟨1420330314034,695784701952⟩,33,true⟩,none⟩,⟨⟨⟨5681321358130,2783138807808⟩,35,false⟩,none⟩,⟨⟨⟨690280544636722,338151365148672⟩,34,false⟩,none⟩,⟨⟨⟨345140272318258,169075682574336⟩,33,false⟩,none⟩,⟨⟨⟨230093514878770,112717121716224⟩,34,false⟩,none⟩,⟨⟨⟨315628964146,154618822656⟩,34,true⟩,none⟩] from rfl] at hr
      fin_cases hr
      · change (63403380965376 * z + 2300438172466) % 6718464 = 13714642 % 6718464 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 146767085568 = 299600925490 % 146767085568 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 4174708211712 = 8521981880626 % 4174708211712 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 12524124635136 = 25565945637682 % 12524124635136 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 18786186952704 = 38348918456626 % 18786186952704 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 8349416423424 = 17043963763762 % 8349416423424 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 1565515579392 = 3195743205682 % 1565515579392 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 47552535724032 = 97070699874610 % 47552535724032 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 6262062317568 = 12782972823346 % 6262062317568 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 695784701952 = 1420330314034 % 695784701952 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 2783138807808 = 5681321358130 % 2783138807808 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 338151365148672 = 690280544636722 % 338151365148672 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 169075682574336 = 345140272318258 % 169075682574336 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 112717121716224 = 230093514878770 % 112717121716224 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 154618822656 = 315628964146 % 154618822656 at hmod; omega
  | b41472_15538Path =>
      rw [show CollatzConjecture.Row314JointInterior.b41472_15538 = [⟨⟨⟨34422054706,14495514624⟩,29,false⟩,none⟩,⟨⟨⟨5576372863282,2348273369088⟩,30,false⟩,none⟩,⟨⟨⟨4956775879474,2087354105856⟩,33,true⟩,none⟩,⟨⟨⟨66916474391602,28179280429056⟩,32,false⟩,none⟩,⟨⟨⟨21172790725426,8916100448256⟩,24,false⟩,none⟩,⟨⟨⟨19827103523122,8349416423424⟩,35,true⟩,none⟩,⟨⟨⟨10586395362610,4458050224128⟩,23,true⟩,none⟩,⟨⟨⟨112921550534962,47552535724032⟩,28,false⟩,none⟩,⟨⟨⟨59481310569778,25048249270272⟩,35,true⟩,none⟩,⟨⟨⟨1652258621746,695784701952⟩,33,false⟩,none⟩,⟨⟨⟨9913551729202,4174708211712⟩,34,false⟩,none⟩,⟨⟨⟨4956775861042,2087354105856⟩,33,false⟩,none⟩,⟨⟨⟨401498844760882,169075682574336⟩,33,false⟩,none⟩,⟨⟨⟨602248267141426,253613523861504⟩,32,false⟩,none⟩,⟨⟨⟨535331793014578,225434243432448⟩,35,true⟩,none⟩,⟨⟨⟨59481310334770,25048249270272⟩,35,true⟩,none⟩,⟨⟨⟨183584291122,77309411328⟩,33,false⟩,none⟩] from rfl] at hr
      fin_cases hr
      · change (63403380965376 * z + 2300438172466) % 14495514624 = 34422054706 % 14495514624 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 2348273369088 = 5576372863282 % 2348273369088 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 2087354105856 = 4956775879474 % 2087354105856 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 28179280429056 = 66916474391602 % 28179280429056 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 8916100448256 = 21172790725426 % 8916100448256 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 8349416423424 = 19827103523122 % 8349416423424 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 4458050224128 = 10586395362610 % 4458050224128 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 47552535724032 = 112921550534962 % 47552535724032 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 25048249270272 = 59481310569778 % 25048249270272 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 695784701952 = 1652258621746 % 695784701952 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 4174708211712 = 9913551729202 % 4174708211712 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 2087354105856 = 4956775861042 % 2087354105856 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 169075682574336 = 401498844760882 % 169075682574336 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 253613523861504 = 602248267141426 % 253613523861504 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 225434243432448 = 535331793014578 % 225434243432448 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 25048249270272 = 59481310334770 % 25048249270272 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 77309411328 = 183584291122 % 77309411328 at hmod; omega
  | b41472_17074Path =>
      rw [show CollatzConjecture.Row314JointInterior.b41472_17074 = [⟨⟨⟨16202962,6718464⟩,10,false⟩,some (CollatzConjecture.Row314FootInterior.sponsorAt .of81_28 1 (by decide +kernel))⟩,⟨⟨⟨33980074463026,14089640214528⟩,31,false⟩,none⟩,⟨⟨⟨559342789426,231928233984⟩,33,false⟩,none⟩,⟨⟨⟨90613531887922,37572373905408⟩,34,true⟩,none⟩,⟨⟨⟨372895192882,154618822656⟩,34,true⟩,none⟩] from rfl] at hr
      fin_cases hr
      · change (63403380965376 * z + 2300438172466) % 6718464 = 16202962 % 6718464 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 14089640214528 = 33980074463026 % 14089640214528 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 231928233984 = 559342789426 % 231928233984 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 37572373905408 = 90613531887922 % 37572373905408 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 154618822656 = 372895192882 % 154618822656 at hmod; omega
  | b41472_7858Path =>
      rw [show CollatzConjecture.Row314JointInterior.b41472_7858 = [⟨⟨⟨7991506,6718464⟩,10,false⟩,some (CollatzConjecture.Row314FootInterior.sponsorAt .of81_28 1 (by decide +kernel))⟩,⟨⟨⟨1241437270834,1043677052928⟩,32,false⟩,none⟩,⟨⟨⟨33518806313266,28179280429056⟩,32,true⟩,none⟩,⟨⟨⟨67037612626738,56358560858112⟩,33,true⟩,none⟩,⟨⟨⟨33518806308658,28179280429056⟩,32,false⟩,none⟩,⟨⟨⟨8379701577010,7044820107264⟩,30,false⟩,none⟩,⟨⟨⟨3724311808306,3131031158784⟩,32,false⟩,none⟩,⟨⟨⟨1862155904050,1565515579392⟩,31,false⟩,none⟩,⟨⟨⟨10605559797298,8916100448256⟩,24,true⟩,none⟩,⟨⟨⟨22989579058,19327352832⟩,31,true⟩,none⟩] from rfl] at hr
      fin_cases hr
      · change (63403380965376 * z + 2300438172466) % 6718464 = 7991506 % 6718464 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 1043677052928 = 1241437270834 % 1043677052928 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 28179280429056 = 33518806313266 % 28179280429056 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 56358560858112 = 67037612626738 % 56358560858112 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 28179280429056 = 33518806308658 % 28179280429056 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 7044820107264 = 8379701577010 % 7044820107264 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 3131031158784 = 3724311808306 % 3131031158784 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 1565515579392 = 1862155904050 % 1565515579392 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 8916100448256 = 10605559797298 % 8916100448256 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 19327352832 = 22989579058 % 19327352832 at hmod; omega
  | b41472_21682Path =>
      rw [show CollatzConjecture.Row314JointInterior.b41472_21682 = [⟨⟨⟨16949458,6718464⟩,10,false⟩,some (CollatzConjecture.Row314FootInterior.sponsorAt .of81_28 1 (by decide +kernel))⟩,⟨⟨⟨2633006674738,1043677052928⟩,32,false⟩,none⟩,⟨⟨⟨189576480584242,75144747810816⟩,35,true⟩,none⟩,⟨⟨⟨71091180214066,28179280429056⟩,32,false⟩,none⟩,⟨⟨⟨17772795053362,7044820107264⟩,30,false⟩,none⟩,⟨⟨⟨833099767858,330225942528⟩,24,false⟩,none⟩,⟨⟨⟨15355694921167666,6086724572676096⟩,35,false⟩,none⟩,⟨⟨⟨3838923730291762,1521681143169024⟩,33,true⟩,none⟩,⟨⟨⟨189576480508210,75144747810816⟩,35,true⟩,none⟩,⟨⟨⟨7021351129906,2783138807808⟩,35,true⟩,none⟩,⟨⟨⟨3047461426,1207959552⟩,27,true⟩,none⟩] from rfl] at hr
      fin_cases hr
      · change (63403380965376 * z + 2300438172466) % 6718464 = 16949458 % 6718464 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 1043677052928 = 2633006674738 % 1043677052928 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 75144747810816 = 189576480584242 % 75144747810816 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 28179280429056 = 71091180214066 % 28179280429056 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 7044820107264 = 17772795053362 % 7044820107264 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 330225942528 = 833099767858 % 330225942528 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 6086724572676096 = 15355694921167666 % 6086724572676096 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 1521681143169024 = 3838923730291762 % 1521681143169024 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 75144747810816 = 189576480508210 % 75144747810816 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 2783138807808 = 7021351129906 % 2783138807808 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 1207959552 = 3047461426 % 1207959552 at hmod; omega
  | b41472_35506Path =>
      rw [show CollatzConjecture.Row314JointInterior.b41472_35506 = [⟨⟨⟨19188946,6718464⟩,10,false⟩,some (CollatzConjecture.Row314FootInterior.sponsorAt .of81_28 1 (by decide +kernel))⟩,⟨⟨⟨2980899025714,1043677052928⟩,32,false⟩,none⟩,⟨⟨⟨214624729854514,75144747810816⟩,35,true⟩,none⟩,⟨⟨⟨80484273690418,28179280429056⟩,32,false⟩,none⟩,⟨⟨⟨20121068422450,7044820107264⟩,30,false⟩,none⟩,⟨⟨⟨8942697072946,3131031158784⟩,32,false⟩,none⟩,⟨⟨⟨4471348536370,1565515579392⟩,31,false⟩,none⟩,⟨⟨⟨965811283856434,338151365148672⟩,34,true⟩,none⟩,⟨⟨⟨76397181633586,26748301344768⟩,24,true⟩,none⟩,⟨⟨⟨883229340466,309237645312⟩,35,true⟩,none⟩] from rfl] at hr
      fin_cases hr
      · change (63403380965376 * z + 2300438172466) % 6718464 = 19188946 % 6718464 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 1043677052928 = 2980899025714 % 1043677052928 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 75144747810816 = 214624729854514 % 75144747810816 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 28179280429056 = 80484273690418 % 28179280429056 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 7044820107264 = 20121068422450 % 7044820107264 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 3131031158784 = 8942697072946 % 3131031158784 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 1565515579392 = 4471348536370 % 1565515579392 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 338151365148672 = 965811283856434 % 338151365148672 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 26748301344768 = 76397181633586 % 26748301344768 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 309237645312 = 883229340466 % 309237645312 at hmod; omega
  | b41472_28338Path =>
      rw [show CollatzConjecture.Row314JointInterior.b41472_28338 = [⟨⟨⟨1620665650,603979776⟩,26,false⟩,none⟩,⟨⟨⟨2489342584114,927712935936⟩,35,false⟩,none⟩,⟨⟨⟨103722607666,38654705664⟩,32,true⟩,none⟩,⟨⟨⟨700127605810,260919263232⟩,30,true⟩,none⟩,⟨⟨⟨3241331506,1207959552⟩,27,true⟩,none⟩] from rfl] at hr
      fin_cases hr
      · change (63403380965376 * z + 2300438172466) % 603979776 = 1620665650 % 603979776 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 927712935936 = 2489342584114 % 927712935936 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 38654705664 = 103722607666 % 38654705664 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 260919263232 = 700127605810 % 260919263232 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 1207959552 = 3241331506 % 1207959552 at hmod; omega
  | b41472_16050Path =>
      rw [show CollatzConjecture.Row314JointInterior.b41472_16050 = [⟨⟨⟨16037074,6718464⟩,10,false⟩,some (CollatzConjecture.Row314FootInterior.sponsorAt .of81_28 1 (by decide +kernel))⟩,⟨⟨⟨738154883890,309237645312⟩,35,true⟩,none⟩,⟨⟨⟨1107232325938,463856467968⟩,34,true⟩,none⟩] from rfl] at hr
      fin_cases hr
      · change (63403380965376 * z + 2300438172466) % 6718464 = 16037074 % 6718464 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 309237645312 = 738154883890 % 309237645312 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 463856467968 = 1107232325938 % 463856467968 at hmod; omega
  | b41472_29874Path =>
      rw [show CollatzConjecture.Row314JointInterior.b41472_29874 = [⟨⟨⟨105154264882,38654705664⟩,32,false⟩,none⟩,⟨⟨⟨102209945462578,37572373905408⟩,34,false⟩,none⟩,⟨⟨⟨1197772798258,440301256704⟩,26,false⟩,none⟩,⟨⟨⟨88723910962,32614907904⟩,27,true⟩,none⟩,⟨⟨⟨252655199794,92876046336⟩,19,false⟩,none⟩,⟨⟨⟨689917132246834,253613523861504⟩,32,false⟩,none⟩,⟨⟨⟨1164235160666674,427972821516288⟩,28,true⟩,none⟩,⟨⟨⟨204419891035954,75144747810816⟩,35,true⟩,none⟩,⟨⟨⟨798515200306,293534171136⟩,27,false⟩,none⟩,⟨⟨⟨841234120498,309237645312⟩,35,true⟩,none⟩] from rfl] at hr
      fin_cases hr
      · change (63403380965376 * z + 2300438172466) % 38654705664 = 105154264882 % 38654705664 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 37572373905408 = 102209945462578 % 37572373905408 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 440301256704 = 1197772798258 % 440301256704 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 32614907904 = 88723910962 % 32614907904 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 92876046336 = 252655199794 % 92876046336 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 253613523861504 = 689917132246834 % 253613523861504 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 427972821516288 = 1164235160666674 % 427972821516288 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 75144747810816 = 204419891035954 % 75144747810816 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 293534171136 = 798515200306 % 293534171136 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 309237645312 = 841234120498 % 309237645312 at hmod; omega
  | b41472_6834Path =>
      rw [show CollatzConjecture.Row314JointInterior.b41472_6834 = [⟨⟨⟨14544082,6718464⟩,10,false⟩,some (CollatzConjecture.Row314FootInterior.sponsorAt .of81_28 1 (by decide +kernel))⟩,⟨⟨⟨158860161586,73383542784⟩,25,true⟩,none⟩,⟨⟨⟨2259344521522,1043677052928⟩,32,true⟩,none⟩,⟨⟨⟨9037378086706,4174708211712⟩,34,true⟩,none⟩,⟨⟨⟨334717707826,154618822656⟩,34,false⟩,none⟩,⟨⟨⟨81336403030834,37572373905408⟩,34,false⟩,none⟩,⟨⟨⟨40668201515314,18786186952704⟩,33,true⟩,none⟩,⟨⟨⟨18074756228914,8349416423424⟩,35,false⟩,none⟩,⟨⟨⟨6588248645440306,3043362286338048⟩,34,true⟩,none⟩,⟨⟨⟨4518689057074,2087354105856⟩,33,true⟩,none⟩,⟨⟨⟨669435415858,309237645312⟩,35,false⟩,none⟩,⟨⟨⟨564836135986,260919263232⟩,30,true⟩,none⟩,⟨⟨⟨9037378178866,4174708211712⟩,34,false⟩,none⟩,⟨⟨⟨1004153130802,463856467968⟩,34,true⟩,none⟩,⟨⟨⟨366013816256818,169075682574336⟩,33,true⟩,none⟩,⟨⟨⟨669435420466,309237645312⟩,35,true⟩,none⟩] from rfl] at hr
      fin_cases hr
      · change (63403380965376 * z + 2300438172466) % 6718464 = 14544082 % 6718464 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 73383542784 = 158860161586 % 73383542784 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 1043677052928 = 2259344521522 % 1043677052928 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 4174708211712 = 9037378086706 % 4174708211712 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 154618822656 = 334717707826 % 154618822656 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 37572373905408 = 81336403030834 % 37572373905408 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 18786186952704 = 40668201515314 % 18786186952704 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 8349416423424 = 18074756228914 % 8349416423424 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 3043362286338048 = 6588248645440306 % 3043362286338048 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 2087354105856 = 4518689057074 % 2087354105856 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 309237645312 = 669435415858 % 309237645312 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 260919263232 = 564836135986 % 260919263232 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 4174708211712 = 9037378178866 % 4174708211712 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 463856467968 = 1004153130802 % 463856467968 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 169075682574336 = 366013816256818 % 169075682574336 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 309237645312 = 669435420466 % 309237645312 at hmod; omega
  | b41472_3762Path =>
      rw [show CollatzConjecture.Row314JointInterior.b41472_3762 = [⟨⟨⟨323264470834,154618822656⟩,34,false⟩,none⟩,⟨⟨⟨646528939570,309237645312⟩,35,false⟩,none⟩,⟨⟨⟨41942381130802,20061226008576⟩,22,false⟩,none⟩,⟨⟨⟨471319597013554,225434243432448⟩,35,false⟩,none⟩,⟨⟨⟨2013234294274354,962938848411648⟩,26,true⟩,none⟩,⟨⟨⟨4241876373121330,2028908190892032⟩,35,true⟩,none⟩,⟨⟨⟨157106532340018,75144747810816⟩,35,true⟩,none⟩,⟨⟨⟨969793406002,463856467968⟩,34,false⟩,none⟩,⟨⟨⟨17456281306930,8349416423424⟩,35,false⟩,none⟩,⟨⟨⟨176744848232242,84537841287168⟩,32,false⟩,none⟩,⟨⟨⟨6546105489970,3131031158784⟩,32,false⟩,none⟩,⟨⟨⟨706979392915762,338151365148672⟩,34,true⟩,none⟩,⟨⟨⟨4364070326578,2087354105856⟩,33,true⟩,none⟩,⟨⟨⟨1227394777906,587068342272⟩,28,true⟩,none⟩,⟨⟨⟨49709488508722,23776267862016⟩,27,false⟩,none⟩,⟨⟨⟨530234544093490,253613523861504⟩,32,false⟩,none⟩,⟨⟨⟨149128465526578,71328803586048⟩,27,true⟩,none⟩,⟨⟨⟨335539047435058,160489808068608⟩,25,false⟩,none⟩,⟨⟨⟨2182035160882,1043677052928⟩,32,true⟩,none⟩] from rfl] at hr
      fin_cases hr
      · change (63403380965376 * z + 2300438172466) % 154618822656 = 323264470834 % 154618822656 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 309237645312 = 646528939570 % 309237645312 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 20061226008576 = 41942381130802 % 20061226008576 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 225434243432448 = 471319597013554 % 225434243432448 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 962938848411648 = 2013234294274354 % 962938848411648 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 2028908190892032 = 4241876373121330 % 2028908190892032 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 75144747810816 = 157106532340018 % 75144747810816 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 463856467968 = 969793406002 % 463856467968 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 8349416423424 = 17456281306930 % 8349416423424 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 84537841287168 = 176744848232242 % 84537841287168 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 3131031158784 = 6546105489970 % 3131031158784 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 338151365148672 = 706979392915762 % 338151365148672 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 2087354105856 = 4364070326578 % 2087354105856 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 587068342272 = 1227394777906 % 587068342272 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 23776267862016 = 49709488508722 % 23776267862016 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 253613523861504 = 530234544093490 % 253613523861504 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 71328803586048 = 149128465526578 % 71328803586048 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 160489808068608 = 335539047435058 % 160489808068608 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 1043677052928 = 2182035160882 % 1043677052928 at hmod; omega
  | b41472_17586Path =>
      rw [show CollatzConjecture.Row314JointInterior.b41472_17586 = [⟨⟨⟨16285906,6718464⟩,10,false⟩,some (CollatzConjecture.Row314FootInterior.sponsorAt .of81_28 1 (by decide +kernel))⟩,⟨⟨⟨210827287090,86973087744⟩,30,false⟩,none⟩,⟨⟨⟨204924123057970,84537841287168⟩,32,false⟩,none⟩,⟨⟨⟨1383237830642482,570630428688384⟩,30,false⟩,none⟩,⟨⟨⟨2459089476697906,1014454095446016⟩,34,true⟩,none⟩,⟨⟨⟨900545462578,371504185344⟩,21,true⟩,none⟩,⟨⟨⟨45538694009650,18786186952704⟩,33,true⟩,none⟩,⟨⟨⟨66707071282,27518828544⟩,22,false⟩,none⟩,⟨⟨⟨93701016370,38654705664⟩,32,true⟩,none⟩] from rfl] at hr
      fin_cases hr
      · change (63403380965376 * z + 2300438172466) % 6718464 = 16285906 % 6718464 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 86973087744 = 210827287090 % 86973087744 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 84537841287168 = 204924123057970 % 84537841287168 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 570630428688384 = 1383237830642482 % 570630428688384 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 1014454095446016 = 2459089476697906 % 1014454095446016 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 371504185344 = 900545462578 % 371504185344 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 18786186952704 = 45538694009650 % 18786186952704 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 27518828544 = 66707071282 % 27518828544 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 38654705664 = 93701016370 % 38654705664 at hmod; omega
  | b41472_22194Path =>
      rw [show CollatzConjecture.Row314JointInterior.b41472_22194 = [⟨⟨⟨463603762,301989888⟩,25,false⟩,none⟩] from rfl] at hr
      fin_cases hr
      · change (63403380965376 * z + 2300438172466) % 301989888 = 463603762 % 301989888 at hmod; omega
  | b41472_13490Path =>
      rw [show CollatzConjecture.Row314JointInterior.b41472_13490 = [⟨⟨⟨15622354,6718464⟩,10,false⟩,some (CollatzConjecture.Row314FootInterior.sponsorAt .of81_28 1 (by decide +kernel))⟩,⟨⟨⟨75839007538,32614907904⟩,27,true⟩,none⟩,⟨⟨⟨2157198439474,927712935936⟩,35,true⟩,none⟩,⟨⟨⟨719066147122,309237645312⟩,35,true⟩,none⟩] from rfl] at hr
      fin_cases hr
      · change (63403380965376 * z + 2300438172466) % 6718464 = 15622354 % 6718464 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 32614907904 = 75839007538 % 32614907904 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 927712935936 = 2157198439474 % 927712935936 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 309237645312 = 719066147122 % 309237645312 at hmod; omega
  | b41472_41138Path =>
      rw [show CollatzConjecture.Row314JointInterior.b41472_41138 = [⟨⟨⟨13382866,6718464⟩,10,false⟩,some (CollatzConjecture.Row314FootInterior.sponsorAt .of81_28 1 (by decide +kernel))⟩,⟨⟨⟨146176586290,73383542784⟩,25,true⟩,none⟩,⟨⟨⟨519738974002,260919263232⟩,30,true⟩,none⟩,⟨⟨⟨153996733234,77309411328⟩,33,true⟩,none⟩] from rfl] at hr
      fin_cases hr
      · change (63403380965376 * z + 2300438172466) % 6718464 = 13382866 % 6718464 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 73383542784 = 146176586290 % 73383542784 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 260919263232 = 519738974002 % 260919263232 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 77309411328 = 153996733234 % 77309411328 at hmod; omega
  | b124416_46258Path =>
      rw [show CollatzConjecture.Row314JointInterior.b124416_46258 = [⟨⟨⟨2417379634,1019215872⟩,22,false⟩,none⟩,⟨⟨⟨2406085643160370,1014454095446016⟩,34,false⟩,none⟩,⟨⟨⟨14852380513330,6262062317568⟩,33,true⟩,none⟩,⟨⟨⟨12531696058162,5283615080448⟩,28,true⟩,none⟩,⟨⟨⟨183362722354,77309411328⟩,33,true⟩,none⟩] from rfl] at hr
      fin_cases hr
      · change (63403380965376 * z + 2300438172466) % 1019215872 = 2417379634 % 1019215872 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 1014454095446016 = 2406085643160370 % 1014454095446016 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 6262062317568 = 14852380513330 % 6262062317568 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 5283615080448 = 12531696058162 % 5283615080448 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 77309411328 = 183362722354 % 77309411328 at hmod; omega
  | b124416_73906Path =>
      rw [show CollatzConjecture.Row314JointInterior.b124416_73906 = [⟨⟨⟨52283602,20155392⟩,10,false⟩,some (CollatzConjecture.Row314FootInterior.sponsorAt .of81_28 1 (by decide +kernel))⟩,⟨⟨⟨109646660800306,42268920643584⟩,31,false⟩,none⟩,⟨⟨⟨21658599663922,8349416423424⟩,35,true⟩,none⟩,⟨⟨⟨10829299834162,4174708211712⟩,34,false⟩,none⟩,⟨⟨⟨986819947388722,380420285792256⟩,31,false⟩,none⟩,⟨⟨⟨1665258661218610,641959232274432⟩,27,true⟩,none⟩,⟨⟨⟨2631519859700530,1014454095446016⟩,34,false⟩,none⟩,⟨⟨⟨3045740578354,1174136684544⟩,29,true⟩,none⟩,⟨⟨⟨802170358066,309237645312⟩,35,true⟩,none⟩] from rfl] at hr
      fin_cases hr
      · change (63403380965376 * z + 2300438172466) % 20155392 = 52283602 % 20155392 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 42268920643584 = 109646660800306 % 42268920643584 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 8349416423424 = 21658599663922 % 8349416423424 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 4174708211712 = 10829299834162 % 4174708211712 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 380420285792256 = 986819947388722 % 380420285792256 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 641959232274432 = 1665258661218610 % 641959232274432 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 1014454095446016 = 2631519859700530 % 1014454095446016 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 1174136684544 = 3045740578354 % 1174136684544 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 309237645312 = 802170358066 % 309237645312 at hmod; omega
  | b124416_115378Path =>
      rw [show CollatzConjecture.Row314JointInterior.b124416_115378 = [⟨⟨⟨59002066,20155392⟩,10,false⟩,some (CollatzConjecture.Row314FootInterior.sponsorAt .of81_28 1 (by decide +kernel))⟩,⟨⟨⟨452624785714,154618822656⟩,34,true⟩,none⟩] from rfl] at hr
      fin_cases hr
      · change (63403380965376 * z + 2300438172466) % 20155392 = 59002066 % 20155392 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 154618822656 = 452624785714 % 154618822656 at hmod; omega
  | b124416_6322Path =>
      rw [show CollatzConjecture.Row314JointInterior.b124416_6322 = [⟨⟨⟨29727629362,14495514624⟩,29,false⟩,none⟩,⟨⟨⟨346743068914738,169075682574336⟩,33,false⟩,none⟩,⟨⟨⟨25684671771442,12524124635136⟩,34,true⟩,none⟩,⟨⟨⟨713463104818,347892350976⟩,32,true⟩,none⟩,⟨⟨⟨356731552306,173946175488⟩,31,true⟩,none⟩,⟨⟨⟨267548663602,130459631616⟩,29,false⟩,none⟩,⟨⟨⟨4280778606898,2087354105856⟩,33,false⟩,none⟩,⟨⟨⟨25684671640114,12524124635136⟩,34,false⟩,none⟩,⟨⟨⟨33443582770,16307453952⟩,26,false⟩,none⟩,⟨⟨⟨951284132146,463856467968⟩,34,false⟩,none⟩,⟨⟨⟨634189418290,309237645312⟩,35,false⟩,none⟩,⟨⟨⟨51369342897970,25048249270272⟩,35,false⟩,none⟩,⟨⟨⟨57790510760242,28179280429056⟩,32,true⟩,none⟩,⟨⟨⟨38527007173426,18786186952704⟩,33,false⟩,none⟩,⟨⟨⟨1902568255282,927712935936⟩,35,false⟩,none⟩,⟨⟨⟨237821031730,115964116992⟩,32,false⟩,none⟩,⟨⟨⟨158547354418,77309411328⟩,33,false⟩,none⟩,⟨⟨⟨1040229192448306,507227047723008⟩,33,true⟩,none⟩,⟨⟨⟨1902568252978,927712935936⟩,35,false⟩,none⟩,⟨⟨⟨16721791282,8153726976⟩,25,true⟩,none⟩] from rfl] at hr
      fin_cases hr
      · change (63403380965376 * z + 2300438172466) % 14495514624 = 29727629362 % 14495514624 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 169075682574336 = 346743068914738 % 169075682574336 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 12524124635136 = 25684671771442 % 12524124635136 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 347892350976 = 713463104818 % 347892350976 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 173946175488 = 356731552306 % 173946175488 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 130459631616 = 267548663602 % 130459631616 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 2087354105856 = 4280778606898 % 2087354105856 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 12524124635136 = 25684671640114 % 12524124635136 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 16307453952 = 33443582770 % 16307453952 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 463856467968 = 951284132146 % 463856467968 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 309237645312 = 634189418290 % 309237645312 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 25048249270272 = 51369342897970 % 25048249270272 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 28179280429056 = 57790510760242 % 28179280429056 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 18786186952704 = 38527007173426 % 18786186952704 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 927712935936 = 1902568255282 % 927712935936 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 115964116992 = 237821031730 % 115964116992 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 77309411328 = 158547354418 % 77309411328 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 507227047723008 = 1040229192448306 % 507227047723008 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 927712935936 = 1902568252978 % 927712935936 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 8153726976 = 16721791282 % 8153726976 at hmod; omega
  | b124416_89266Path =>
      rw [show CollatzConjecture.Row314JointInterior.b124416_89266 = [⟨⟨⟨54771922,20155392⟩,10,false⟩,some (CollatzConjecture.Row314FootInterior.sponsorAt .of81_28 1 (by decide +kernel))⟩,⟨⟨⟨8508521935666,3131031158784⟩,32,false⟩,none⟩,⟨⟨⟨612613579371058,225434243432448⟩,35,true⟩,none⟩,⟨⟨⟨229730092259122,84537841287168⟩,32,false⟩,none⟩,⟨⟨⟨57432523064626,21134460321792⟩,30,false⟩,none⟩,⟨⟨⟨918920368991026,338151365148672⟩,34,false⟩,none⟩,⟨⟨⟨102102263221042,37572373905408⟩,34,false⟩,none⟩,⟨⟨⟨327096166500658,120367356051456⟩,23,false⟩,none⟩,⟨⟨⟨13956103104028210,5135673858195456⟩,30,false⟩,none⟩,⟨⟨⟨16540566641809714,6086724572676096⟩,35,true⟩,none⟩,⟨⟨⟨1550678122669618,570630428688384⟩,30,false⟩,none⟩,⟨⟨⟨5513522213928754,2028908190892032⟩,35,false⟩,none⟩,⟨⟨⟨8270283320893234,3043362286338048⟩,34,true⟩,none⟩,⟨⟨⟨1744512888001330,641959232274432⟩,27,true⟩,none⟩,⟨⟨⟨2127130483762,782757789696⟩,30,true⟩,none⟩,⟨⟨⟨840347845426,309237645312⟩,35,false⟩,none⟩,⟨⟨⟨420173922610,154618822656⟩,34,false⟩,none⟩] from rfl] at hr
      fin_cases hr
      · change (63403380965376 * z + 2300438172466) % 20155392 = 54771922 % 20155392 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 3131031158784 = 8508521935666 % 3131031158784 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 225434243432448 = 612613579371058 % 225434243432448 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 84537841287168 = 229730092259122 % 84537841287168 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 21134460321792 = 57432523064626 % 21134460321792 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 338151365148672 = 918920368991026 % 338151365148672 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 37572373905408 = 102102263221042 % 37572373905408 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 120367356051456 = 327096166500658 % 120367356051456 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 5135673858195456 = 13956103104028210 % 5135673858195456 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 6086724572676096 = 16540566641809714 % 6086724572676096 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 570630428688384 = 1550678122669618 % 570630428688384 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 2028908190892032 = 5513522213928754 % 2028908190892032 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 3043362286338048 = 8270283320893234 % 3043362286338048 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 641959232274432 = 1744512888001330 % 641959232274432 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 782757789696 = 2127130483762 % 782757789696 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 309237645312 = 840347845426 % 309237645312 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 154618822656 = 420173922610 % 154618822656 at hmod; omega
  | b124416_20146Path =>
      rw [show CollatzConjecture.Row314JointInterior.b124416_20146 = [⟨⟨⟨23419090,20155392⟩,10,false⟩,some (CollatzConjecture.Row314FootInterior.sponsorAt .of81_28 1 (by decide +kernel))⟩,⟨⟨⟨44913938482,38654705664⟩,32,true⟩,none⟩] from rfl] at hr
      fin_cases hr
      · change (63403380965376 * z + 2300438172466) % 20155392 = 23419090 % 20155392 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 38654705664 = 44913938482 % 38654705664 at hmod; omega
  | b124416_103090Path =>
      rw [show CollatzConjecture.Row314JointInterior.b124416_103090 = [⟨⟨⟨874707590962,309237645312⟩,35,false⟩,none⟩,⟨⟨⟨5604449711410,1981355655168⟩,25,false⟩,none⟩,⟨⟨⟨3228163033773106,1141260857376768⟩,31,false⟩,none⟩,⟨⟨⟨159415458457906,56358560858112⟩,33,true⟩,none⟩,⟨⟨⟨984046039858,347892350976⟩,32,true⟩,none⟩,⟨⟨⟨1312061386546,463856467968⟩,34,true⟩,none⟩,⟨⟨⟨2952138119986,1043677052928⟩,32,false⟩,none⟩,⟨⟨⟨591094305586,208971104256⟩,17,true⟩,none⟩,⟨⟨⟨2624122761778,927712935936⟩,35,false⟩,none⟩,⟨⟨⟨4203337266226,1486016741376⟩,23,false⟩,none⟩,⟨⟨⟨5904276214834,2087354105856⟩,33,true⟩,none⟩,⟨⟨⟨4981733056306,1761205026816⟩,28,true⟩,none⟩,⟨⟨⟨1968092070706,695784701952⟩,33,false⟩,none⟩,⟨⟨⟨538027169831218,190210142896128⟩,30,false⟩,none⟩,⟨⟨⟨4981733054002,1761205026816⟩,28,true⟩,none⟩,⟨⟨⟨70851314545714,25048249270272⟩,35,true⟩,none⟩,⟨⟨⟨2624122759474,927712935936⟩,35,false⟩,none⟩,⟨⟨⟨3936184139314,1391569403904⟩,34,true⟩,none⟩,⟨⟨⟨1434739118782258,507227047723008⟩,33,false⟩,none⟩,⟨⟨⟨37830035358514,13374150672384⟩,23,true⟩,none⟩,⟨⟨⟨23063578930,8153726976⟩,25,true⟩,none⟩] from rfl] at hr
      fin_cases hr
      · change (63403380965376 * z + 2300438172466) % 309237645312 = 874707590962 % 309237645312 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 1981355655168 = 5604449711410 % 1981355655168 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 1141260857376768 = 3228163033773106 % 1141260857376768 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 56358560858112 = 159415458457906 % 56358560858112 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 347892350976 = 984046039858 % 347892350976 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 463856467968 = 1312061386546 % 463856467968 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 1043677052928 = 2952138119986 % 1043677052928 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 208971104256 = 591094305586 % 208971104256 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 927712935936 = 2624122761778 % 927712935936 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 1486016741376 = 4203337266226 % 1486016741376 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 2087354105856 = 5904276214834 % 2087354105856 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 1761205026816 = 4981733056306 % 1761205026816 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 695784701952 = 1968092070706 % 695784701952 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 190210142896128 = 538027169831218 % 190210142896128 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 1761205026816 = 4981733054002 % 1761205026816 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 25048249270272 = 70851314545714 % 25048249270272 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 927712935936 = 2624122759474 % 927712935936 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 1391569403904 = 3936184139314 % 1391569403904 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 507227047723008 = 1434739118782258 % 507227047723008 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 13374150672384 = 37830035358514 % 13374150672384 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 8153726976 = 23063578930 % 8153726976 at hmod; omega
  | b124416_33970Path =>
      rw [show CollatzConjecture.Row314JointInterior.b124416_33970 = [⟨⟨⟨25658578,20155392⟩,10,false⟩,some (CollatzConjecture.Row314FootInterior.sponsorAt .of81_28 1 (by decide +kernel))⟩,⟨⟨⟨147626716978,115964116992⟩,32,false⟩,none⟩,⟨⟨⟨105097535794,82556485632⟩,22,false⟩,none⟩,⟨⟨⟨98417811250,77309411328⟩,33,true⟩,none⟩] from rfl] at hr
      fin_cases hr
      · change (63403380965376 * z + 2300438172466) % 20155392 = 25658578 % 20155392 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 115964116992 = 147626716978 % 115964116992 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 82556485632 = 105097535794 % 82556485632 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 77309411328 = 98417811250 % 77309411328 at hmod; omega
  | b124416_44722Path =>
      rw [show CollatzConjecture.Row314JointInterior.b124416_44722 = [⟨⟨⟨47555794,20155392⟩,10,false⟩,some (CollatzConjecture.Row314FootInterior.sponsorAt .of81_28 1 (by decide +kernel))⟩,⟨⟨⟨1038872171314,440301256704⟩,26,false⟩,none⟩,⟨⟨⟨29550141761842,12524124635136⟩,34,false⟩,none⟩,⟨⟨⟨88650425281330,37572373905408⟩,34,false⟩,none⟩,⟨⟨⟨132975637922098,56358560858112⟩,33,true⟩,none⟩,⟨⟨⟨59100283526194,25048249270272⟩,35,true⟩,none⟩,⟨⟨⟨364816564786,154618822656⟩,34,true⟩,none⟩,⟨⟨⟨91204141618,38654705664⟩,32,false⟩,none⟩] from rfl] at hr
      fin_cases hr
      · change (63403380965376 * z + 2300438172466) % 20155392 = 47555794 % 20155392 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 440301256704 = 1038872171314 % 440301256704 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 12524124635136 = 29550141761842 % 12524124635136 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 37572373905408 = 88650425281330 % 37572373905408 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 56358560858112 = 132975637922098 % 56358560858112 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 25048249270272 = 59100283526194 % 25048249270272 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 154618822656 = 364816564786 % 154618822656 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 38654705664 = 91204141618 % 38654705664 at hmod; omega
  | b124416_86194Path =>
      rw [show CollatzConjecture.Row314JointInterior.b124416_86194 = [⟨⟨⟨54274258,20155392⟩,10,false⟩,some (CollatzConjecture.Row314FootInterior.sponsorAt .of81_28 1 (by decide +kernel))⟩,⟨⟨⟨416356173874,154618822656⟩,34,true⟩,none⟩,⟨⟨⟨832712347954,309237645312⟩,35,true⟩,none⟩] from rfl] at hr
      fin_cases hr
      · change (63403380965376 * z + 2300438172466) % 20155392 = 54274258 % 20155392 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 154618822656 = 416356173874 % 154618822656 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 309237645312 = 832712347954 % 309237645312 at hmod; omega
  | b124416_113842Path =>
      rw [show CollatzConjecture.Row314JointInterior.b124416_113842 = [⟨⟨⟨58753234,20155392⟩,10,false⟩,some (CollatzConjecture.Row314FootInterior.sponsorAt .of81_28 1 (by decide +kernel))⟩,⟨⟨⟨641741992498,220150628352⟩,25,true⟩,none⟩,⟨⟨⟨450715912498,154618822656⟩,34,true⟩,none⟩,⟨⟨⟨901431825202,309237645312⟩,35,true⟩,none⟩] from rfl] at hr
      fin_cases hr
      · change (63403380965376 * z + 2300438172466) % 20155392 = 58753234 % 20155392 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 220150628352 = 641741992498 % 220150628352 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 154618822656 = 450715912498 % 154618822656 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 309237645312 = 901431825202 % 309237645312 at hmod; omega
  | b124416_42162Path =>
      rw [show CollatzConjecture.Row314JointInterior.b124416_42162 = [⟨⟨⟨67806581554,28991029248⟩,30,false⟩,none⟩,⟨⟨⟨175754663202610,75144747810816⟩,35,false⟩,none⟩,⟨⟨⟨131815997424946,56358560858112⟩,33,false⟩,none⟩,⟨⟨⟨43938665807410,18786186952704⟩,33,true⟩,none⟩,⟨⟨⟨977517314866,417942208512⟩,18,true⟩,none⟩,⟨⟨⟨375366648913714,160489808068608⟩,25,false⟩,none⟩,⟨⟨⟨723270219058,309237645312⟩,35,true⟩,none⟩,⟨⟨⟨98861998085938,42268920643584⟩,31,false⟩,none⟩,⟨⟨⟨74146498564402,31701690482688⟩,29,false⟩,none⟩,⟨⟨⟨21354191586579250,9130086859014144⟩,34,true⟩,none⟩,⟨⟨⟨148292997129010,63403380965376⟩,30,true⟩,none⟩,⟨⟨⟨263631994896178,112717121716224⟩,34,true⟩,none⟩,⟨⟨⟨2169810657586,927712935936⟩,35,true⟩,none⟩] from rfl] at hr
      fin_cases hr
      · change (63403380965376 * z + 2300438172466) % 28991029248 = 67806581554 % 28991029248 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 75144747810816 = 175754663202610 % 75144747810816 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 56358560858112 = 131815997424946 % 56358560858112 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 18786186952704 = 43938665807410 % 18786186952704 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 417942208512 = 977517314866 % 417942208512 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 160489808068608 = 375366648913714 % 160489808068608 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 309237645312 = 723270219058 % 309237645312 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 42268920643584 = 98861998085938 % 42268920643584 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 31701690482688 = 74146498564402 % 31701690482688 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 9130086859014144 = 21354191586579250 % 9130086859014144 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 63403380965376 = 148292997129010 % 63403380965376 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 112717121716224 = 263631994896178 % 112717121716224 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 927712935936 = 2169810657586 % 927712935936 at hmod; omega
  | b124416_60594Path =>
      rw [show CollatzConjecture.Row314JointInterior.b124416_60594 = [⟨⟨⟨1502115634,603979776⟩,26,false⟩,none⟩,⟨⟨⟨769083208498,309237645312⟩,35,false⟩,none⟩,⟨⟨⟨10382623314994,4174708211712⟩,34,true⟩,none⟩,⟨⟨⟨384541604146,154618822656⟩,34,true⟩,none⟩,⟨⟨⟨1231922594098,495338913792⟩,23,false⟩,none⟩,⟨⟨⟨144203102002,57982058496⟩,31,true⟩,none⟩,⟨⟨⟨10382623344946,4174708211712⟩,34,false⟩,none⟩,⟨⟨⟨39421523012914,15850845241344⟩,28,true⟩,none⟩,⟨⟨⟨140165415157042,56358560858112⟩,33,false⟩,none⟩,⟨⟨⟨6921748896562,2783138807808⟩,35,true⟩,none⟩,⟨⟨⟨5191311672370,2087354105856⟩,33,true⟩,none⟩] from rfl] at hr
      fin_cases hr
      · change (63403380965376 * z + 2300438172466) % 603979776 = 1502115634 % 603979776 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 309237645312 = 769083208498 % 309237645312 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 4174708211712 = 10382623314994 % 4174708211712 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 154618822656 = 384541604146 % 154618822656 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 495338913792 = 1231922594098 % 495338913792 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 57982058496 = 144203102002 % 57982058496 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 4174708211712 = 10382623344946 % 4174708211712 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 15850845241344 = 39421523012914 % 15850845241344 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 56358560858112 = 140165415157042 % 56358560858112 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 2783138807808 = 6921748896562 % 2783138807808 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 2087354105856 = 5191311672370 % 2087354105856 at hmod; omega
  | b124416_32946Path =>
      rw [show CollatzConjecture.Row314JointInterior.b124416_32946 = [⟨⟨⟨45648082,20155392⟩,10,false⟩,some (CollatzConjecture.Row314FootInterior.sponsorAt .of81_28 1 (by decide +kernel))⟩,⟨⟨⟨3151636763698,1391569403904⟩,34,false⟩,none⟩,⟨⟨⟨87545465650,38654705664⟩,32,true⟩,none⟩,⟨⟨⟨175090931506,77309411328⟩,33,true⟩,none⟩] from rfl] at hr
      fin_cases hr
      · change (63403380965376 * z + 2300438172466) % 20155392 = 45648082 % 20155392 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 1391569403904 = 3151636763698 % 1391569403904 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 38654705664 = 87545465650 % 38654705664 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 77309411328 = 175090931506 % 77309411328 at hmod; omega
  | b124416_9906Path =>
      rw [show CollatzConjecture.Row314JointInterior.b124416_9906 = [⟨⟨⟨41915602,20155392⟩,10,false⟩,some (CollatzConjecture.Row314FootInterior.sponsorAt .of81_28 1 (by decide +kernel))⟩,⟨⟨⟨542613509938,260919263232⟩,30,false⟩,none⟩,⟨⟨⟨52090896941362,25048249270272⟩,35,false⟩,none⟩,⟨⟨⟨296673936486706,142657607172096⟩,28,false⟩,none⟩,⟨⟨⟨18987131935150642,9130086859014144⟩,34,false⟩,none⟩,⟨⟨⟨1582260994595890,760840571584512⟩,32,true⟩,none⟩,⟨⟨⟨3164521989191986,1521681143169024⟩,33,true⟩,none⟩,⟨⟨⟨43951694293810,21134460321792⟩,30,false⟩,none⟩,⟨⟨⟨2002549071262258,962938848411648⟩,26,true⟩,none⟩,⟨⟨⟨6329043978310450,3043362286338048⟩,34,true⟩,none⟩,⟨⟨⟨321548746546,154618822656⟩,34,true⟩,none⟩] from rfl] at hr
      fin_cases hr
      · change (63403380965376 * z + 2300438172466) % 20155392 = 41915602 % 20155392 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 260919263232 = 542613509938 % 260919263232 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 25048249270272 = 52090896941362 % 25048249270272 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 142657607172096 = 296673936486706 % 142657607172096 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 9130086859014144 = 18987131935150642 % 9130086859014144 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 760840571584512 = 1582260994595890 % 760840571584512 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 1521681143169024 = 3164521989191986 % 1521681143169024 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 21134460321792 = 43951694293810 % 21134460321792 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 962938848411648 = 2002549071262258 % 962938848411648 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 3043362286338048 = 6329043978310450 % 3043362286338048 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 154618822656 = 321548746546 % 154618822656 at hmod; omega
  | b124416_51378Path =>
      rw [show CollatzConjecture.Row314JointInterior.b124416_51378 = [⟨⟨⟨48634066,20155392⟩,10,false⟩,some (CollatzConjecture.Row314FootInterior.sponsorAt .of81_28 1 (by decide +kernel))⟩,⟨⟨⟨746176709170,309237645312⟩,35,false⟩,none⟩] from rfl] at hr
      fin_cases hr
      · change (63403380965376 * z + 2300438172466) % 20155392 = 48634066 % 20155392 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 309237645312 = 746176709170 % 309237645312 at hmod; omega
  | b124416_23730Path =>
      rw [show CollatzConjecture.Row314JointInterior.b124416_23730 = [⟨⟨⟨11506862386,9663676416⟩,30,false⟩,none⟩] from rfl] at hr
      fin_cases hr
      · change (63403380965376 * z + 2300438172466) % 9663676416 = 11506862386 % 9663676416 at hmod; omega
  | b124416_65202Path =>
      rw [show CollatzConjecture.Row314JointInterior.b124416_65202 = [⟨⟨⟨50873554,20155392⟩,10,false⟩,some (CollatzConjecture.Row314FootInterior.sponsorAt .of81_28 1 (by decide +kernel))⟩,⟨⟨⟨658577626930,260919263232⟩,30,false⟩,none⟩,⟨⟨⟨439051751218,173946175488⟩,31,true⟩,none⟩,⟨⟨⟨208378077490,82556485632⟩,22,true⟩,none⟩,⟨⟨⟨390268223794,154618822656⟩,34,true⟩,none⟩] from rfl] at hr
      fin_cases hr
      · change (63403380965376 * z + 2300438172466) % 20155392 = 50873554 % 20155392 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 260919263232 = 658577626930 % 260919263232 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 173946175488 = 439051751218 % 173946175488 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 82556485632 = 208378077490 % 82556485632 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 154618822656 = 390268223794 % 154618822656 at hmod; omega
  | b124416_106674Path =>
      rw [show CollatzConjecture.Row314JointInterior.b124416_106674 = [⟨⟨⟨57592018,20155392⟩,10,false⟩,some (CollatzConjecture.Row314FootInterior.sponsorAt .of81_28 1 (by decide +kernel))⟩,⟨⟨⟨629058417202,220150628352⟩,25,true⟩,none⟩,⟨⟨⟨8946608601394,3131031158784⟩,32,true⟩,none⟩,⟨⟨⟨35786434406194,12524124635136⟩,34,true⟩,none⟩,⟨⟨⟨110451958066,38654705664⟩,32,true⟩,none⟩] from rfl] at hr
      fin_cases hr
      · change (63403380965376 * z + 2300438172466) % 20155392 = 57592018 % 20155392 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 220150628352 = 629058417202 % 220150628352 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 3131031158784 = 8946608601394 % 3131031158784 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 12524124635136 = 35786434406194 % 12524124635136 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 38654705664 = 110451958066 % 38654705664 at hmod; omega
  | b124416_37554Path =>
      rw [show CollatzConjecture.Row314JointInterior.b124416_37554 = [⟨⟨⟨5561070130,2415919104⟩,28,false⟩,none⟩,⟨⟨⟨3203176398130,1391569403904⟩,34,false⟩,none⟩,⟨⟨⟨2335115594289970,1014454095446016⟩,34,false⟩,none⟩,⟨⟨⟨4804764597298,2087354105856⟩,33,true⟩,none⟩,⟨⟨⟨19219058389810,8349416423424⟩,35,false⟩,none⟩,⟨⟨⟨518914576525618,225434243432448⟩,35,true⟩,none⟩,⟨⟨⟨4054020129586,1761205026816⟩,28,true⟩,none⟩,⟨⟨⟨164187815251762,71328803586048⟩,27,false⟩,none⟩,⟨⟨⟨1751336696019250,760840571584512⟩,32,false⟩,none⟩,⟨⟨⟨492563445755698,213986410758144⟩,27,true⟩,none⟩,⟨⟨⟨1108267752950578,481469424205824⟩,25,false⟩,none⟩,⟨⟨⟨7207146897202,3131031158784⟩,32,true⟩,none⟩] from rfl] at hr
      fin_cases hr
      · change (63403380965376 * z + 2300438172466) % 2415919104 = 5561070130 % 2415919104 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 1391569403904 = 3203176398130 % 1391569403904 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 1014454095446016 = 2335115594289970 % 1014454095446016 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 2087354105856 = 4804764597298 % 2087354105856 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 8349416423424 = 19219058389810 % 8349416423424 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 225434243432448 = 518914576525618 % 225434243432448 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 1761205026816 = 4054020129586 % 1761205026816 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 71328803586048 = 164187815251762 % 71328803586048 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 760840571584512 = 1751336696019250 % 760840571584512 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 213986410758144 = 492563445755698 % 213986410758144 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 481469424205824 = 1108267752950578 % 481469424205824 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 3131031158784 = 7207146897202 % 3131031158784 at hmod; omega
  | b124416_79026Path =>
      rw [show CollatzConjecture.Row314JointInterior.b124416_79026 = [⟨⟨⟨53113042,20155392⟩,10,false⟩,some (CollatzConjecture.Row314FootInterior.sponsorAt .of81_28 1 (by decide +kernel))⟩,⟨⟨⟨687568656178,260919263232⟩,30,false⟩,none⟩,⟨⟨⟨458379104050,173946175488⟩,31,true⟩,none⟩,⟨⟨⟨217551020338,82556485632⟩,22,true⟩,none⟩,⟨⟨⟨22002197024818,8349416423424⟩,35,false⟩,none⟩,⟨⟨⟨74257414960690,28179280429056⟩,32,false⟩,none⟩,⟨⟨⟨326326530610,123834728448⟩,21,true⟩,none⟩,⟨⟨⟨445544489926450,169075682574336⟩,33,false⟩,none⟩,⟨⟨⟨66006591100210,25048249270272⟩,35,true⟩,none⟩,⟨⟨⟨814896186418,309237645312⟩,35,true⟩,none⟩,⟨⟨⟨24752471689522,9393093476352⟩,32,false⟩,none⟩,⟨⟨⟨12376235844658,4696546738176⟩,31,false⟩,none⟩,⟨⟨⟨2673266942446642,1014454095446016⟩,34,true⟩,none⟩,⟨⟨⟨211459592127538,80244904034304⟩,24,true⟩,none⟩,⟨⟨⟨1833516421426,695784701952⟩,33,true⟩,none⟩,⟨⟨⟨2444688561970,927712935936⟩,35,true⟩,none⟩] from rfl] at hr
      fin_cases hr
      · change (63403380965376 * z + 2300438172466) % 20155392 = 53113042 % 20155392 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 260919263232 = 687568656178 % 260919263232 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 173946175488 = 458379104050 % 173946175488 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 82556485632 = 217551020338 % 82556485632 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 8349416423424 = 22002197024818 % 8349416423424 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 28179280429056 = 74257414960690 % 28179280429056 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 123834728448 = 326326530610 % 123834728448 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 169075682574336 = 445544489926450 % 169075682574336 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 25048249270272 = 66006591100210 % 25048249270272 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 309237645312 = 814896186418 % 309237645312 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 9393093476352 = 24752471689522 % 9393093476352 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 4696546738176 = 12376235844658 % 4696546738176 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 1014454095446016 = 2673266942446642 % 1014454095446016 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 80244904034304 = 211459592127538 % 80244904034304 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 695784701952 = 1833516421426 % 695784701952 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 927712935936 = 2444688561970 % 927712935936 at hmod; omega
  | b124416_20658Path =>
      rw [show CollatzConjecture.Row314JointInterior.b124416_20658 = [⟨⟨⟨43657426,20155392⟩,10,false⟩,some (CollatzConjecture.Row314FootInterior.sponsorAt .of81_28 1 (by decide +kernel))⟩,⟨⟨⟨2260648359730,1043677052928⟩,32,false⟩,none⟩,⟨⟨⟨2543229404722,1174136684544⟩,29,false⟩,none⟩,⟨⟨⟨2197350205682482,1014454095446016⟩,34,true⟩,none⟩,⟨⟨⟨309002372674354,142657607172096⟩,28,false⟩,none⟩,⟨⟨⟨732450068561458,338151365148672⟩,34,false⟩,none⟩,⟨⟨⟨412003163565874,190210142896128⟩,30,true⟩,none⟩,⟨⟨⟨81383340943666,37572373905408⟩,34,false⟩,none⟩,⟨⟨⟨4394700410964274,2028908190892032⟩,35,false⟩,none⟩,⟨⟨⟨162766681887538,75144747810816⟩,35,true⟩,none⟩,⟨⟨⟨1130324179762,521838526464⟩,31,false⟩,none⟩,⟨⟨⟨167455434034,77309411328⟩,33,true⟩,none⟩] from rfl] at hr
      fin_cases hr
      · change (63403380965376 * z + 2300438172466) % 20155392 = 43657426 % 20155392 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 1043677052928 = 2260648359730 % 1043677052928 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 1174136684544 = 2543229404722 % 1174136684544 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 1014454095446016 = 2197350205682482 % 1014454095446016 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 142657607172096 = 309002372674354 % 142657607172096 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 338151365148672 = 732450068561458 % 338151365148672 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 190210142896128 = 412003163565874 % 190210142896128 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 37572373905408 = 81383340943666 % 37572373905408 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 2028908190892032 = 4394700410964274 % 2028908190892032 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 75144747810816 = 162766681887538 % 75144747810816 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 521838526464 = 1130324179762 % 521838526464 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 77309411328 = 167455434034 % 77309411328 at hmod; omega
  | b124416_103602Path =>
      rw [show CollatzConjecture.Row314JointInterior.b124416_103602 = [⟨⟨⟨57094354,20155392⟩,10,false⟩,some (CollatzConjecture.Row314FootInterior.sponsorAt .of81_28 1 (by decide +kernel))⟩,⟨⟨⟨119735538978610,42268920643584⟩,31,false⟩,none⟩,⟨⟨⟨739108265266,260919263232⟩,30,false⟩,none⟩,⟨⟨⟨319294770596146,112717121716224⟩,34,true⟩,none⟩,⟨⟨⟨875980166194,309237645312⟩,35,true⟩,none⟩] from rfl] at hr
      fin_cases hr
      · change (63403380965376 * z + 2300438172466) % 20155392 = 57094354 % 20155392 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 42268920643584 = 119735538978610 % 42268920643584 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 260919263232 = 739108265266 % 260919263232 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 112717121716224 = 319294770596146 % 112717121716224 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 309237645312 = 875980166194 % 309237645312 at hmod; omega
  | b124416_75954Path =>
      rw [show CollatzConjecture.Row314JointInterior.b124416_75954 = [⟨⟨⟨32459986,20155392⟩,10,false⟩,some (CollatzConjecture.Row314FootInterior.sponsorAt .of81_28 1 (by decide +kernel))⟩,⟨⟨⟨7781610034,4831838208⟩,29,true⟩,none⟩] from rfl] at hr
      fin_cases hr
      · change (63403380965376 * z + 2300438172466) % 20155392 = 32459986 % 20155392 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 4831838208 = 7781610034 % 4831838208 at hmod; omega
  | b124416_31410Path =>
      rw [show CollatzConjecture.Row314JointInterior.b124416_31410 = [⟨⟨⟨45399250,20155392⟩,10,false⟩,some (CollatzConjecture.Row314FootInterior.sponsorAt .of81_28 1 (by decide +kernel))⟩,⟨⟨⟨495880876594,220150628352⟩,25,true⟩,none⟩,⟨⟨⟨7052528023858,3131031158784⟩,32,true⟩,none⟩,⟨⟨⟨28210112096050,12524124635136⟩,34,true⟩,none⟩,⟨⟨⟨696545977906,309237645312⟩,35,false⟩,none⟩,⟨⟨⟨126945504511282,56358560858112⟩,33,false⟩,none⟩,⟨⟨⟨3526264014130,1565515579392⟩,31,false⟩,none⟩,⟨⟨⟨146927667250,65229815808⟩,28,true⟩,none⟩,⟨⟨⟨107110269466930,47552535724032⟩,28,false⟩,none⟩,⟨⟨⟨6268913805106,2783138807808⟩,35,true⟩,none⟩,⟨⟨⟨174136494898,77309411328⟩,33,true⟩,none⟩] from rfl] at hr
      fin_cases hr
      · change (63403380965376 * z + 2300438172466) % 20155392 = 45399250 % 20155392 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 220150628352 = 495880876594 % 220150628352 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 3131031158784 = 7052528023858 % 3131031158784 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 12524124635136 = 28210112096050 % 12524124635136 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 309237645312 = 696545977906 % 309237645312 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 56358560858112 = 126945504511282 % 56358560858112 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 1565515579392 = 3526264014130 % 1565515579392 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 65229815808 = 146927667250 % 65229815808 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 47552535724032 = 107110269466930 % 47552535724032 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 2783138807808 = 6268913805106 % 2783138807808 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 77309411328 = 174136494898 % 77309411328 at hmod; omega
  | b124416_114354Path =>
      rw [show CollatzConjecture.Row314JointInterior.b124416_114354 = [⟨⟨⟨58836178,20155392⟩,10,false⟩,some (CollatzConjecture.Row314FootInterior.sponsorAt .of81_28 1 (by decide +kernel))⟩,⟨⟨⟨123388408663858,42268920643584⟩,31,false⟩,none⟩,⟨⟨⟨12186509497138,4174708211712⟩,34,false⟩,none⟩,⟨⟨⟨329035756423474,112717121716224⟩,34,true⟩,none⟩,⟨⟨⟨2570591846962,880602513408⟩,27,false⟩,none⟩,⟨⟨⟨2220991355731762,760840571584512⟩,32,false⟩,none⟩,⟨⟨⟨14991691651183666,5135673858195456⟩,30,false⟩,none⟩,⟨⟨⟨416435879199538,142657607172096⟩,28,true⟩,none⟩,⟨⟨⟨658071512810290,225434243432448⟩,35,false⟩,none⟩,⟨⟨⟨451352203570,154618822656⟩,34,true⟩,none⟩] from rfl] at hr
      fin_cases hr
      · change (63403380965376 * z + 2300438172466) % 20155392 = 58836178 % 20155392 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 42268920643584 = 123388408663858 % 42268920643584 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 4174708211712 = 12186509497138 % 4174708211712 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 112717121716224 = 329035756423474 % 112717121716224 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 880602513408 = 2570591846962 % 880602513408 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 760840571584512 = 2220991355731762 % 760840571584512 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 5135673858195456 = 14991691651183666 % 5135673858195456 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 142657607172096 = 416435879199538 % 142657607172096 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 225434243432448 = 658071512810290 % 225434243432448 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 154618822656 = 451352203570 % 154618822656 at hmod; omega
  | b124416_8370Path =>
      rw [show CollatzConjecture.Row314JointInterior.b124416_8370 = [⟨⟨⟨21511378,20155392⟩,10,false⟩,some (CollatzConjecture.Row314FootInterior.sponsorAt .of81_28 1 (by decide +kernel))⟩,⟨⟨⟨41255262514,38654705664⟩,32,false⟩,none⟩] from rfl] at hr
      fin_cases hr
      · change (63403380965376 * z + 2300438172466) % 20155392 = 21511378 % 20155392 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 38654705664 = 41255262514 % 38654705664 at hmod; omega
  | b124416_49842Path =>
      rw [show CollatzConjecture.Row314JointInterior.b124416_49842 = [⟨⟨⟨48385234,20155392⟩,10,false⟩,some (CollatzConjecture.Row314FootInterior.sponsorAt .of81_28 1 (by decide +kernel))⟩,⟨⟨⟨626365372978,260919263232⟩,30,false⟩,none⟩,⟨⟨⟨2227076881714,927712935936⟩,35,false⟩,none⟩,⟨⟨⟨2675509903666,1114512556032⟩,21,true⟩,none⟩,⟨⟨⟨135294920561458,56358560858112⟩,33,true⟩,none⟩,⟨⟨⟨198185918770,82556485632⟩,22,false⟩,none⟩,⟨⟨⟨180393227352370,75144747810816⟩,35,false⟩,none⟩,⟨⟨⟨14611851415544626,6086724572676096⟩,35,true⟩,none⟩,⟨⟨⟨2739722140415026,1141260857376768⟩,31,true⟩,none⟩,⟨⟨⟨770546851992370,320979616137216⟩,26,true⟩,none⟩,⟨⟨⟨16911865064242,7044820107264⟩,30,false⟩,none⟩,⟨⟨⟨28538772295474,11888133931008⟩,26,false⟩,none⟩,⟨⟨⟨270589841024050,112717121716224⟩,34,false⟩,none⟩,⟨⟨⟨4870617138385714,2028908190892032⟩,35,false⟩,none⟩,⟨⟨⟨456620356723762,190210142896128⟩,30,true⟩,none⟩,⟨⟨⟨171232633771570,71328803586048⟩,27,true⟩,none⟩,⟨⟨⟨27739686670995250,11555266180939776⟩,28,false⟩,none⟩,⟨⟨⟨270589841021746,112717121716224⟩,34,true⟩,none⟩,⟨⟨⟨15032768944690,6262062317568⟩,33,false⟩,none⟩,⟨⟨⟨371179480114,154618822656⟩,34,true⟩,none⟩] from rfl] at hr
      fin_cases hr
      · change (63403380965376 * z + 2300438172466) % 20155392 = 48385234 % 20155392 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 260919263232 = 626365372978 % 260919263232 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 927712935936 = 2227076881714 % 927712935936 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 1114512556032 = 2675509903666 % 1114512556032 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 56358560858112 = 135294920561458 % 56358560858112 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 82556485632 = 198185918770 % 82556485632 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 75144747810816 = 180393227352370 % 75144747810816 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 6086724572676096 = 14611851415544626 % 6086724572676096 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 1141260857376768 = 2739722140415026 % 1141260857376768 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 320979616137216 = 770546851992370 % 320979616137216 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 7044820107264 = 16911865064242 % 7044820107264 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 11888133931008 = 28538772295474 % 11888133931008 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 112717121716224 = 270589841024050 % 112717121716224 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 2028908190892032 = 4870617138385714 % 2028908190892032 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 190210142896128 = 456620356723762 % 190210142896128 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 71328803586048 = 171232633771570 % 71328803586048 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 11555266180939776 = 27739686670995250 % 11555266180939776 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 112717121716224 = 270589841021746 % 112717121716224 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 6262062317568 = 15032768944690 % 6262062317568 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 154618822656 = 371179480114 % 154618822656 at hmod; omega
  | b124416_77490Path =>
      rw [show CollatzConjecture.Row314JointInterior.b124416_77490 = [⟨⟨⟨52864210,20155392⟩,10,false⟩,some (CollatzConjecture.Row314FootInterior.sponsorAt .of81_28 1 (by decide +kernel))⟩,⟨⟨⟨405539218738,154618822656⟩,34,true⟩,none⟩] from rfl] at hr
      fin_cases hr
      · change (63403380965376 * z + 2300438172466) % 20155392 = 52864210 % 20155392 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 154618822656 = 405539218738 % 154618822656 at hmod; omega
  | b124416_27314Path =>
      rw [show CollatzConjecture.Row314JointInterior.b124416_27314 = [⟨⟨⟨44735698,20155392⟩,10,false⟩,some (CollatzConjecture.Row314FootInterior.sponsorAt .of81_28 1 (by decide +kernel))⟩,⟨⟨⟨217170275122,97844723712⟩,27,true⟩,none⟩,⟨⟨⟨343182656818,154618822656⟩,34,true⟩,none⟩] from rfl] at hr
      fin_cases hr
      · change (63403380965376 * z + 2300438172466) % 20155392 = 44735698 % 20155392 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 97844723712 = 217170275122 % 97844723712 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 154618822656 = 343182656818 % 154618822656 at hmod; omega
  | b41472_100Path =>
      rw [show CollatzConjecture.Row314JointInterior.b41472_100 = [⟨⟨⟨1209420082,603979776⟩,26,false⟩,none⟩,⟨⟨⟨16719023259442,8349416423424⟩,35,false⟩,none⟩,⟨⟨⟨619223083570,309237645312⟩,35,false⟩,none⟩,⟨⟨⟨1857669248818,927712935936⟩,35,false⟩,none⟩,⟨⟨⟨2786503873330,1391569403904⟩,34,true⟩,none⟩,⟨⟨⟨77402884402,38654705664⟩,32,false⟩,none⟩] from rfl] at hr
      fin_cases hr
      · change (63403380965376 * z + 2300438172466) % 603979776 = 1209420082 % 603979776 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 8349416423424 = 16719023259442 % 8349416423424 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 309237645312 = 619223083570 % 309237645312 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 927712935936 = 1857669248818 % 927712935936 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 1391569403904 = 2786503873330 % 1391569403904 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 38654705664 = 77402884402 % 38654705664 at hmod; omega
  | b41472_9316Path =>
      rw [show CollatzConjecture.Row314JointInterior.b41472_9316 = [⟨⟨⟨687942549298,309237645312⟩,35,false⟩,none⟩,⟨⟨⟨846298324866610,380420285792256⟩,31,true⟩,none⟩,⟨⟨⟨62688764804914,28179280429056⟩,32,true⟩,none⟩,⟨⟨⟨1031913824050,463856467968⟩,34,false⟩,none⟩,⟨⟨⟨290225762866,130459631616⟩,29,false⟩,none⟩] from rfl] at hr
      fin_cases hr
      · change (63403380965376 * z + 2300438172466) % 309237645312 = 687942549298 % 309237645312 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 380420285792256 = 846298324866610 % 380420285792256 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 28179280429056 = 62688764804914 % 28179280429056 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 463856467968 = 1031913824050 % 463856467968 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 130459631616 = 290225762866 % 130459631616 at hmod; omega
  | b41472_23140Path =>
      rw [show CollatzConjecture.Row314JointInterior.b41472_23140 = [⟨⟨⟨1881969202,1207959552⟩,27,false⟩,none⟩] from rfl] at hr
      fin_cases hr
      · change (63403380965376 * z + 2300438172466) % 1207959552 = 1881969202 % 1207959552 at hmod; omega
  | b41472_2404Path =>
      rw [show CollatzConjecture.Row314JointInterior.b41472_2404 = [⟨⟨⟨1277989426,1207959552⟩,27,false⟩,none⟩] from rfl] at hr
      fin_cases hr
      · change (63403380965376 * z + 2300438172466) % 1207959552 = 1277989426 % 1207959552 at hmod; omega
  | b41472_30052Path =>
      rw [show CollatzConjecture.Row314JointInterior.b41472_30052 = [⟨⟨⟨66665465650,38654705664⟩,32,false⟩,none⟩,⟨⟨⟨899983786546,521838526464⟩,31,true⟩,none⟩,⟨⟨⟨126560219698,73383542784⟩,25,false⟩,none⟩,⟨⟨⟨1799967568690,1043677052928⟩,32,false⟩,none⟩,⟨⟨⟨899983784242,521838526464⟩,31,false⟩,none⟩,⟨⟨⟨7688533344562,4458050224128⟩,23,false⟩,none⟩,⟨⟨⟨48599124350770,28179280429056⟩,32,true⟩,none⟩,⟨⟨⟨84373479730,48922361856⟩,26,false⟩,none⟩] from rfl] at hr
      fin_cases hr
      · change (63403380965376 * z + 2300438172466) % 38654705664 = 66665465650 % 38654705664 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 521838526464 = 899983786546 % 521838526464 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 73383542784 = 126560219698 % 73383542784 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 1043677052928 = 1799967568690 % 1043677052928 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 521838526464 = 899983784242 % 521838526464 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 4458050224128 = 7688533344562 % 4458050224128 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 28179280429056 = 48599124350770 % 28179280429056 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 48922361856 = 84373479730 % 48922361856 at hmod; omega
  | b41472_34660Path =>
      rw [show CollatzConjecture.Row314JointInterior.b41472_34660 = [⟨⟨⟨438460563250,154618822656⟩,34,false⟩,none⟩,⟨⟨⟨11838435206194,4174708211712⟩,34,false⟩,none⟩,⟨⟨⟨67423588010290,23776267862016⟩,27,true⟩,none⟩,⟨⟨⟨328845422386,115964116992⟩,32,true⟩,none⟩,⟨⟨⟨26636479220530,9393093476352⟩,32,true⟩,none⟩,⟨⟨⟨1917826503819058,676302730297344⟩,35,false⟩,none⟩,⟨⟨⟨1078777408398130,380420285792256⟩,31,false⟩,none⟩,⟨⟨⟨119864156488498,42268920643584⟩,31,true⟩,none⟩,⟨⟨⟨319637750634802,112717121716224⟩,34,true⟩,none⟩,⟨⟨⟨17757652812850,6262062317568⟩,33,false⟩,none⟩,⟨⟨⟨8427948502834,2972033482752⟩,24,false⟩,none⟩,⟨⟨⟨1917826503754546,676302730297344⟩,35,true⟩,none⟩,⟨⟨⟨2666655580978,940369969152⟩,16,true⟩,none⟩,⟨⟨⟨493268133682,173946175488⟩,31,true⟩,none⟩,⟨⟨⟨219230281522,77309411328⟩,33,false⟩,none⟩,⟨⟨⟨3329559843634,1174136684544⟩,29,false⟩,none⟩,⟨⟨⟨1664779921714,587068342272⟩,28,true⟩,none⟩,⟨⟨⟨351164514610,123834728448⟩,21,true⟩,none⟩,⟨⟨⟨2630763332146,927712935936⟩,35,true⟩,none⟩,⟨⟨⟨739902186802,260919263232⟩,30,false⟩,none⟩,⟨⟨⟨53272957450546,18786186952704⟩,33,true⟩,none⟩,⟨⟨⟨175582257202,61917364224⟩,20,false⟩,none⟩,⟨⟨⟨6659119680562,2348273369088⟩,30,true⟩,none⟩,⟨⟨⟨369951093298,130459631616⟩,29,false⟩,none⟩] from rfl] at hr
      fin_cases hr
      · change (63403380965376 * z + 2300438172466) % 154618822656 = 438460563250 % 154618822656 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 4174708211712 = 11838435206194 % 4174708211712 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 23776267862016 = 67423588010290 % 23776267862016 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 115964116992 = 328845422386 % 115964116992 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 9393093476352 = 26636479220530 % 9393093476352 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 676302730297344 = 1917826503819058 % 676302730297344 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 380420285792256 = 1078777408398130 % 380420285792256 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 42268920643584 = 119864156488498 % 42268920643584 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 112717121716224 = 319637750634802 % 112717121716224 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 6262062317568 = 17757652812850 % 6262062317568 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 2972033482752 = 8427948502834 % 2972033482752 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 676302730297344 = 1917826503754546 % 676302730297344 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 940369969152 = 2666655580978 % 940369969152 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 173946175488 = 493268133682 % 173946175488 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 77309411328 = 219230281522 % 77309411328 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 1174136684544 = 3329559843634 % 1174136684544 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 587068342272 = 1664779921714 % 587068342272 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 123834728448 = 351164514610 % 123834728448 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 927712935936 = 2630763332146 % 927712935936 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 260919263232 = 739902186802 % 260919263232 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 18786186952704 = 53272957450546 % 18786186952704 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 61917364224 = 175582257202 % 61917364224 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 2348273369088 = 6659119680562 % 2348273369088 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 130459631616 = 369951093298 % 130459631616 at hmod; omega
  | b41472_19684Path =>
      rw [show CollatzConjecture.Row314JointInterior.b41472_19684 = [⟨⟨⟨57001789234,38654705664⟩,32,false⟩,none⟩,⟨⟨⟨108214334002,73383542784⟩,25,false⟩,none⟩,⟨⟨⟨72142889266,48922361856⟩,26,false⟩,none⟩] from rfl] at hr
      fin_cases hr
      · change (63403380965376 * z + 2300438172466) % 38654705664 = 57001789234 % 38654705664 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 73383542784 = 108214334002 % 73383542784 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 48922361856 = 72142889266 % 48922361856 at hmod; omega
  | b41472_33508Path =>
      rw [show CollatzConjecture.Row314JointInterior.b41472_33508 = [⟨⟨⟨2183959090,1207959552⟩,27,false⟩,none⟩] from rfl] at hr
      fin_cases hr
      · change (63403380965376 * z + 2300438172466) % 1207959552 = 2183959090 % 1207959552 at hmod; omega
  | b41472_10468Path =>
      rw [show CollatzConjecture.Row314JointInterior.b41472_10468 = [⟨⟨⟨1360415026,603979776⟩,26,false⟩,none⟩,⟨⟨⟨18806377365298,8349416423424⟩,35,false⟩,none⟩,⟨⟨⟨13709849099424562,6086724572676096⟩,35,false⟩,none⟩,⟨⟨⟨95207285412658,42268920643584⟩,31,true⟩,none⟩,⟨⟨⟨2089597482802,927712935936⟩,35,false⟩,none⟩,⟨⟨⟨3134396224306,1391569403904⟩,34,true⟩,none⟩,⟨⟨⟨87066560818,38654705664⟩,32,false⟩,none⟩,⟨⟨⟨42314348565298,18786186952704⟩,33,false⟩,none⟩,⟨⟨⟨18806377139506,8349416423424⟩,35,true⟩,none⟩,⟨⟨⟨126943045691698,56358560858112⟩,33,false⟩,none⟩,⟨⟨⟨53554097401138,23776267862016⟩,27,true⟩,none⟩,⟨⟨⟨63471522845746,28179280429056⟩,32,true⟩,none⟩,⟨⟨⟨10578587141170,4696546738176⟩,31,true⟩,none⟩,⟨⟨⟨4701594288178,2087354105856⟩,33,true⟩,none⟩,⟨⟨⟨18806377153330,8349416423424⟩,35,false⟩,none⟩] from rfl] at hr
      fin_cases hr
      · change (63403380965376 * z + 2300438172466) % 603979776 = 1360415026 % 603979776 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 8349416423424 = 18806377365298 % 8349416423424 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 6086724572676096 = 13709849099424562 % 6086724572676096 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 42268920643584 = 95207285412658 % 42268920643584 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 927712935936 = 2089597482802 % 927712935936 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 1391569403904 = 3134396224306 % 1391569403904 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 38654705664 = 87066560818 % 38654705664 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 18786186952704 = 42314348565298 % 18786186952704 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 8349416423424 = 18806377139506 % 8349416423424 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 56358560858112 = 126943045691698 % 56358560858112 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 23776267862016 = 53554097401138 % 23776267862016 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 28179280429056 = 63471522845746 % 28179280429056 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 4696546738176 = 10578587141170 % 4696546738176 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 2087354105856 = 4701594288178 % 2087354105856 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 8349416423424 = 18806377153330 % 8349416423424 at hmod; omega
  | b41472_31204Path =>
      rw [show CollatzConjecture.Row314JointInterior.b41472_31204 = [⟨⟨⟨1662404914,603979776⟩,26,false⟩,none⟩,⟨⟨⟨7660361871154,2783138807808⟩,35,false⟩,none⟩,⟨⟨⟨77561163945010,28179280429056⟩,32,true⟩,none⟩,⟨⟨⟨39897718066,14495514624⟩,29,false⟩,none⟩,⟨⟨⟨359079461938,130459631616⟩,29,false⟩,none⟩,⟨⟨⟨113614986034,41278242816⟩,21,true⟩,none⟩,⟨⟨⟨51707442541618,18786186952704⟩,33,true⟩,none⟩,⟨⟨⟨34471628361010,12524124635136⟩,34,true⟩,none⟩,⟨⟨⟨2553453950770,927712935936⟩,35,false⟩,none⟩,⟨⟨⟨3830180926258,1391569403904⟩,34,true⟩,none⟩,⟨⟨⟨3231715119922,1174136684544⟩,29,false⟩,none⟩,⟨⟨⟨17235813973042,6262062317568⟩,33,true⟩,none⟩,⟨⟨⟨349025232964402,126806761930752⟩,31,false⟩,none⟩,⟨⟨⟨6463430240050,2348273369088⟩,30,true⟩,none⟩,⟨⟨⟨718158914866,260919263232⟩,30,false⟩,none⟩,⟨⟨⟨51707441871154,18786186952704⟩,33,true⟩,none⟩,⟨⟨⟨170422476850,61917364224⟩,20,false⟩,none⟩,⟨⟨⟨6463430233138,2348273369088⟩,30,true⟩,none⟩,⟨⟨⟨359079457330,130459631616⟩,29,false⟩,none⟩] from rfl] at hr
      fin_cases hr
      · change (63403380965376 * z + 2300438172466) % 603979776 = 1662404914 % 603979776 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 2783138807808 = 7660361871154 % 2783138807808 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 28179280429056 = 77561163945010 % 28179280429056 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 14495514624 = 39897718066 % 14495514624 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 130459631616 = 359079461938 % 130459631616 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 41278242816 = 113614986034 % 41278242816 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 18786186952704 = 51707442541618 % 18786186952704 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 12524124635136 = 34471628361010 % 12524124635136 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 927712935936 = 2553453950770 % 927712935936 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 1391569403904 = 3830180926258 % 1391569403904 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 1174136684544 = 3231715119922 % 1174136684544 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 6262062317568 = 17235813973042 % 6262062317568 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 126806761930752 = 349025232964402 % 126806761930752 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 2348273369088 = 6463430240050 % 2348273369088 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 260919263232 = 718158914866 % 260919263232 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 18786186952704 = 51707441871154 % 18786186952704 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 61917364224 = 170422476850 % 61917364224 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 2348273369088 = 6463430233138 % 2348273369088 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 130459631616 = 359079457330 % 130459631616 at hmod; omega
  | b41472_12772Path =>
      rw [show CollatzConjecture.Row314JointInterior.b41472_12772 = [⟨⟨⟨1579979314,1207959552⟩,27,false⟩,none⟩] from rfl] at hr
      fin_cases hr
      · change (63403380965376 * z + 2300438172466) % 1207959552 = 1579979314 % 1207959552 at hmod; omega
  | b41472_26596Path =>
      rw [show CollatzConjecture.Row314JointInterior.b41472_26596 = [⟨⟨⟨816791565106,309237645312⟩,35,false⟩,none⟩,⟨⟨⟨167467795586866,63403380965376⟩,30,true⟩,none⟩,⟨⟨⟨83733897793330,31701690482688⟩,29,false⟩,none⟩,⟨⟨⟨334935591173938,126806761930752⟩,31,true⟩,none⟩,⟨⟨⟨38287104562,14495514624⟩,29,true⟩,none⟩,⟨⟨⟨129218978098,48922361856⟩,26,false⟩,none⟩] from rfl] at hr
      fin_cases hr
      · change (63403380965376 * z + 2300438172466) % 309237645312 = 816791565106 % 309237645312 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 63403380965376 = 167467795586866 % 63403380965376 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 31701690482688 = 83733897793330 % 31701690482688 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 126806761930752 = 334935591173938 % 126806761930752 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 14495514624 = 38287104562 % 14495514624 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 48922361856 = 129218978098 % 48922361856 at hmod; omega
  | b41472_40420Path =>
      rw [show CollatzConjecture.Row314JointInterior.b41472_40420 = [⟨⟨⟨76329142066,38654705664⟩,32,false⟩,none⟩,⟨⟨⟨144906105394,73383542784⟩,25,false⟩,none⟩,⟨⟨⟨2060886831922,1043677052928⟩,32,false⟩,none⟩,⟨⟨⟨1030443415858,521838526464⟩,31,false⟩,none⟩,⟨⟨⟨8803045900594,4458050224128⟩,23,false⟩,none⟩,⟨⟨⟨55643944458034,28179280429056⟩,32,true⟩,none⟩,⟨⟨⟨96604070194,48922361856⟩,26,false⟩,none⟩] from rfl] at hr
      fin_cases hr
      · change (63403380965376 * z + 2300438172466) % 38654705664 = 76329142066 % 38654705664 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 73383542784 = 144906105394 % 73383542784 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 1043677052928 = 2060886831922 % 1043677052928 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 521838526464 = 1030443415858 % 521838526464 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 4458050224128 = 8803045900594 % 4458050224128 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 28179280429056 = 55643944458034 % 28179280429056 at hmod; omega
      · change (63403380965376 * z + 2300438172466) % 48922361856 = 96604070194 % 48922361856 at hmod; omega

theorem not_direct_1 (z : ℕ) :
    ¬ CollatzConjecture.Row314DirectSupport.Donors (63403380965376 * z + 2300438172466) := by
  intro h
  have hchar : ∀ x : ℕ, CollatzConjecture.Row314DirectSupport.Donors x →
      (∃ t, x = 31129325362 + 19327352832 * t) ∨ (∃ t, x = 102956847922 + 57982058496 * t) ∨ (∃ t, x = 64302142258 + 57982058496 * t) ∨ (∃ t, x = 132185465650 + 77309411328 * t) ∨ (∃ t, x = 810292663090 + 463856467968 * t) ∨ (∃ t, x = 14296163122 + 9663676416 * t) ∨ (∃ t, x = 655673840434 + 463856467968 * t) ∨ (∃ t, x = 83629495090 + 57982058496 * t) ∨ (∃ t, x = 501055017778 + 463856467968 * t) ∨ (∃ t, x = 678889313074 + 463856467968 * t) ∨ (∃ t, x = 833508135730 + 463856467968 * t) ∨ (∃ t, x = 524270490418 + 463856467968 * t) ∨ (∃ t, x = 136054711090 + 77309411328 * t) := by
    intro x hx
    induction hx with
    | gate0 t => exact Or.inl ⟨t, rfl⟩
    | gate1 t => exact Or.inr (Or.inl ⟨t, rfl⟩)
    | gate2 t => exact Or.inr (Or.inr (Or.inl ⟨t, rfl⟩))
    | gate3 t => exact Or.inr (Or.inr (Or.inr (Or.inl ⟨t, rfl⟩)))
    | gate4 t => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨t, rfl⟩))))
    | gate5 t => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨t, rfl⟩)))))
    | gate6 t => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨t, rfl⟩))))))
    | gate7 t => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨t, rfl⟩)))))))
    | gate8 t => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨t, rfl⟩))))))))
    | gate9 t => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨t, rfl⟩)))))))))
    | gate10 t => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨t, rfl⟩))))))))))
    | gate11 t => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨t, rfl⟩)))))))))))
    | gate12 t => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨t, rfl⟩))))))))))))
  rcases hchar _ h with ⟨t, ht⟩ | ⟨t, ht⟩ | ⟨t, ht⟩ | ⟨t, ht⟩ | ⟨t, ht⟩ | ⟨t, ht⟩ | ⟨t, ht⟩ | ⟨t, ht⟩ | ⟨t, ht⟩ | ⟨t, ht⟩ | ⟨t, ht⟩ | ⟨t, ht⟩ | ⟨t, ht⟩ <;> omega

theorem not_virtual_1 (z : ℕ) :
    ¬ CollatzConjecture.Row314VirtualLocalRays.Donors (63403380965376 * z + 2300438172466) := by
  intro h
  obtain ⟨gs, a, d, hused, g, hg, t, hb⟩ := h
  cases hused with
  | u23748 =>
      rw [show CollatzConjecture.Row314JointCheap.book729_212 = [⟨⟨24366898,18874368⟩,21,false⟩,⟨⟨1197681861682,927712935936⟩,35,false⟩,⟨⟨291036692385586,225434243432448⟩,35,false⟩,⟨⟨24253057702450,18786186952704⟩,33,true⟩,⟨⟨6821172479026,5283615080448⟩,28,true⟩,⟨⟨1347392095282,1043677052928⟩,32,true⟩,⟨⟨37427558194,28991029248⟩,30,true⟩] from rfl] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | u70404 =>
      rw [show CollatzConjecture.Row314JointCheap.book729_131 = [⟨⟨22804217650,19327352832⟩,31,false⟩,⟨⟨51309489970,43486543872⟩,29,true⟩,⟨⟨230892705586,195689447424⟩,28,true⟩,⟨⟨17103163186,14495514624⟩,29,true⟩,⟨⟨11402108722,9663676416⟩,30,false⟩,⟨⟨5701054258,4831838208⟩,29,false⟩,⟨⟨1641903611698,1391569403904⟩,34,false⟩,⟨⟨820951805746,695784701952⟩,33,false⟩,⟨⟨265988385072946,225434243432448⟩,35,false⟩,⟨⟨1753341405490,1486016741376⟩,23,true⟩,⟨⟨10823095090,9172942848⟩,22,true⟩] from rfl] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | u74724 =>
      rw [show CollatzConjecture.Row314JointCheap.book729_218 = [⟨⟨2354134834,1811939328⟩,26,false⟩,⟨⟨1986301234,1528823808⟩,21,false⟩,⟨⟨112998470194,86973087744⟩,30,false⟩,⟨⟨24407669567026,18786186952704⟩,33,false⟩,⟨⟨602658507826,463856467968⟩,34,true⟩,⟨⟨4067944929586,3131031158784⟩,32,false⟩,⟨⟨451993881394,347892350976⟩,32,true⟩,⟨⟨225996935986,173946175488⟩,31,false⟩,⟨⟨100443082546,77309411328⟩,33,false⟩,⟨⟨1355981614642,1043677052928⟩,32,true⟩,⟨⟨97630676255026,75144747810816⟩,35,true⟩,⟨⟨75332311858,57982058496⟩,31,false⟩,⟨⟨2033972416306,1565515579392⟩,31,false⟩,⟨⟨1144109484082,880602513408⟩,27,true⟩,⟨⟨90500847922,69657034752⟩,17,true⟩,⟨⟨10296985365298,7925422620672⟩,27,true⟩,⟨⟨13729313820466,10567230160896⟩,29,true⟩,⟨⟨50221541170,38654705664⟩,32,true⟩] from rfl] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | u96324 =>
      rw [show CollatzConjecture.Row314JointCheap.book729_653 = [⟨⟨36643553074,19327352832⟩,31,false⟩,⟨⟨20034862681906,10567230160896⟩,29,false⟩,⟨⟨15026147011378,7925422620672⟩,27,false⟩,⟨⟨54965329714,28991029248⟩,30,true⟩] from rfl] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | u98916 =>
      rw [show CollatzConjecture.Row314JointCheap.book729_653 = [⟨⟨36643553074,19327352832⟩,31,false⟩,⟨⟨20034862681906,10567230160896⟩,29,false⟩,⟨⟨15026147011378,7925422620672⟩,27,false⟩,⟨⟨54965329714,28991029248⟩,30,true⟩] from rfl] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | u101508 =>
      rw [show CollatzConjecture.Row314JointCheap.book729_131 = [⟨⟨22804217650,19327352832⟩,31,false⟩,⟨⟨51309489970,43486543872⟩,29,true⟩,⟨⟨230892705586,195689447424⟩,28,true⟩,⟨⟨17103163186,14495514624⟩,29,true⟩,⟨⟨11402108722,9663676416⟩,30,false⟩,⟨⟨5701054258,4831838208⟩,29,false⟩,⟨⟨1641903611698,1391569403904⟩,34,false⟩,⟨⟨820951805746,695784701952⟩,33,false⟩,⟨⟨265988385072946,225434243432448⟩,35,false⟩,⟨⟨1753341405490,1486016741376⟩,23,true⟩,⟨⟨10823095090,9172942848⟩,22,true⟩] from rfl] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | u109284 =>
      rw [show CollatzConjecture.Row314JointCheap.book729_185 = [⟨⟨3029483314,2415919104⟩,28,false⟩,⟨⟨70671786785074,56358560858112⟩,33,false⟩,⟨⟨141343573570354,112717121716224⟩,34,false⟩,⟨⟨23557262261554,18786186952704⟩,33,true⟩,⟨⟨6625480011058,5283615080448⟩,28,true⟩,⟨⟨276061667122,220150628352⟩,25,true⟩,⟨⟨145415208754,115964116992⟩,32,false⟩,⟨⟨207046264114,165112971264⟩,23,true⟩,⟨⟨31409685107506,25048249270272⟩,35,true⟩,⟨⟨22360996527922,17832200896512⟩,25,false⟩,⟨⟨318023061730354,253613523861504⟩,32,false⟩,⟨⟨245388164914,195689447424⟩,28,true⟩,⟨⟨290830429234,231928233984⟩,33,true⟩,⟨⟨981552697138,782757789696⟩,30,false⟩,⟨⟨89443989533746,71328803586048⟩,27,false⟩,⟨⟨212015382598450,169075682574336⟩,33,true⟩,⟨⟨290830426930,231928233984⟩,33,false⟩,⟨⟨1308736921906,1043677052928⟩,32,false⟩,⟨⟨94229058378034,75144747810816⟩,35,false⟩,⟨⟨1163321708338,927712935936⟩,35,true⟩,⟨⟨436245663538,347892350976⟩,32,true⟩] from rfl] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega

theorem not_lowdonors_1 (z : ℕ) :
    ¬ CollatzConjecture.Row314LocalizedFootprints.LowDonors (63403380965376 * z + 2300438172466) := by
  intro h
  simp only [CollatzConjecture.Row314LocalizedFootprints.LowDonors] at h
  rcases h with h | h | h | h
  · exact not_called_1 z h
  · exact not_interior_1 z h
  · exact not_direct_1 z h
  · exact not_virtual_1 z h

theorem not_floor_1 (z : ℕ) :
    ¬ CollatzConjecture.Row314StratifiedPrice.Floor
      CollatzConjecture.Row314LocalizedFootprints.LowDonors (63403380965376 * z + 2300438172466) := by
  intro h
  simp only [CollatzConjecture.Row314StratifiedPrice.Floor,
    CollatzConjecture.Row314StratifiedPrice.Image] at h
  rcases h with hLD | ⟨t, hb, -⟩ | ⟨t, hb, -⟩
  · exact not_lowdonors_1 z hLD
  · simp only [CollatzConjecture.Row314StratifiedPrice.parent,
      CollatzConjecture.Row314JointPrice.parent] at hb
    omega
  · simp only [CollatzConjecture.Row314StratifiedPrice.parent,
      CollatzConjecture.Row314JointPrice.parent] at hb
    omega

theorem keep_1 (z : ℕ) :
    CollatzConjecture.Row314StratifiedPrice.Keep
      CollatzConjecture.Row314LocalizedFootprints.LowDonors
      CollatzConjecture.Row314TwoFamilyIndependentFootprints.Donors (63403380965376 * z + 2300438172466) := by
  unfold CollatzConjecture.Row314StratifiedPrice.Keep
    CollatzConjecture.Row314JointPrice.Keep CollatzConjecture.Row314JointPrice.Base
  exact Or.inl (Or.inl (foot_B1 z))

theorem live_B1 (z : ℕ) : CollatzConjecture.ThreeRow224Price.Live (63403380965376 * z + 2300438172466) := by
  refine ⟨?_, Or.inr (by omega)⟩
  unfold CollatzConjecture.ThreeLowPairRank.Open
  refine Or.inr (Or.inr ⟨7987632543 + 220150628352 * z, by omega, ?_⟩)
  push_neg
  refine ⟨by omega, by omega, ?_⟩
  intro g w h1 h2
  have hdvd : (2 : ℕ) ^ 22 ∣ 3 * (63403380965376 * z + 2300438172466) - 278 := by
    have h22 : (2 : ℕ) ^ 22 ∣ 4 ^ (g + 11) := by
      have he : (4 : ℕ) ^ (g + 11) = 2 ^ (2 * (g + 11)) := by
        show ((2 : ℕ) ^ 2) ^ (g + 11) = 2 ^ (2 * (g + 11))
        rw [← pow_mul]
      rw [he]
      exact pow_dvd_pow 2 (by omega)
    obtain ⟨w', hw'⟩ := h22
    refine ⟨w * w', ?_⟩
    have hsub : 3 * (63403380965376 * z + 2300438172466) - 278 = 4 ^ (g + 11) * w := by omega
    rw [hsub, hw']
    ring
  omega


theorem live_D1 (z : ℕ) : CollatzConjecture.ThreeRow224Price.Live (53496602689536 * z + 1940994708274) := by
  refine ⟨?_, Or.inr (by omega)⟩
  unfold CollatzConjecture.ThreeLowPairRank.Open
  refine Or.inr (Or.inr ⟨6739564959 + 185752092672 * z, by omega, ?_⟩)
  push_neg
  refine ⟨by omega, by omega, ?_⟩
  intro g w h1 h2
  have hdvd : (2 : ℕ) ^ 22 ∣ 3 * (53496602689536 * z + 1940994708274) - 278 := by
    have h22 : (2 : ℕ) ^ 22 ∣ 4 ^ (g + 11) := by
      have he : (4 : ℕ) ^ (g + 11) = 2 ^ (2 * (g + 11)) := by
        show ((2 : ℕ) ^ 2) ^ (g + 11) = 2 ^ (2 * (g + 11))
        rw [← pow_mul]
      rw [he]
      exact pow_dvd_pow 2 (by omega)
    obtain ⟨w', hw'⟩ := h22
    refine ⟨w * w', ?_⟩
    have hsub : 3 * (53496602689536 * z + 1940994708274) - 278 = 4 ^ (g + 11) * w := by omega
    rw [hsub, hw']
    ring
  omega


theorem fee_B_1 (z : ℕ) :
    CollatzConjecture.Row314TwoFamilyIndependentPointed.fee (63403380965376 * z + 2300438172466) = 2 ^ 65 := by
  have hmiddle : CollatzConjecture.Row314StratifiedPrice.Middle (63403380965376 * z + 2300438172466) := by
    unfold CollatzConjecture.Row314StratifiedPrice.Middle
    exact Or.inl (foot_B1 z)
  simp only [CollatzConjecture.Row314TwoFamilyIndependentPointed.fee]
  rw [CollatzConjecture.Row314TwoFamilyPrice.off_six _ (by omega),
    CollatzConjecture.Row314FlexiblePrice.at_not_one _ (by omega)]
  unfold CollatzConjecture.Row314StratifiedPrice.price
  rw [if_pos ⟨by omega, not_raised_B1 z⟩,
    if_neg (not_not_intro (keep_1 z)), if_neg (not_floor_1 z), if_pos hmiddle]
  rfl

theorem fee_D_le_1 (z : ℕ) :
    CollatzConjecture.Row314TwoFamilyIndependentPointed.fee (53496602689536 * z + 1940994708274) ≤ 2 ^ 65 := by
  simp only [CollatzConjecture.Row314TwoFamilyIndependentPointed.fee]
  rw [CollatzConjecture.Row314TwoFamilyPrice.off_six _ (by omega),
    CollatzConjecture.Row314FlexiblePrice.at_not_one _ (by omega)]
  exact CollatzConjecture.Row314StratifiedPrice.of_foot _ (by omega)
    (not_raised_D1 z) (foot_D1 z)

theorem stock_lt_1 (z : ℕ) :
    CollatzConjecture.Row314CostedPointed.oldWeight
        CollatzConjecture.Row314FootRank.high
        CollatzConjecture.Row314TwoFamilyIndependentPointed.fee (53496602689536 * z + 1940994708274) <
      CollatzConjecture.Row314CostedPointed.oldWeight
        CollatzConjecture.Row314FootRank.high
        CollatzConjecture.Row314TwoFamilyIndependentPointed.fee (63403380965376 * z + 2300438172466) := by
  simp only [CollatzConjecture.Row314CostedPointed.oldWeight,
    CollatzConjecture.Row314TariffBottom.weight]
  rw [CollatzConjecture.ThreeRow314Price.at_open314 (live_D1 z) (by omega),
    CollatzConjecture.ThreeRow314Price.at_open314 (live_B1 z) (by omega)]
  have h1 : CollatzConjecture.Row314TwoFamilyIndependentPointed.fee (53496602689536 * z + 1940994708274) * (53496602689536 * z + 1940994708274)
      ≤ 2 ^ 65 * (53496602689536 * z + 1940994708274) := Nat.mul_le_mul_right _ (fee_D_le_1 z)
  have h3 : (2 : ℕ) ^ 65 * (53496602689536 * z + 1940994708274) < 2 ^ 65 * (63403380965376 * z + 2300438172466) :=
    Nat.mul_lt_mul_of_pos_left (by omega) (by decide)
  have hfee : (2 : ℕ) ^ 65 * (63403380965376 * z + 2300438172466)
      = CollatzConjecture.Row314TwoFamilyIndependentPointed.fee (63403380965376 * z + 2300438172466) * (63403380965376 * z + 2300438172466) :=
    (congrArg (· * (63403380965376 * z + 2300438172466)) (fee_B_1 z)).symm
  show CollatzConjecture.Row314TwoFamilyIndependentPointed.fee (53496602689536 * z + 1940994708274) * (53496602689536 * z + 1940994708274) < CollatzConjecture.Row314TwoFamilyIndependentPointed.fee (63403380965376 * z + 2300438172466) * (63403380965376 * z + 2300438172466)
  calc CollatzConjecture.Row314TwoFamilyIndependentPointed.fee (53496602689536 * z + 1940994708274) * (53496602689536 * z + 1940994708274) ≤ 2 ^ 65 * (53496602689536 * z + 1940994708274) := h1
    _ < 2 ^ 65 * (63403380965376 * z + 2300438172466) := h3
    _ = CollatzConjecture.Row314TwoFamilyIndependentPointed.fee (63403380965376 * z + 2300438172466) * (63403380965376 * z + 2300438172466) := hfee

theorem paid_row_1 (z : ℕ) :
    CollatzConjecture.Row314CommonRank.Paid
      (CollatzConjecture.Row314CostedPointed.oldWeight
        CollatzConjecture.Row314FootRank.high
        CollatzConjecture.Row314TwoFamilyIndependentPointed.fee)
      (((63403380965376 * z + 2300438172466) - 82) / 288) := by
  have hparent : CollatzConjecture.Row314CommonRank.parent (((63403380965376 * z + 2300438172466) - 82) / 288)
      = (63403380965376 * z + 2300438172466) := by
    simp only [CollatzConjecture.Row314CommonRank.parent]
    omega
  refine Or.inr (Or.inr (Or.inl ⟨(53496602689536 * z + 1940994708274), by omega, by omega, ?_, ?_, ?_⟩))
  · rw [hparent]
    exact stock_lt_1 z
  · rw [hparent]
    exact ⟨30, 25, by rw [armB1_lo z, armD1_lo z]⟩
  · rw [hparent,
      show 9 * (63403380965376 * z + 2300438172466) - 1 = 570630428688384 * z + 20703943552193 from by omega,
      show 9 * (53496602689536 * z + 1940994708274) - 1 = 481469424205824 * z + 17468952374465 from by omega]
    exact ⟨30, 25, by rw [armB1_up z, armD1_up z]⟩

end SparseMiddleDonorPaid
