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
import Collatz.Community.Ledger.Row314Cell28ThreeGates
import Collatz.Community.Ledger.Row314IndependentFloorReturn
import Collatz.Community.Ledger.Row314D7AtCaller
import Collatz.Community.Ledger.SparseMiddleDonorPaidRow1

open CollatzConjecture.Row314FootInterior (sponsorAt)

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

theorem armB2_lo (z : ℕ) : CollatzConjecture.shortcutStep^[31] (126806761930752 * z + 81554664379186) = 94143178827 * z + 60547365425 := by
  have T0 : ∀ z : ℕ, CollatzConjecture.shortcutStep (126806761930752 * z + 81554664379186) = 63403380965376 * z + 40777332189593 := by
    intro z
    have hev : Even (126806761930752 * z + 81554664379186) := by
      have hm : (126806761930752 * z + 81554664379186) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 126806761930752 * z + 81554664379186 = 2 * (63403380965376 * z + 40777332189593) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T1 : ∀ z : ℕ, CollatzConjecture.shortcutStep (63403380965376 * z + 40777332189593) = 95105071448064 * z + 61165998284390 := by
    intro z
    have hodd : Odd (63403380965376 * z + 40777332189593) := by
      have hm : (63403380965376 * z + 40777332189593) % 2 = 1 := by omega
      exact Nat.odd_iff.mpr hm
    have hne : ¬ Even (63403380965376 * z + 40777332189593) := by
      rintro ⟨r, hr⟩
      obtain ⟨k, hk⟩ := hodd
      omega
    unfold CollatzConjecture.shortcutStep
    rw [if_neg hne, show 3 * (63403380965376 * z + 40777332189593) + 1 = 2 * (95105071448064 * z + 61165998284390) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T2 : ∀ z : ℕ, CollatzConjecture.shortcutStep (95105071448064 * z + 61165998284390) = 47552535724032 * z + 30582999142195 := by
    intro z
    have hev : Even (95105071448064 * z + 61165998284390) := by
      have hm : (95105071448064 * z + 61165998284390) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 95105071448064 * z + 61165998284390 = 2 * (47552535724032 * z + 30582999142195) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T3 : ∀ z : ℕ, CollatzConjecture.shortcutStep (47552535724032 * z + 30582999142195) = 71328803586048 * z + 45874498713293 := by
    intro z
    have hodd : Odd (47552535724032 * z + 30582999142195) := by
      have hm : (47552535724032 * z + 30582999142195) % 2 = 1 := by omega
      exact Nat.odd_iff.mpr hm
    have hne : ¬ Even (47552535724032 * z + 30582999142195) := by
      rintro ⟨r, hr⟩
      obtain ⟨k, hk⟩ := hodd
      omega
    unfold CollatzConjecture.shortcutStep
    rw [if_neg hne, show 3 * (47552535724032 * z + 30582999142195) + 1 = 2 * (71328803586048 * z + 45874498713293) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T4 : ∀ z : ℕ, CollatzConjecture.shortcutStep (71328803586048 * z + 45874498713293) = 106993205379072 * z + 68811748069940 := by
    intro z
    have hodd : Odd (71328803586048 * z + 45874498713293) := by
      have hm : (71328803586048 * z + 45874498713293) % 2 = 1 := by omega
      exact Nat.odd_iff.mpr hm
    have hne : ¬ Even (71328803586048 * z + 45874498713293) := by
      rintro ⟨r, hr⟩
      obtain ⟨k, hk⟩ := hodd
      omega
    unfold CollatzConjecture.shortcutStep
    rw [if_neg hne, show 3 * (71328803586048 * z + 45874498713293) + 1 = 2 * (106993205379072 * z + 68811748069940) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T5 : ∀ z : ℕ, CollatzConjecture.shortcutStep (106993205379072 * z + 68811748069940) = 53496602689536 * z + 34405874034970 := by
    intro z
    have hev : Even (106993205379072 * z + 68811748069940) := by
      have hm : (106993205379072 * z + 68811748069940) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 106993205379072 * z + 68811748069940 = 2 * (53496602689536 * z + 34405874034970) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T6 : ∀ z : ℕ, CollatzConjecture.shortcutStep (53496602689536 * z + 34405874034970) = 26748301344768 * z + 17202937017485 := by
    intro z
    have hev : Even (53496602689536 * z + 34405874034970) := by
      have hm : (53496602689536 * z + 34405874034970) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 53496602689536 * z + 34405874034970 = 2 * (26748301344768 * z + 17202937017485) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T7 : ∀ z : ℕ, CollatzConjecture.shortcutStep (26748301344768 * z + 17202937017485) = 40122452017152 * z + 25804405526228 := by
    intro z
    have hodd : Odd (26748301344768 * z + 17202937017485) := by
      have hm : (26748301344768 * z + 17202937017485) % 2 = 1 := by omega
      exact Nat.odd_iff.mpr hm
    have hne : ¬ Even (26748301344768 * z + 17202937017485) := by
      rintro ⟨r, hr⟩
      obtain ⟨k, hk⟩ := hodd
      omega
    unfold CollatzConjecture.shortcutStep
    rw [if_neg hne, show 3 * (26748301344768 * z + 17202937017485) + 1 = 2 * (40122452017152 * z + 25804405526228) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T8 : ∀ z : ℕ, CollatzConjecture.shortcutStep (40122452017152 * z + 25804405526228) = 20061226008576 * z + 12902202763114 := by
    intro z
    have hev : Even (40122452017152 * z + 25804405526228) := by
      have hm : (40122452017152 * z + 25804405526228) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 40122452017152 * z + 25804405526228 = 2 * (20061226008576 * z + 12902202763114) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T9 : ∀ z : ℕ, CollatzConjecture.shortcutStep (20061226008576 * z + 12902202763114) = 10030613004288 * z + 6451101381557 := by
    intro z
    have hev : Even (20061226008576 * z + 12902202763114) := by
      have hm : (20061226008576 * z + 12902202763114) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 20061226008576 * z + 12902202763114 = 2 * (10030613004288 * z + 6451101381557) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T10 : ∀ z : ℕ, CollatzConjecture.shortcutStep (10030613004288 * z + 6451101381557) = 15045919506432 * z + 9676652072336 := by
    intro z
    have hodd : Odd (10030613004288 * z + 6451101381557) := by
      have hm : (10030613004288 * z + 6451101381557) % 2 = 1 := by omega
      exact Nat.odd_iff.mpr hm
    have hne : ¬ Even (10030613004288 * z + 6451101381557) := by
      rintro ⟨r, hr⟩
      obtain ⟨k, hk⟩ := hodd
      omega
    unfold CollatzConjecture.shortcutStep
    rw [if_neg hne, show 3 * (10030613004288 * z + 6451101381557) + 1 = 2 * (15045919506432 * z + 9676652072336) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T11 : ∀ z : ℕ, CollatzConjecture.shortcutStep (15045919506432 * z + 9676652072336) = 7522959753216 * z + 4838326036168 := by
    intro z
    have hev : Even (15045919506432 * z + 9676652072336) := by
      have hm : (15045919506432 * z + 9676652072336) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 15045919506432 * z + 9676652072336 = 2 * (7522959753216 * z + 4838326036168) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T12 : ∀ z : ℕ, CollatzConjecture.shortcutStep (7522959753216 * z + 4838326036168) = 3761479876608 * z + 2419163018084 := by
    intro z
    have hev : Even (7522959753216 * z + 4838326036168) := by
      have hm : (7522959753216 * z + 4838326036168) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 7522959753216 * z + 4838326036168 = 2 * (3761479876608 * z + 2419163018084) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T13 : ∀ z : ℕ, CollatzConjecture.shortcutStep (3761479876608 * z + 2419163018084) = 1880739938304 * z + 1209581509042 := by
    intro z
    have hev : Even (3761479876608 * z + 2419163018084) := by
      have hm : (3761479876608 * z + 2419163018084) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 3761479876608 * z + 2419163018084 = 2 * (1880739938304 * z + 1209581509042) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T14 : ∀ z : ℕ, CollatzConjecture.shortcutStep (1880739938304 * z + 1209581509042) = 940369969152 * z + 604790754521 := by
    intro z
    have hev : Even (1880739938304 * z + 1209581509042) := by
      have hm : (1880739938304 * z + 1209581509042) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 1880739938304 * z + 1209581509042 = 2 * (940369969152 * z + 604790754521) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T15 : ∀ z : ℕ, CollatzConjecture.shortcutStep (940369969152 * z + 604790754521) = 1410554953728 * z + 907186131782 := by
    intro z
    have hodd : Odd (940369969152 * z + 604790754521) := by
      have hm : (940369969152 * z + 604790754521) % 2 = 1 := by omega
      exact Nat.odd_iff.mpr hm
    have hne : ¬ Even (940369969152 * z + 604790754521) := by
      rintro ⟨r, hr⟩
      obtain ⟨k, hk⟩ := hodd
      omega
    unfold CollatzConjecture.shortcutStep
    rw [if_neg hne, show 3 * (940369969152 * z + 604790754521) + 1 = 2 * (1410554953728 * z + 907186131782) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T16 : ∀ z : ℕ, CollatzConjecture.shortcutStep (1410554953728 * z + 907186131782) = 705277476864 * z + 453593065891 := by
    intro z
    have hev : Even (1410554953728 * z + 907186131782) := by
      have hm : (1410554953728 * z + 907186131782) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 1410554953728 * z + 907186131782 = 2 * (705277476864 * z + 453593065891) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T17 : ∀ z : ℕ, CollatzConjecture.shortcutStep (705277476864 * z + 453593065891) = 1057916215296 * z + 680389598837 := by
    intro z
    have hodd : Odd (705277476864 * z + 453593065891) := by
      have hm : (705277476864 * z + 453593065891) % 2 = 1 := by omega
      exact Nat.odd_iff.mpr hm
    have hne : ¬ Even (705277476864 * z + 453593065891) := by
      rintro ⟨r, hr⟩
      obtain ⟨k, hk⟩ := hodd
      omega
    unfold CollatzConjecture.shortcutStep
    rw [if_neg hne, show 3 * (705277476864 * z + 453593065891) + 1 = 2 * (1057916215296 * z + 680389598837) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T18 : ∀ z : ℕ, CollatzConjecture.shortcutStep (1057916215296 * z + 680389598837) = 1586874322944 * z + 1020584398256 := by
    intro z
    have hodd : Odd (1057916215296 * z + 680389598837) := by
      have hm : (1057916215296 * z + 680389598837) % 2 = 1 := by omega
      exact Nat.odd_iff.mpr hm
    have hne : ¬ Even (1057916215296 * z + 680389598837) := by
      rintro ⟨r, hr⟩
      obtain ⟨k, hk⟩ := hodd
      omega
    unfold CollatzConjecture.shortcutStep
    rw [if_neg hne, show 3 * (1057916215296 * z + 680389598837) + 1 = 2 * (1586874322944 * z + 1020584398256) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T19 : ∀ z : ℕ, CollatzConjecture.shortcutStep (1586874322944 * z + 1020584398256) = 793437161472 * z + 510292199128 := by
    intro z
    have hev : Even (1586874322944 * z + 1020584398256) := by
      have hm : (1586874322944 * z + 1020584398256) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 1586874322944 * z + 1020584398256 = 2 * (793437161472 * z + 510292199128) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T20 : ∀ z : ℕ, CollatzConjecture.shortcutStep (793437161472 * z + 510292199128) = 396718580736 * z + 255146099564 := by
    intro z
    have hev : Even (793437161472 * z + 510292199128) := by
      have hm : (793437161472 * z + 510292199128) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 793437161472 * z + 510292199128 = 2 * (396718580736 * z + 255146099564) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T21 : ∀ z : ℕ, CollatzConjecture.shortcutStep (396718580736 * z + 255146099564) = 198359290368 * z + 127573049782 := by
    intro z
    have hev : Even (396718580736 * z + 255146099564) := by
      have hm : (396718580736 * z + 255146099564) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 396718580736 * z + 255146099564 = 2 * (198359290368 * z + 127573049782) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T22 : ∀ z : ℕ, CollatzConjecture.shortcutStep (198359290368 * z + 127573049782) = 99179645184 * z + 63786524891 := by
    intro z
    have hev : Even (198359290368 * z + 127573049782) := by
      have hm : (198359290368 * z + 127573049782) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 198359290368 * z + 127573049782 = 2 * (99179645184 * z + 63786524891) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T23 : ∀ z : ℕ, CollatzConjecture.shortcutStep (99179645184 * z + 63786524891) = 148769467776 * z + 95679787337 := by
    intro z
    have hodd : Odd (99179645184 * z + 63786524891) := by
      have hm : (99179645184 * z + 63786524891) % 2 = 1 := by omega
      exact Nat.odd_iff.mpr hm
    have hne : ¬ Even (99179645184 * z + 63786524891) := by
      rintro ⟨r, hr⟩
      obtain ⟨k, hk⟩ := hodd
      omega
    unfold CollatzConjecture.shortcutStep
    rw [if_neg hne, show 3 * (99179645184 * z + 63786524891) + 1 = 2 * (148769467776 * z + 95679787337) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T24 : ∀ z : ℕ, CollatzConjecture.shortcutStep (148769467776 * z + 95679787337) = 223154201664 * z + 143519681006 := by
    intro z
    have hodd : Odd (148769467776 * z + 95679787337) := by
      have hm : (148769467776 * z + 95679787337) % 2 = 1 := by omega
      exact Nat.odd_iff.mpr hm
    have hne : ¬ Even (148769467776 * z + 95679787337) := by
      rintro ⟨r, hr⟩
      obtain ⟨k, hk⟩ := hodd
      omega
    unfold CollatzConjecture.shortcutStep
    rw [if_neg hne, show 3 * (148769467776 * z + 95679787337) + 1 = 2 * (223154201664 * z + 143519681006) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T25 : ∀ z : ℕ, CollatzConjecture.shortcutStep (223154201664 * z + 143519681006) = 111577100832 * z + 71759840503 := by
    intro z
    have hev : Even (223154201664 * z + 143519681006) := by
      have hm : (223154201664 * z + 143519681006) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 223154201664 * z + 143519681006 = 2 * (111577100832 * z + 71759840503) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T26 : ∀ z : ℕ, CollatzConjecture.shortcutStep (111577100832 * z + 71759840503) = 167365651248 * z + 107639760755 := by
    intro z
    have hodd : Odd (111577100832 * z + 71759840503) := by
      have hm : (111577100832 * z + 71759840503) % 2 = 1 := by omega
      exact Nat.odd_iff.mpr hm
    have hne : ¬ Even (111577100832 * z + 71759840503) := by
      rintro ⟨r, hr⟩
      obtain ⟨k, hk⟩ := hodd
      omega
    unfold CollatzConjecture.shortcutStep
    rw [if_neg hne, show 3 * (111577100832 * z + 71759840503) + 1 = 2 * (167365651248 * z + 107639760755) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T27 : ∀ z : ℕ, CollatzConjecture.shortcutStep (167365651248 * z + 107639760755) = 251048476872 * z + 161459641133 := by
    intro z
    have hodd : Odd (167365651248 * z + 107639760755) := by
      have hm : (167365651248 * z + 107639760755) % 2 = 1 := by omega
      exact Nat.odd_iff.mpr hm
    have hne : ¬ Even (167365651248 * z + 107639760755) := by
      rintro ⟨r, hr⟩
      obtain ⟨k, hk⟩ := hodd
      omega
    unfold CollatzConjecture.shortcutStep
    rw [if_neg hne, show 3 * (167365651248 * z + 107639760755) + 1 = 2 * (251048476872 * z + 161459641133) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T28 : ∀ z : ℕ, CollatzConjecture.shortcutStep (251048476872 * z + 161459641133) = 376572715308 * z + 242189461700 := by
    intro z
    have hodd : Odd (251048476872 * z + 161459641133) := by
      have hm : (251048476872 * z + 161459641133) % 2 = 1 := by omega
      exact Nat.odd_iff.mpr hm
    have hne : ¬ Even (251048476872 * z + 161459641133) := by
      rintro ⟨r, hr⟩
      obtain ⟨k, hk⟩ := hodd
      omega
    unfold CollatzConjecture.shortcutStep
    rw [if_neg hne, show 3 * (251048476872 * z + 161459641133) + 1 = 2 * (376572715308 * z + 242189461700) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T29 : ∀ z : ℕ, CollatzConjecture.shortcutStep (376572715308 * z + 242189461700) = 188286357654 * z + 121094730850 := by
    intro z
    have hev : Even (376572715308 * z + 242189461700) := by
      have hm : (376572715308 * z + 242189461700) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 376572715308 * z + 242189461700 = 2 * (188286357654 * z + 121094730850) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T30 : ∀ z : ℕ, CollatzConjecture.shortcutStep (188286357654 * z + 121094730850) = 94143178827 * z + 60547365425 := by
    intro z
    have hev : Even (188286357654 * z + 121094730850) := by
      have hm : (188286357654 * z + 121094730850) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 188286357654 * z + 121094730850 = 2 * (94143178827 * z + 60547365425) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  rw [show (31:ℕ) = 30+1 from rfl, Function.iterate_succ_apply, T0, show (30:ℕ) = 29+1 from rfl, Function.iterate_succ_apply, T1, show (29:ℕ) = 28+1 from rfl, Function.iterate_succ_apply, T2, show (28:ℕ) = 27+1 from rfl, Function.iterate_succ_apply, T3, show (27:ℕ) = 26+1 from rfl, Function.iterate_succ_apply, T4, show (26:ℕ) = 25+1 from rfl, Function.iterate_succ_apply, T5, show (25:ℕ) = 24+1 from rfl, Function.iterate_succ_apply, T6, show (24:ℕ) = 23+1 from rfl, Function.iterate_succ_apply, T7, show (23:ℕ) = 22+1 from rfl, Function.iterate_succ_apply, T8, show (22:ℕ) = 21+1 from rfl, Function.iterate_succ_apply, T9, show (21:ℕ) = 20+1 from rfl, Function.iterate_succ_apply, T10, show (20:ℕ) = 19+1 from rfl, Function.iterate_succ_apply, T11, show (19:ℕ) = 18+1 from rfl, Function.iterate_succ_apply, T12, show (18:ℕ) = 17+1 from rfl, Function.iterate_succ_apply, T13, show (17:ℕ) = 16+1 from rfl, Function.iterate_succ_apply, T14, show (16:ℕ) = 15+1 from rfl, Function.iterate_succ_apply, T15, show (15:ℕ) = 14+1 from rfl, Function.iterate_succ_apply, T16, show (14:ℕ) = 13+1 from rfl, Function.iterate_succ_apply, T17, show (13:ℕ) = 12+1 from rfl, Function.iterate_succ_apply, T18, show (12:ℕ) = 11+1 from rfl, Function.iterate_succ_apply, T19, show (11:ℕ) = 10+1 from rfl, Function.iterate_succ_apply, T20, show (10:ℕ) = 9+1 from rfl, Function.iterate_succ_apply, T21, show (9:ℕ) = 8+1 from rfl, Function.iterate_succ_apply, T22, show (8:ℕ) = 7+1 from rfl, Function.iterate_succ_apply, T23, show (7:ℕ) = 6+1 from rfl, Function.iterate_succ_apply, T24, show (6:ℕ) = 5+1 from rfl, Function.iterate_succ_apply, T25, show (5:ℕ) = 4+1 from rfl, Function.iterate_succ_apply, T26, show (4:ℕ) = 3+1 from rfl, Function.iterate_succ_apply, T27, show (3:ℕ) = 2+1 from rfl, Function.iterate_succ_apply, T28, show (2:ℕ) = 1+1 from rfl, Function.iterate_succ_apply, T29, show (1:ℕ) = 0+1 from rfl, Function.iterate_succ_apply, T30, Function.iterate_zero_apply]

theorem armD2_lo (z : ℕ) : CollatzConjecture.shortcutStep^[26] (106993205379072 * z + 68811748070194) = 94143178827 * z + 60547365425 := by
  have T0 : ∀ z : ℕ, CollatzConjecture.shortcutStep (106993205379072 * z + 68811748070194) = 53496602689536 * z + 34405874035097 := by
    intro z
    have hev : Even (106993205379072 * z + 68811748070194) := by
      have hm : (106993205379072 * z + 68811748070194) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 106993205379072 * z + 68811748070194 = 2 * (53496602689536 * z + 34405874035097) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T1 : ∀ z : ℕ, CollatzConjecture.shortcutStep (53496602689536 * z + 34405874035097) = 80244904034304 * z + 51608811052646 := by
    intro z
    have hodd : Odd (53496602689536 * z + 34405874035097) := by
      have hm : (53496602689536 * z + 34405874035097) % 2 = 1 := by omega
      exact Nat.odd_iff.mpr hm
    have hne : ¬ Even (53496602689536 * z + 34405874035097) := by
      rintro ⟨r, hr⟩
      obtain ⟨k, hk⟩ := hodd
      omega
    unfold CollatzConjecture.shortcutStep
    rw [if_neg hne, show 3 * (53496602689536 * z + 34405874035097) + 1 = 2 * (80244904034304 * z + 51608811052646) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T2 : ∀ z : ℕ, CollatzConjecture.shortcutStep (80244904034304 * z + 51608811052646) = 40122452017152 * z + 25804405526323 := by
    intro z
    have hev : Even (80244904034304 * z + 51608811052646) := by
      have hm : (80244904034304 * z + 51608811052646) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 80244904034304 * z + 51608811052646 = 2 * (40122452017152 * z + 25804405526323) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T3 : ∀ z : ℕ, CollatzConjecture.shortcutStep (40122452017152 * z + 25804405526323) = 60183678025728 * z + 38706608289485 := by
    intro z
    have hodd : Odd (40122452017152 * z + 25804405526323) := by
      have hm : (40122452017152 * z + 25804405526323) % 2 = 1 := by omega
      exact Nat.odd_iff.mpr hm
    have hne : ¬ Even (40122452017152 * z + 25804405526323) := by
      rintro ⟨r, hr⟩
      obtain ⟨k, hk⟩ := hodd
      omega
    unfold CollatzConjecture.shortcutStep
    rw [if_neg hne, show 3 * (40122452017152 * z + 25804405526323) + 1 = 2 * (60183678025728 * z + 38706608289485) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T4 : ∀ z : ℕ, CollatzConjecture.shortcutStep (60183678025728 * z + 38706608289485) = 90275517038592 * z + 58059912434228 := by
    intro z
    have hodd : Odd (60183678025728 * z + 38706608289485) := by
      have hm : (60183678025728 * z + 38706608289485) % 2 = 1 := by omega
      exact Nat.odd_iff.mpr hm
    have hne : ¬ Even (60183678025728 * z + 38706608289485) := by
      rintro ⟨r, hr⟩
      obtain ⟨k, hk⟩ := hodd
      omega
    unfold CollatzConjecture.shortcutStep
    rw [if_neg hne, show 3 * (60183678025728 * z + 38706608289485) + 1 = 2 * (90275517038592 * z + 58059912434228) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T5 : ∀ z : ℕ, CollatzConjecture.shortcutStep (90275517038592 * z + 58059912434228) = 45137758519296 * z + 29029956217114 := by
    intro z
    have hev : Even (90275517038592 * z + 58059912434228) := by
      have hm : (90275517038592 * z + 58059912434228) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 90275517038592 * z + 58059912434228 = 2 * (45137758519296 * z + 29029956217114) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T6 : ∀ z : ℕ, CollatzConjecture.shortcutStep (45137758519296 * z + 29029956217114) = 22568879259648 * z + 14514978108557 := by
    intro z
    have hev : Even (45137758519296 * z + 29029956217114) := by
      have hm : (45137758519296 * z + 29029956217114) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 45137758519296 * z + 29029956217114 = 2 * (22568879259648 * z + 14514978108557) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T7 : ∀ z : ℕ, CollatzConjecture.shortcutStep (22568879259648 * z + 14514978108557) = 33853318889472 * z + 21772467162836 := by
    intro z
    have hodd : Odd (22568879259648 * z + 14514978108557) := by
      have hm : (22568879259648 * z + 14514978108557) % 2 = 1 := by omega
      exact Nat.odd_iff.mpr hm
    have hne : ¬ Even (22568879259648 * z + 14514978108557) := by
      rintro ⟨r, hr⟩
      obtain ⟨k, hk⟩ := hodd
      omega
    unfold CollatzConjecture.shortcutStep
    rw [if_neg hne, show 3 * (22568879259648 * z + 14514978108557) + 1 = 2 * (33853318889472 * z + 21772467162836) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T8 : ∀ z : ℕ, CollatzConjecture.shortcutStep (33853318889472 * z + 21772467162836) = 16926659444736 * z + 10886233581418 := by
    intro z
    have hev : Even (33853318889472 * z + 21772467162836) := by
      have hm : (33853318889472 * z + 21772467162836) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 33853318889472 * z + 21772467162836 = 2 * (16926659444736 * z + 10886233581418) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T9 : ∀ z : ℕ, CollatzConjecture.shortcutStep (16926659444736 * z + 10886233581418) = 8463329722368 * z + 5443116790709 := by
    intro z
    have hev : Even (16926659444736 * z + 10886233581418) := by
      have hm : (16926659444736 * z + 10886233581418) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 16926659444736 * z + 10886233581418 = 2 * (8463329722368 * z + 5443116790709) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T10 : ∀ z : ℕ, CollatzConjecture.shortcutStep (8463329722368 * z + 5443116790709) = 12694994583552 * z + 8164675186064 := by
    intro z
    have hodd : Odd (8463329722368 * z + 5443116790709) := by
      have hm : (8463329722368 * z + 5443116790709) % 2 = 1 := by omega
      exact Nat.odd_iff.mpr hm
    have hne : ¬ Even (8463329722368 * z + 5443116790709) := by
      rintro ⟨r, hr⟩
      obtain ⟨k, hk⟩ := hodd
      omega
    unfold CollatzConjecture.shortcutStep
    rw [if_neg hne, show 3 * (8463329722368 * z + 5443116790709) + 1 = 2 * (12694994583552 * z + 8164675186064) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T11 : ∀ z : ℕ, CollatzConjecture.shortcutStep (12694994583552 * z + 8164675186064) = 6347497291776 * z + 4082337593032 := by
    intro z
    have hev : Even (12694994583552 * z + 8164675186064) := by
      have hm : (12694994583552 * z + 8164675186064) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 12694994583552 * z + 8164675186064 = 2 * (6347497291776 * z + 4082337593032) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T12 : ∀ z : ℕ, CollatzConjecture.shortcutStep (6347497291776 * z + 4082337593032) = 3173748645888 * z + 2041168796516 := by
    intro z
    have hev : Even (6347497291776 * z + 4082337593032) := by
      have hm : (6347497291776 * z + 4082337593032) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 6347497291776 * z + 4082337593032 = 2 * (3173748645888 * z + 2041168796516) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T13 : ∀ z : ℕ, CollatzConjecture.shortcutStep (3173748645888 * z + 2041168796516) = 1586874322944 * z + 1020584398258 := by
    intro z
    have hev : Even (3173748645888 * z + 2041168796516) := by
      have hm : (3173748645888 * z + 2041168796516) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 3173748645888 * z + 2041168796516 = 2 * (1586874322944 * z + 1020584398258) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T14 : ∀ z : ℕ, CollatzConjecture.shortcutStep (1586874322944 * z + 1020584398258) = 793437161472 * z + 510292199129 := by
    intro z
    have hev : Even (1586874322944 * z + 1020584398258) := by
      have hm : (1586874322944 * z + 1020584398258) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 1586874322944 * z + 1020584398258 = 2 * (793437161472 * z + 510292199129) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T15 : ∀ z : ℕ, CollatzConjecture.shortcutStep (793437161472 * z + 510292199129) = 1190155742208 * z + 765438298694 := by
    intro z
    have hodd : Odd (793437161472 * z + 510292199129) := by
      have hm : (793437161472 * z + 510292199129) % 2 = 1 := by omega
      exact Nat.odd_iff.mpr hm
    have hne : ¬ Even (793437161472 * z + 510292199129) := by
      rintro ⟨r, hr⟩
      obtain ⟨k, hk⟩ := hodd
      omega
    unfold CollatzConjecture.shortcutStep
    rw [if_neg hne, show 3 * (793437161472 * z + 510292199129) + 1 = 2 * (1190155742208 * z + 765438298694) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T16 : ∀ z : ℕ, CollatzConjecture.shortcutStep (1190155742208 * z + 765438298694) = 595077871104 * z + 382719149347 := by
    intro z
    have hev : Even (1190155742208 * z + 765438298694) := by
      have hm : (1190155742208 * z + 765438298694) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 1190155742208 * z + 765438298694 = 2 * (595077871104 * z + 382719149347) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T17 : ∀ z : ℕ, CollatzConjecture.shortcutStep (595077871104 * z + 382719149347) = 892616806656 * z + 574078724021 := by
    intro z
    have hodd : Odd (595077871104 * z + 382719149347) := by
      have hm : (595077871104 * z + 382719149347) % 2 = 1 := by omega
      exact Nat.odd_iff.mpr hm
    have hne : ¬ Even (595077871104 * z + 382719149347) := by
      rintro ⟨r, hr⟩
      obtain ⟨k, hk⟩ := hodd
      omega
    unfold CollatzConjecture.shortcutStep
    rw [if_neg hne, show 3 * (595077871104 * z + 382719149347) + 1 = 2 * (892616806656 * z + 574078724021) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T18 : ∀ z : ℕ, CollatzConjecture.shortcutStep (892616806656 * z + 574078724021) = 1338925209984 * z + 861118086032 := by
    intro z
    have hodd : Odd (892616806656 * z + 574078724021) := by
      have hm : (892616806656 * z + 574078724021) % 2 = 1 := by omega
      exact Nat.odd_iff.mpr hm
    have hne : ¬ Even (892616806656 * z + 574078724021) := by
      rintro ⟨r, hr⟩
      obtain ⟨k, hk⟩ := hodd
      omega
    unfold CollatzConjecture.shortcutStep
    rw [if_neg hne, show 3 * (892616806656 * z + 574078724021) + 1 = 2 * (1338925209984 * z + 861118086032) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T19 : ∀ z : ℕ, CollatzConjecture.shortcutStep (1338925209984 * z + 861118086032) = 669462604992 * z + 430559043016 := by
    intro z
    have hev : Even (1338925209984 * z + 861118086032) := by
      have hm : (1338925209984 * z + 861118086032) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 1338925209984 * z + 861118086032 = 2 * (669462604992 * z + 430559043016) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T20 : ∀ z : ℕ, CollatzConjecture.shortcutStep (669462604992 * z + 430559043016) = 334731302496 * z + 215279521508 := by
    intro z
    have hev : Even (669462604992 * z + 430559043016) := by
      have hm : (669462604992 * z + 430559043016) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 669462604992 * z + 430559043016 = 2 * (334731302496 * z + 215279521508) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T21 : ∀ z : ℕ, CollatzConjecture.shortcutStep (334731302496 * z + 215279521508) = 167365651248 * z + 107639760754 := by
    intro z
    have hev : Even (334731302496 * z + 215279521508) := by
      have hm : (334731302496 * z + 215279521508) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 334731302496 * z + 215279521508 = 2 * (167365651248 * z + 107639760754) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T22 : ∀ z : ℕ, CollatzConjecture.shortcutStep (167365651248 * z + 107639760754) = 83682825624 * z + 53819880377 := by
    intro z
    have hev : Even (167365651248 * z + 107639760754) := by
      have hm : (167365651248 * z + 107639760754) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 167365651248 * z + 107639760754 = 2 * (83682825624 * z + 53819880377) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T23 : ∀ z : ℕ, CollatzConjecture.shortcutStep (83682825624 * z + 53819880377) = 125524238436 * z + 80729820566 := by
    intro z
    have hodd : Odd (83682825624 * z + 53819880377) := by
      have hm : (83682825624 * z + 53819880377) % 2 = 1 := by omega
      exact Nat.odd_iff.mpr hm
    have hne : ¬ Even (83682825624 * z + 53819880377) := by
      rintro ⟨r, hr⟩
      obtain ⟨k, hk⟩ := hodd
      omega
    unfold CollatzConjecture.shortcutStep
    rw [if_neg hne, show 3 * (83682825624 * z + 53819880377) + 1 = 2 * (125524238436 * z + 80729820566) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T24 : ∀ z : ℕ, CollatzConjecture.shortcutStep (125524238436 * z + 80729820566) = 62762119218 * z + 40364910283 := by
    intro z
    have hev : Even (125524238436 * z + 80729820566) := by
      have hm : (125524238436 * z + 80729820566) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 125524238436 * z + 80729820566 = 2 * (62762119218 * z + 40364910283) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T25 : ∀ z : ℕ, CollatzConjecture.shortcutStep (62762119218 * z + 40364910283) = 94143178827 * z + 60547365425 := by
    intro z
    have hodd : Odd (62762119218 * z + 40364910283) := by
      have hm : (62762119218 * z + 40364910283) % 2 = 1 := by omega
      exact Nat.odd_iff.mpr hm
    have hne : ¬ Even (62762119218 * z + 40364910283) := by
      rintro ⟨r, hr⟩
      obtain ⟨k, hk⟩ := hodd
      omega
    unfold CollatzConjecture.shortcutStep
    rw [if_neg hne, show 3 * (62762119218 * z + 40364910283) + 1 = 2 * (94143178827 * z + 60547365425) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  rw [show (26:ℕ) = 25+1 from rfl, Function.iterate_succ_apply, T0, show (25:ℕ) = 24+1 from rfl, Function.iterate_succ_apply, T1, show (24:ℕ) = 23+1 from rfl, Function.iterate_succ_apply, T2, show (23:ℕ) = 22+1 from rfl, Function.iterate_succ_apply, T3, show (22:ℕ) = 21+1 from rfl, Function.iterate_succ_apply, T4, show (21:ℕ) = 20+1 from rfl, Function.iterate_succ_apply, T5, show (20:ℕ) = 19+1 from rfl, Function.iterate_succ_apply, T6, show (19:ℕ) = 18+1 from rfl, Function.iterate_succ_apply, T7, show (18:ℕ) = 17+1 from rfl, Function.iterate_succ_apply, T8, show (17:ℕ) = 16+1 from rfl, Function.iterate_succ_apply, T9, show (16:ℕ) = 15+1 from rfl, Function.iterate_succ_apply, T10, show (15:ℕ) = 14+1 from rfl, Function.iterate_succ_apply, T11, show (14:ℕ) = 13+1 from rfl, Function.iterate_succ_apply, T12, show (13:ℕ) = 12+1 from rfl, Function.iterate_succ_apply, T13, show (12:ℕ) = 11+1 from rfl, Function.iterate_succ_apply, T14, show (11:ℕ) = 10+1 from rfl, Function.iterate_succ_apply, T15, show (10:ℕ) = 9+1 from rfl, Function.iterate_succ_apply, T16, show (9:ℕ) = 8+1 from rfl, Function.iterate_succ_apply, T17, show (8:ℕ) = 7+1 from rfl, Function.iterate_succ_apply, T18, show (7:ℕ) = 6+1 from rfl, Function.iterate_succ_apply, T19, show (6:ℕ) = 5+1 from rfl, Function.iterate_succ_apply, T20, show (5:ℕ) = 4+1 from rfl, Function.iterate_succ_apply, T21, show (4:ℕ) = 3+1 from rfl, Function.iterate_succ_apply, T22, show (3:ℕ) = 2+1 from rfl, Function.iterate_succ_apply, T23, show (2:ℕ) = 1+1 from rfl, Function.iterate_succ_apply, T24, show (1:ℕ) = 0+1 from rfl, Function.iterate_succ_apply, T25, Function.iterate_zero_apply]

theorem armB2_up (z : ℕ) : CollatzConjecture.shortcutStep^[31] (1141260857376768 * z + 733991979412673) = 94143178827 * z + 60547365424 := by
  have T0 : ∀ z : ℕ, CollatzConjecture.shortcutStep (1141260857376768 * z + 733991979412673) = 1711891286065152 * z + 1100987969119010 := by
    intro z
    have hodd : Odd (1141260857376768 * z + 733991979412673) := by
      have hm : (1141260857376768 * z + 733991979412673) % 2 = 1 := by omega
      exact Nat.odd_iff.mpr hm
    have hne : ¬ Even (1141260857376768 * z + 733991979412673) := by
      rintro ⟨r, hr⟩
      obtain ⟨k, hk⟩ := hodd
      omega
    unfold CollatzConjecture.shortcutStep
    rw [if_neg hne, show 3 * (1141260857376768 * z + 733991979412673) + 1 = 2 * (1711891286065152 * z + 1100987969119010) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T1 : ∀ z : ℕ, CollatzConjecture.shortcutStep (1711891286065152 * z + 1100987969119010) = 855945643032576 * z + 550493984559505 := by
    intro z
    have hev : Even (1711891286065152 * z + 1100987969119010) := by
      have hm : (1711891286065152 * z + 1100987969119010) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 1711891286065152 * z + 1100987969119010 = 2 * (855945643032576 * z + 550493984559505) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T2 : ∀ z : ℕ, CollatzConjecture.shortcutStep (855945643032576 * z + 550493984559505) = 1283918464548864 * z + 825740976839258 := by
    intro z
    have hodd : Odd (855945643032576 * z + 550493984559505) := by
      have hm : (855945643032576 * z + 550493984559505) % 2 = 1 := by omega
      exact Nat.odd_iff.mpr hm
    have hne : ¬ Even (855945643032576 * z + 550493984559505) := by
      rintro ⟨r, hr⟩
      obtain ⟨k, hk⟩ := hodd
      omega
    unfold CollatzConjecture.shortcutStep
    rw [if_neg hne, show 3 * (855945643032576 * z + 550493984559505) + 1 = 2 * (1283918464548864 * z + 825740976839258) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T3 : ∀ z : ℕ, CollatzConjecture.shortcutStep (1283918464548864 * z + 825740976839258) = 641959232274432 * z + 412870488419629 := by
    intro z
    have hev : Even (1283918464548864 * z + 825740976839258) := by
      have hm : (1283918464548864 * z + 825740976839258) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 1283918464548864 * z + 825740976839258 = 2 * (641959232274432 * z + 412870488419629) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T4 : ∀ z : ℕ, CollatzConjecture.shortcutStep (641959232274432 * z + 412870488419629) = 962938848411648 * z + 619305732629444 := by
    intro z
    have hodd : Odd (641959232274432 * z + 412870488419629) := by
      have hm : (641959232274432 * z + 412870488419629) % 2 = 1 := by omega
      exact Nat.odd_iff.mpr hm
    have hne : ¬ Even (641959232274432 * z + 412870488419629) := by
      rintro ⟨r, hr⟩
      obtain ⟨k, hk⟩ := hodd
      omega
    unfold CollatzConjecture.shortcutStep
    rw [if_neg hne, show 3 * (641959232274432 * z + 412870488419629) + 1 = 2 * (962938848411648 * z + 619305732629444) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T5 : ∀ z : ℕ, CollatzConjecture.shortcutStep (962938848411648 * z + 619305732629444) = 481469424205824 * z + 309652866314722 := by
    intro z
    have hev : Even (962938848411648 * z + 619305732629444) := by
      have hm : (962938848411648 * z + 619305732629444) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 962938848411648 * z + 619305732629444 = 2 * (481469424205824 * z + 309652866314722) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T6 : ∀ z : ℕ, CollatzConjecture.shortcutStep (481469424205824 * z + 309652866314722) = 240734712102912 * z + 154826433157361 := by
    intro z
    have hev : Even (481469424205824 * z + 309652866314722) := by
      have hm : (481469424205824 * z + 309652866314722) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 481469424205824 * z + 309652866314722 = 2 * (240734712102912 * z + 154826433157361) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T7 : ∀ z : ℕ, CollatzConjecture.shortcutStep (240734712102912 * z + 154826433157361) = 361102068154368 * z + 232239649736042 := by
    intro z
    have hodd : Odd (240734712102912 * z + 154826433157361) := by
      have hm : (240734712102912 * z + 154826433157361) % 2 = 1 := by omega
      exact Nat.odd_iff.mpr hm
    have hne : ¬ Even (240734712102912 * z + 154826433157361) := by
      rintro ⟨r, hr⟩
      obtain ⟨k, hk⟩ := hodd
      omega
    unfold CollatzConjecture.shortcutStep
    rw [if_neg hne, show 3 * (240734712102912 * z + 154826433157361) + 1 = 2 * (361102068154368 * z + 232239649736042) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T8 : ∀ z : ℕ, CollatzConjecture.shortcutStep (361102068154368 * z + 232239649736042) = 180551034077184 * z + 116119824868021 := by
    intro z
    have hev : Even (361102068154368 * z + 232239649736042) := by
      have hm : (361102068154368 * z + 232239649736042) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 361102068154368 * z + 232239649736042 = 2 * (180551034077184 * z + 116119824868021) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T9 : ∀ z : ℕ, CollatzConjecture.shortcutStep (180551034077184 * z + 116119824868021) = 270826551115776 * z + 174179737302032 := by
    intro z
    have hodd : Odd (180551034077184 * z + 116119824868021) := by
      have hm : (180551034077184 * z + 116119824868021) % 2 = 1 := by omega
      exact Nat.odd_iff.mpr hm
    have hne : ¬ Even (180551034077184 * z + 116119824868021) := by
      rintro ⟨r, hr⟩
      obtain ⟨k, hk⟩ := hodd
      omega
    unfold CollatzConjecture.shortcutStep
    rw [if_neg hne, show 3 * (180551034077184 * z + 116119824868021) + 1 = 2 * (270826551115776 * z + 174179737302032) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T10 : ∀ z : ℕ, CollatzConjecture.shortcutStep (270826551115776 * z + 174179737302032) = 135413275557888 * z + 87089868651016 := by
    intro z
    have hev : Even (270826551115776 * z + 174179737302032) := by
      have hm : (270826551115776 * z + 174179737302032) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 270826551115776 * z + 174179737302032 = 2 * (135413275557888 * z + 87089868651016) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T11 : ∀ z : ℕ, CollatzConjecture.shortcutStep (135413275557888 * z + 87089868651016) = 67706637778944 * z + 43544934325508 := by
    intro z
    have hev : Even (135413275557888 * z + 87089868651016) := by
      have hm : (135413275557888 * z + 87089868651016) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 135413275557888 * z + 87089868651016 = 2 * (67706637778944 * z + 43544934325508) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T12 : ∀ z : ℕ, CollatzConjecture.shortcutStep (67706637778944 * z + 43544934325508) = 33853318889472 * z + 21772467162754 := by
    intro z
    have hev : Even (67706637778944 * z + 43544934325508) := by
      have hm : (67706637778944 * z + 43544934325508) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 67706637778944 * z + 43544934325508 = 2 * (33853318889472 * z + 21772467162754) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T13 : ∀ z : ℕ, CollatzConjecture.shortcutStep (33853318889472 * z + 21772467162754) = 16926659444736 * z + 10886233581377 := by
    intro z
    have hev : Even (33853318889472 * z + 21772467162754) := by
      have hm : (33853318889472 * z + 21772467162754) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 33853318889472 * z + 21772467162754 = 2 * (16926659444736 * z + 10886233581377) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T14 : ∀ z : ℕ, CollatzConjecture.shortcutStep (16926659444736 * z + 10886233581377) = 25389989167104 * z + 16329350372066 := by
    intro z
    have hodd : Odd (16926659444736 * z + 10886233581377) := by
      have hm : (16926659444736 * z + 10886233581377) % 2 = 1 := by omega
      exact Nat.odd_iff.mpr hm
    have hne : ¬ Even (16926659444736 * z + 10886233581377) := by
      rintro ⟨r, hr⟩
      obtain ⟨k, hk⟩ := hodd
      omega
    unfold CollatzConjecture.shortcutStep
    rw [if_neg hne, show 3 * (16926659444736 * z + 10886233581377) + 1 = 2 * (25389989167104 * z + 16329350372066) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T15 : ∀ z : ℕ, CollatzConjecture.shortcutStep (25389989167104 * z + 16329350372066) = 12694994583552 * z + 8164675186033 := by
    intro z
    have hev : Even (25389989167104 * z + 16329350372066) := by
      have hm : (25389989167104 * z + 16329350372066) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 25389989167104 * z + 16329350372066 = 2 * (12694994583552 * z + 8164675186033) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T16 : ∀ z : ℕ, CollatzConjecture.shortcutStep (12694994583552 * z + 8164675186033) = 19042491875328 * z + 12247012779050 := by
    intro z
    have hodd : Odd (12694994583552 * z + 8164675186033) := by
      have hm : (12694994583552 * z + 8164675186033) % 2 = 1 := by omega
      exact Nat.odd_iff.mpr hm
    have hne : ¬ Even (12694994583552 * z + 8164675186033) := by
      rintro ⟨r, hr⟩
      obtain ⟨k, hk⟩ := hodd
      omega
    unfold CollatzConjecture.shortcutStep
    rw [if_neg hne, show 3 * (12694994583552 * z + 8164675186033) + 1 = 2 * (19042491875328 * z + 12247012779050) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T17 : ∀ z : ℕ, CollatzConjecture.shortcutStep (19042491875328 * z + 12247012779050) = 9521245937664 * z + 6123506389525 := by
    intro z
    have hev : Even (19042491875328 * z + 12247012779050) := by
      have hm : (19042491875328 * z + 12247012779050) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 19042491875328 * z + 12247012779050 = 2 * (9521245937664 * z + 6123506389525) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T18 : ∀ z : ℕ, CollatzConjecture.shortcutStep (9521245937664 * z + 6123506389525) = 14281868906496 * z + 9185259584288 := by
    intro z
    have hodd : Odd (9521245937664 * z + 6123506389525) := by
      have hm : (9521245937664 * z + 6123506389525) % 2 = 1 := by omega
      exact Nat.odd_iff.mpr hm
    have hne : ¬ Even (9521245937664 * z + 6123506389525) := by
      rintro ⟨r, hr⟩
      obtain ⟨k, hk⟩ := hodd
      omega
    unfold CollatzConjecture.shortcutStep
    rw [if_neg hne, show 3 * (9521245937664 * z + 6123506389525) + 1 = 2 * (14281868906496 * z + 9185259584288) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T19 : ∀ z : ℕ, CollatzConjecture.shortcutStep (14281868906496 * z + 9185259584288) = 7140934453248 * z + 4592629792144 := by
    intro z
    have hev : Even (14281868906496 * z + 9185259584288) := by
      have hm : (14281868906496 * z + 9185259584288) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 14281868906496 * z + 9185259584288 = 2 * (7140934453248 * z + 4592629792144) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T20 : ∀ z : ℕ, CollatzConjecture.shortcutStep (7140934453248 * z + 4592629792144) = 3570467226624 * z + 2296314896072 := by
    intro z
    have hev : Even (7140934453248 * z + 4592629792144) := by
      have hm : (7140934453248 * z + 4592629792144) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 7140934453248 * z + 4592629792144 = 2 * (3570467226624 * z + 2296314896072) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T21 : ∀ z : ℕ, CollatzConjecture.shortcutStep (3570467226624 * z + 2296314896072) = 1785233613312 * z + 1148157448036 := by
    intro z
    have hev : Even (3570467226624 * z + 2296314896072) := by
      have hm : (3570467226624 * z + 2296314896072) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 3570467226624 * z + 2296314896072 = 2 * (1785233613312 * z + 1148157448036) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T22 : ∀ z : ℕ, CollatzConjecture.shortcutStep (1785233613312 * z + 1148157448036) = 892616806656 * z + 574078724018 := by
    intro z
    have hev : Even (1785233613312 * z + 1148157448036) := by
      have hm : (1785233613312 * z + 1148157448036) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 1785233613312 * z + 1148157448036 = 2 * (892616806656 * z + 574078724018) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T23 : ∀ z : ℕ, CollatzConjecture.shortcutStep (892616806656 * z + 574078724018) = 446308403328 * z + 287039362009 := by
    intro z
    have hev : Even (892616806656 * z + 574078724018) := by
      have hm : (892616806656 * z + 574078724018) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 892616806656 * z + 574078724018 = 2 * (446308403328 * z + 287039362009) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T24 : ∀ z : ℕ, CollatzConjecture.shortcutStep (446308403328 * z + 287039362009) = 669462604992 * z + 430559043014 := by
    intro z
    have hodd : Odd (446308403328 * z + 287039362009) := by
      have hm : (446308403328 * z + 287039362009) % 2 = 1 := by omega
      exact Nat.odd_iff.mpr hm
    have hne : ¬ Even (446308403328 * z + 287039362009) := by
      rintro ⟨r, hr⟩
      obtain ⟨k, hk⟩ := hodd
      omega
    unfold CollatzConjecture.shortcutStep
    rw [if_neg hne, show 3 * (446308403328 * z + 287039362009) + 1 = 2 * (669462604992 * z + 430559043014) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T25 : ∀ z : ℕ, CollatzConjecture.shortcutStep (669462604992 * z + 430559043014) = 334731302496 * z + 215279521507 := by
    intro z
    have hev : Even (669462604992 * z + 430559043014) := by
      have hm : (669462604992 * z + 430559043014) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 669462604992 * z + 430559043014 = 2 * (334731302496 * z + 215279521507) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T26 : ∀ z : ℕ, CollatzConjecture.shortcutStep (334731302496 * z + 215279521507) = 502096953744 * z + 322919282261 := by
    intro z
    have hodd : Odd (334731302496 * z + 215279521507) := by
      have hm : (334731302496 * z + 215279521507) % 2 = 1 := by omega
      exact Nat.odd_iff.mpr hm
    have hne : ¬ Even (334731302496 * z + 215279521507) := by
      rintro ⟨r, hr⟩
      obtain ⟨k, hk⟩ := hodd
      omega
    unfold CollatzConjecture.shortcutStep
    rw [if_neg hne, show 3 * (334731302496 * z + 215279521507) + 1 = 2 * (502096953744 * z + 322919282261) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T27 : ∀ z : ℕ, CollatzConjecture.shortcutStep (502096953744 * z + 322919282261) = 753145430616 * z + 484378923392 := by
    intro z
    have hodd : Odd (502096953744 * z + 322919282261) := by
      have hm : (502096953744 * z + 322919282261) % 2 = 1 := by omega
      exact Nat.odd_iff.mpr hm
    have hne : ¬ Even (502096953744 * z + 322919282261) := by
      rintro ⟨r, hr⟩
      obtain ⟨k, hk⟩ := hodd
      omega
    unfold CollatzConjecture.shortcutStep
    rw [if_neg hne, show 3 * (502096953744 * z + 322919282261) + 1 = 2 * (753145430616 * z + 484378923392) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T28 : ∀ z : ℕ, CollatzConjecture.shortcutStep (753145430616 * z + 484378923392) = 376572715308 * z + 242189461696 := by
    intro z
    have hev : Even (753145430616 * z + 484378923392) := by
      have hm : (753145430616 * z + 484378923392) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 753145430616 * z + 484378923392 = 2 * (376572715308 * z + 242189461696) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T29 : ∀ z : ℕ, CollatzConjecture.shortcutStep (376572715308 * z + 242189461696) = 188286357654 * z + 121094730848 := by
    intro z
    have hev : Even (376572715308 * z + 242189461696) := by
      have hm : (376572715308 * z + 242189461696) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 376572715308 * z + 242189461696 = 2 * (188286357654 * z + 121094730848) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T30 : ∀ z : ℕ, CollatzConjecture.shortcutStep (188286357654 * z + 121094730848) = 94143178827 * z + 60547365424 := by
    intro z
    have hev : Even (188286357654 * z + 121094730848) := by
      have hm : (188286357654 * z + 121094730848) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 188286357654 * z + 121094730848 = 2 * (94143178827 * z + 60547365424) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  rw [show (31:ℕ) = 30+1 from rfl, Function.iterate_succ_apply, T0, show (30:ℕ) = 29+1 from rfl, Function.iterate_succ_apply, T1, show (29:ℕ) = 28+1 from rfl, Function.iterate_succ_apply, T2, show (28:ℕ) = 27+1 from rfl, Function.iterate_succ_apply, T3, show (27:ℕ) = 26+1 from rfl, Function.iterate_succ_apply, T4, show (26:ℕ) = 25+1 from rfl, Function.iterate_succ_apply, T5, show (25:ℕ) = 24+1 from rfl, Function.iterate_succ_apply, T6, show (24:ℕ) = 23+1 from rfl, Function.iterate_succ_apply, T7, show (23:ℕ) = 22+1 from rfl, Function.iterate_succ_apply, T8, show (22:ℕ) = 21+1 from rfl, Function.iterate_succ_apply, T9, show (21:ℕ) = 20+1 from rfl, Function.iterate_succ_apply, T10, show (20:ℕ) = 19+1 from rfl, Function.iterate_succ_apply, T11, show (19:ℕ) = 18+1 from rfl, Function.iterate_succ_apply, T12, show (18:ℕ) = 17+1 from rfl, Function.iterate_succ_apply, T13, show (17:ℕ) = 16+1 from rfl, Function.iterate_succ_apply, T14, show (16:ℕ) = 15+1 from rfl, Function.iterate_succ_apply, T15, show (15:ℕ) = 14+1 from rfl, Function.iterate_succ_apply, T16, show (14:ℕ) = 13+1 from rfl, Function.iterate_succ_apply, T17, show (13:ℕ) = 12+1 from rfl, Function.iterate_succ_apply, T18, show (12:ℕ) = 11+1 from rfl, Function.iterate_succ_apply, T19, show (11:ℕ) = 10+1 from rfl, Function.iterate_succ_apply, T20, show (10:ℕ) = 9+1 from rfl, Function.iterate_succ_apply, T21, show (9:ℕ) = 8+1 from rfl, Function.iterate_succ_apply, T22, show (8:ℕ) = 7+1 from rfl, Function.iterate_succ_apply, T23, show (7:ℕ) = 6+1 from rfl, Function.iterate_succ_apply, T24, show (6:ℕ) = 5+1 from rfl, Function.iterate_succ_apply, T25, show (5:ℕ) = 4+1 from rfl, Function.iterate_succ_apply, T26, show (4:ℕ) = 3+1 from rfl, Function.iterate_succ_apply, T27, show (3:ℕ) = 2+1 from rfl, Function.iterate_succ_apply, T28, show (2:ℕ) = 1+1 from rfl, Function.iterate_succ_apply, T29, show (1:ℕ) = 0+1 from rfl, Function.iterate_succ_apply, T30, Function.iterate_zero_apply]

theorem armD2_up (z : ℕ) : CollatzConjecture.shortcutStep^[26] (962938848411648 * z + 619305732631745) = 94143178827 * z + 60547365424 := by
  have T0 : ∀ z : ℕ, CollatzConjecture.shortcutStep (962938848411648 * z + 619305732631745) = 1444408272617472 * z + 928958598947618 := by
    intro z
    have hodd : Odd (962938848411648 * z + 619305732631745) := by
      have hm : (962938848411648 * z + 619305732631745) % 2 = 1 := by omega
      exact Nat.odd_iff.mpr hm
    have hne : ¬ Even (962938848411648 * z + 619305732631745) := by
      rintro ⟨r, hr⟩
      obtain ⟨k, hk⟩ := hodd
      omega
    unfold CollatzConjecture.shortcutStep
    rw [if_neg hne, show 3 * (962938848411648 * z + 619305732631745) + 1 = 2 * (1444408272617472 * z + 928958598947618) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T1 : ∀ z : ℕ, CollatzConjecture.shortcutStep (1444408272617472 * z + 928958598947618) = 722204136308736 * z + 464479299473809 := by
    intro z
    have hev : Even (1444408272617472 * z + 928958598947618) := by
      have hm : (1444408272617472 * z + 928958598947618) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 1444408272617472 * z + 928958598947618 = 2 * (722204136308736 * z + 464479299473809) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T2 : ∀ z : ℕ, CollatzConjecture.shortcutStep (722204136308736 * z + 464479299473809) = 1083306204463104 * z + 696718949210714 := by
    intro z
    have hodd : Odd (722204136308736 * z + 464479299473809) := by
      have hm : (722204136308736 * z + 464479299473809) % 2 = 1 := by omega
      exact Nat.odd_iff.mpr hm
    have hne : ¬ Even (722204136308736 * z + 464479299473809) := by
      rintro ⟨r, hr⟩
      obtain ⟨k, hk⟩ := hodd
      omega
    unfold CollatzConjecture.shortcutStep
    rw [if_neg hne, show 3 * (722204136308736 * z + 464479299473809) + 1 = 2 * (1083306204463104 * z + 696718949210714) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T3 : ∀ z : ℕ, CollatzConjecture.shortcutStep (1083306204463104 * z + 696718949210714) = 541653102231552 * z + 348359474605357 := by
    intro z
    have hev : Even (1083306204463104 * z + 696718949210714) := by
      have hm : (1083306204463104 * z + 696718949210714) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 1083306204463104 * z + 696718949210714 = 2 * (541653102231552 * z + 348359474605357) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T4 : ∀ z : ℕ, CollatzConjecture.shortcutStep (541653102231552 * z + 348359474605357) = 812479653347328 * z + 522539211908036 := by
    intro z
    have hodd : Odd (541653102231552 * z + 348359474605357) := by
      have hm : (541653102231552 * z + 348359474605357) % 2 = 1 := by omega
      exact Nat.odd_iff.mpr hm
    have hne : ¬ Even (541653102231552 * z + 348359474605357) := by
      rintro ⟨r, hr⟩
      obtain ⟨k, hk⟩ := hodd
      omega
    unfold CollatzConjecture.shortcutStep
    rw [if_neg hne, show 3 * (541653102231552 * z + 348359474605357) + 1 = 2 * (812479653347328 * z + 522539211908036) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T5 : ∀ z : ℕ, CollatzConjecture.shortcutStep (812479653347328 * z + 522539211908036) = 406239826673664 * z + 261269605954018 := by
    intro z
    have hev : Even (812479653347328 * z + 522539211908036) := by
      have hm : (812479653347328 * z + 522539211908036) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 812479653347328 * z + 522539211908036 = 2 * (406239826673664 * z + 261269605954018) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T6 : ∀ z : ℕ, CollatzConjecture.shortcutStep (406239826673664 * z + 261269605954018) = 203119913336832 * z + 130634802977009 := by
    intro z
    have hev : Even (406239826673664 * z + 261269605954018) := by
      have hm : (406239826673664 * z + 261269605954018) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 406239826673664 * z + 261269605954018 = 2 * (203119913336832 * z + 130634802977009) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T7 : ∀ z : ℕ, CollatzConjecture.shortcutStep (203119913336832 * z + 130634802977009) = 304679870005248 * z + 195952204465514 := by
    intro z
    have hodd : Odd (203119913336832 * z + 130634802977009) := by
      have hm : (203119913336832 * z + 130634802977009) % 2 = 1 := by omega
      exact Nat.odd_iff.mpr hm
    have hne : ¬ Even (203119913336832 * z + 130634802977009) := by
      rintro ⟨r, hr⟩
      obtain ⟨k, hk⟩ := hodd
      omega
    unfold CollatzConjecture.shortcutStep
    rw [if_neg hne, show 3 * (203119913336832 * z + 130634802977009) + 1 = 2 * (304679870005248 * z + 195952204465514) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T8 : ∀ z : ℕ, CollatzConjecture.shortcutStep (304679870005248 * z + 195952204465514) = 152339935002624 * z + 97976102232757 := by
    intro z
    have hev : Even (304679870005248 * z + 195952204465514) := by
      have hm : (304679870005248 * z + 195952204465514) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 304679870005248 * z + 195952204465514 = 2 * (152339935002624 * z + 97976102232757) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T9 : ∀ z : ℕ, CollatzConjecture.shortcutStep (152339935002624 * z + 97976102232757) = 228509902503936 * z + 146964153349136 := by
    intro z
    have hodd : Odd (152339935002624 * z + 97976102232757) := by
      have hm : (152339935002624 * z + 97976102232757) % 2 = 1 := by omega
      exact Nat.odd_iff.mpr hm
    have hne : ¬ Even (152339935002624 * z + 97976102232757) := by
      rintro ⟨r, hr⟩
      obtain ⟨k, hk⟩ := hodd
      omega
    unfold CollatzConjecture.shortcutStep
    rw [if_neg hne, show 3 * (152339935002624 * z + 97976102232757) + 1 = 2 * (228509902503936 * z + 146964153349136) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T10 : ∀ z : ℕ, CollatzConjecture.shortcutStep (228509902503936 * z + 146964153349136) = 114254951251968 * z + 73482076674568 := by
    intro z
    have hev : Even (228509902503936 * z + 146964153349136) := by
      have hm : (228509902503936 * z + 146964153349136) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 228509902503936 * z + 146964153349136 = 2 * (114254951251968 * z + 73482076674568) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T11 : ∀ z : ℕ, CollatzConjecture.shortcutStep (114254951251968 * z + 73482076674568) = 57127475625984 * z + 36741038337284 := by
    intro z
    have hev : Even (114254951251968 * z + 73482076674568) := by
      have hm : (114254951251968 * z + 73482076674568) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 114254951251968 * z + 73482076674568 = 2 * (57127475625984 * z + 36741038337284) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T12 : ∀ z : ℕ, CollatzConjecture.shortcutStep (57127475625984 * z + 36741038337284) = 28563737812992 * z + 18370519168642 := by
    intro z
    have hev : Even (57127475625984 * z + 36741038337284) := by
      have hm : (57127475625984 * z + 36741038337284) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 57127475625984 * z + 36741038337284 = 2 * (28563737812992 * z + 18370519168642) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T13 : ∀ z : ℕ, CollatzConjecture.shortcutStep (28563737812992 * z + 18370519168642) = 14281868906496 * z + 9185259584321 := by
    intro z
    have hev : Even (28563737812992 * z + 18370519168642) := by
      have hm : (28563737812992 * z + 18370519168642) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 28563737812992 * z + 18370519168642 = 2 * (14281868906496 * z + 9185259584321) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T14 : ∀ z : ℕ, CollatzConjecture.shortcutStep (14281868906496 * z + 9185259584321) = 21422803359744 * z + 13777889376482 := by
    intro z
    have hodd : Odd (14281868906496 * z + 9185259584321) := by
      have hm : (14281868906496 * z + 9185259584321) % 2 = 1 := by omega
      exact Nat.odd_iff.mpr hm
    have hne : ¬ Even (14281868906496 * z + 9185259584321) := by
      rintro ⟨r, hr⟩
      obtain ⟨k, hk⟩ := hodd
      omega
    unfold CollatzConjecture.shortcutStep
    rw [if_neg hne, show 3 * (14281868906496 * z + 9185259584321) + 1 = 2 * (21422803359744 * z + 13777889376482) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T15 : ∀ z : ℕ, CollatzConjecture.shortcutStep (21422803359744 * z + 13777889376482) = 10711401679872 * z + 6888944688241 := by
    intro z
    have hev : Even (21422803359744 * z + 13777889376482) := by
      have hm : (21422803359744 * z + 13777889376482) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 21422803359744 * z + 13777889376482 = 2 * (10711401679872 * z + 6888944688241) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T16 : ∀ z : ℕ, CollatzConjecture.shortcutStep (10711401679872 * z + 6888944688241) = 16067102519808 * z + 10333417032362 := by
    intro z
    have hodd : Odd (10711401679872 * z + 6888944688241) := by
      have hm : (10711401679872 * z + 6888944688241) % 2 = 1 := by omega
      exact Nat.odd_iff.mpr hm
    have hne : ¬ Even (10711401679872 * z + 6888944688241) := by
      rintro ⟨r, hr⟩
      obtain ⟨k, hk⟩ := hodd
      omega
    unfold CollatzConjecture.shortcutStep
    rw [if_neg hne, show 3 * (10711401679872 * z + 6888944688241) + 1 = 2 * (16067102519808 * z + 10333417032362) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T17 : ∀ z : ℕ, CollatzConjecture.shortcutStep (16067102519808 * z + 10333417032362) = 8033551259904 * z + 5166708516181 := by
    intro z
    have hev : Even (16067102519808 * z + 10333417032362) := by
      have hm : (16067102519808 * z + 10333417032362) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 16067102519808 * z + 10333417032362 = 2 * (8033551259904 * z + 5166708516181) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T18 : ∀ z : ℕ, CollatzConjecture.shortcutStep (8033551259904 * z + 5166708516181) = 12050326889856 * z + 7750062774272 := by
    intro z
    have hodd : Odd (8033551259904 * z + 5166708516181) := by
      have hm : (8033551259904 * z + 5166708516181) % 2 = 1 := by omega
      exact Nat.odd_iff.mpr hm
    have hne : ¬ Even (8033551259904 * z + 5166708516181) := by
      rintro ⟨r, hr⟩
      obtain ⟨k, hk⟩ := hodd
      omega
    unfold CollatzConjecture.shortcutStep
    rw [if_neg hne, show 3 * (8033551259904 * z + 5166708516181) + 1 = 2 * (12050326889856 * z + 7750062774272) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T19 : ∀ z : ℕ, CollatzConjecture.shortcutStep (12050326889856 * z + 7750062774272) = 6025163444928 * z + 3875031387136 := by
    intro z
    have hev : Even (12050326889856 * z + 7750062774272) := by
      have hm : (12050326889856 * z + 7750062774272) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 12050326889856 * z + 7750062774272 = 2 * (6025163444928 * z + 3875031387136) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T20 : ∀ z : ℕ, CollatzConjecture.shortcutStep (6025163444928 * z + 3875031387136) = 3012581722464 * z + 1937515693568 := by
    intro z
    have hev : Even (6025163444928 * z + 3875031387136) := by
      have hm : (6025163444928 * z + 3875031387136) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 6025163444928 * z + 3875031387136 = 2 * (3012581722464 * z + 1937515693568) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T21 : ∀ z : ℕ, CollatzConjecture.shortcutStep (3012581722464 * z + 1937515693568) = 1506290861232 * z + 968757846784 := by
    intro z
    have hev : Even (3012581722464 * z + 1937515693568) := by
      have hm : (3012581722464 * z + 1937515693568) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 3012581722464 * z + 1937515693568 = 2 * (1506290861232 * z + 968757846784) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T22 : ∀ z : ℕ, CollatzConjecture.shortcutStep (1506290861232 * z + 968757846784) = 753145430616 * z + 484378923392 := by
    intro z
    have hev : Even (1506290861232 * z + 968757846784) := by
      have hm : (1506290861232 * z + 968757846784) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 1506290861232 * z + 968757846784 = 2 * (753145430616 * z + 484378923392) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T23 : ∀ z : ℕ, CollatzConjecture.shortcutStep (753145430616 * z + 484378923392) = 376572715308 * z + 242189461696 := by
    intro z
    have hev : Even (753145430616 * z + 484378923392) := by
      have hm : (753145430616 * z + 484378923392) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 753145430616 * z + 484378923392 = 2 * (376572715308 * z + 242189461696) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T24 : ∀ z : ℕ, CollatzConjecture.shortcutStep (376572715308 * z + 242189461696) = 188286357654 * z + 121094730848 := by
    intro z
    have hev : Even (376572715308 * z + 242189461696) := by
      have hm : (376572715308 * z + 242189461696) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 376572715308 * z + 242189461696 = 2 * (188286357654 * z + 121094730848) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T25 : ∀ z : ℕ, CollatzConjecture.shortcutStep (188286357654 * z + 121094730848) = 94143178827 * z + 60547365424 := by
    intro z
    have hev : Even (188286357654 * z + 121094730848) := by
      have hm : (188286357654 * z + 121094730848) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 188286357654 * z + 121094730848 = 2 * (94143178827 * z + 60547365424) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  rw [show (26:ℕ) = 25+1 from rfl, Function.iterate_succ_apply, T0, show (25:ℕ) = 24+1 from rfl, Function.iterate_succ_apply, T1, show (24:ℕ) = 23+1 from rfl, Function.iterate_succ_apply, T2, show (23:ℕ) = 22+1 from rfl, Function.iterate_succ_apply, T3, show (22:ℕ) = 21+1 from rfl, Function.iterate_succ_apply, T4, show (21:ℕ) = 20+1 from rfl, Function.iterate_succ_apply, T5, show (20:ℕ) = 19+1 from rfl, Function.iterate_succ_apply, T6, show (19:ℕ) = 18+1 from rfl, Function.iterate_succ_apply, T7, show (18:ℕ) = 17+1 from rfl, Function.iterate_succ_apply, T8, show (17:ℕ) = 16+1 from rfl, Function.iterate_succ_apply, T9, show (16:ℕ) = 15+1 from rfl, Function.iterate_succ_apply, T10, show (15:ℕ) = 14+1 from rfl, Function.iterate_succ_apply, T11, show (14:ℕ) = 13+1 from rfl, Function.iterate_succ_apply, T12, show (13:ℕ) = 12+1 from rfl, Function.iterate_succ_apply, T13, show (12:ℕ) = 11+1 from rfl, Function.iterate_succ_apply, T14, show (11:ℕ) = 10+1 from rfl, Function.iterate_succ_apply, T15, show (10:ℕ) = 9+1 from rfl, Function.iterate_succ_apply, T16, show (9:ℕ) = 8+1 from rfl, Function.iterate_succ_apply, T17, show (8:ℕ) = 7+1 from rfl, Function.iterate_succ_apply, T18, show (7:ℕ) = 6+1 from rfl, Function.iterate_succ_apply, T19, show (6:ℕ) = 5+1 from rfl, Function.iterate_succ_apply, T20, show (5:ℕ) = 4+1 from rfl, Function.iterate_succ_apply, T21, show (4:ℕ) = 3+1 from rfl, Function.iterate_succ_apply, T22, show (3:ℕ) = 2+1 from rfl, Function.iterate_succ_apply, T23, show (2:ℕ) = 1+1 from rfl, Function.iterate_succ_apply, T24, show (1:ℕ) = 0+1 from rfl, Function.iterate_succ_apply, T25, Function.iterate_zero_apply]

theorem foot_B2 (z : ℕ) : CollatzConjecture.Row314FootRank.Foot (126806761930752 * z + 81554664379186) := by
  refine ⟨CollatzConjecture.Row314FootRank.b243_97,
    CollatzConjecture.Row314FootRank.CompanionBook.of243_97,
    ⟨⟨105698098, 75497472⟩, 23, false⟩, ?_, ?_⟩
  · simp [CollatzConjecture.Row314FootRank.b243_97]
  · dsimp only
    omega


theorem foot_D2 (z : ℕ) : CollatzConjecture.Row314FootRank.Foot (106993205379072 * z + 68811748070194) := by
  refine ⟨CollatzConjecture.Row314FootRank.b243_97,
    CollatzConjecture.Row314FootRank.CompanionBook.of243_97,
    ⟨⟨105698098, 75497472⟩, 23, false⟩, ?_, ?_⟩
  · simp [CollatzConjecture.Row314FootRank.b243_97]
  · dsimp only
    omega


theorem not_raised_B2 (z : ℕ) :
    ¬ CollatzConjecture.Row314OwnThreeFourFive.Raised (126806761930752 * z + 81554664379186) := by
  unfold CollatzConjecture.Row314OwnThreeFourFive.Raised
  simp only [not_or]
  exact ⟨by omega, by omega, by omega, by omega⟩


theorem not_raised_D2 (z : ℕ) :
    ¬ CollatzConjecture.Row314OwnThreeFourFive.Raised (106993205379072 * z + 68811748070194) := by
  unfold CollatzConjecture.Row314OwnThreeFourFive.Raised
  simp only [not_or]
  exact ⟨by omega, by omega, by omega, by omega⟩


theorem not_called_2 (z : ℕ) :
    ¬ CollatzConjecture.Row314FootCallerCheap.Called (126806761930752 * z + 81554664379186) := by
  intro hcall
  obtain ⟨F, gs, hp, g, hg, t, hfoot, hb⟩ := hcall
  cases hp with
  | of243_123 =>
      simp only [CollatzConjecture.Row314JointCheap.book243_123] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of729_13 =>
      simp only [CollatzConjecture.Row314JointCheap.book729_13] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of729_48 =>
      simp only [CollatzConjecture.Row314JointCheap.book729_48] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of729_67 =>
      simp only [CollatzConjecture.Row314JointCheap.book729_67] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of729_76 =>
      simp only [CollatzConjecture.Row314JointCheap.book729_76] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of729_87 =>
      simp only [CollatzConjecture.Row314JointCheap.book729_87] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of729_90 =>
      simp only [CollatzConjecture.Row314JointCheap.book729_90] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of729_114 =>
      simp only [CollatzConjecture.Row314JointCheap.book729_114] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of729_131 =>
      simp only [CollatzConjecture.Row314JointCheap.book729_131] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of729_170 =>
      simp only [CollatzConjecture.Row314JointCheap.book729_170] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of729_185 =>
      simp only [CollatzConjecture.Row314JointCheap.book729_185] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of729_212 =>
      simp only [CollatzConjecture.Row314JointCheap.book729_212] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of729_218 =>
      simp only [CollatzConjecture.Row314JointCheap.book729_218] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of729_220 =>
      simp only [CollatzConjecture.Row314JointCheap.book729_220] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of729_222 =>
      simp only [CollatzConjecture.Row314JointCheap.book729_222] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of729_256 =>
      simp only [CollatzConjecture.Row314JointCheap.book729_256] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of729_259 =>
      simp only [CollatzConjecture.Row314JointCheap.book729_259] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of729_357 =>
      simp only [CollatzConjecture.Row314JointCheap.book729_357] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of729_413 =>
      simp only [CollatzConjecture.Row314JointCheap.book729_413] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of729_548 =>
      simp only [CollatzConjecture.Row314JointCheap.book729_548] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of729_600 =>
      simp only [CollatzConjecture.Row314JointCheap.book729_600] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of729_653 =>
      simp only [CollatzConjecture.Row314JointCheap.book729_653] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of729_656 =>
      simp only [CollatzConjecture.Row314JointCheap.book729_656] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of729_110 =>
      simp only [CollatzConjecture.Row314JointCheap.book729_110] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of6561_3669 =>
      simp only [CollatzConjecture.Row314JointCheap.book6561_3669] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of19683_6061 =>
      simp only [CollatzConjecture.Row314JointCheap.book19683_6061] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of19683_9545 =>
      simp only [CollatzConjecture.Row314JointCheap.book19683_9545] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of19683_11339 =>
      simp only [CollatzConjecture.Row314JointCheap.book19683_11339] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of19683_19383 =>
      simp only [CollatzConjecture.Row314JointCheap.book19683_19383] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of59049_1907 =>
      simp only [CollatzConjecture.Row314JointCheap.book59049_1907] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of59049_11040 =>
      simp only [CollatzConjecture.Row314JointCheap.book59049_11040] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of59049_13283 =>
      simp only [CollatzConjecture.Row314JointCheap.book59049_13283] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of59049_17342 =>
      simp only [CollatzConjecture.Row314JointCheap.book59049_17342] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of59049_28383 =>
      simp only [CollatzConjecture.Row314JointCheap.book59049_28383] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of59049_30996 =>
      simp only [CollatzConjecture.Row314JointCheap.book59049_30996] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of59049_34558 =>
      simp only [CollatzConjecture.Row314JointCheap.book59049_34558] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of59049_35429 =>
      simp only [CollatzConjecture.Row314JointCheap.book59049_35429] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of59049_39862 =>
      simp only [CollatzConjecture.Row314JointCheap.book59049_39862] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of59049_49315 =>
      simp only [CollatzConjecture.Row314JointCheap.book59049_49315] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of59049_49883 =>
      simp only [CollatzConjecture.Row314JointCheap.book59049_49883] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of59049_50163 =>
      simp only [CollatzConjecture.Row314JointCheap.book59049_50163] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of177147_1320 =>
      simp only [CollatzConjecture.Row314JointCheap.book177147_1320] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of177147_26511 =>
      simp only [CollatzConjecture.Row314JointCheap.book177147_26511] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of177147_31299 =>
      simp only [CollatzConjecture.Row314JointCheap.book177147_31299] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of177147_31725 =>
      simp only [CollatzConjecture.Row314JointCheap.book177147_31725] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of177147_36158 =>
      simp only [CollatzConjecture.Row314JointCheap.book177147_36158] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of177147_36368 =>
      simp only [CollatzConjecture.Row314JointCheap.book177147_36368] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of177147_40591 =>
      simp only [CollatzConjecture.Row314JointCheap.book177147_40591] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of177147_45450 =>
      simp only [CollatzConjecture.Row314JointCheap.book177147_45450] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of177147_77120 =>
      simp only [CollatzConjecture.Row314JointCheap.book177147_77120] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of177147_90211 =>
      simp only [CollatzConjecture.Row314JointCheap.book177147_90211] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of177147_90845 =>
      simp only [CollatzConjecture.Row314JointCheap.book177147_90845] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of177147_90950 =>
      simp only [CollatzConjecture.Row314JointCheap.book177147_90950] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of177147_95065 =>
      simp only [CollatzConjecture.Row314JointCheap.book177147_95065] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of177147_95485 =>
      simp only [CollatzConjecture.Row314JointCheap.book177147_95485] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of177147_118716 =>
      simp only [CollatzConjecture.Row314JointCheap.book177147_118716] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of177147_125374 =>
      simp only [CollatzConjecture.Row314JointCheap.book177147_125374] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of177147_139886 =>
      simp only [CollatzConjecture.Row314JointCheap.book177147_139886] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of177147_142709 =>
      simp only [CollatzConjecture.Row314JointCheap.book177147_142709] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of177147_161154 =>
      simp only [CollatzConjecture.Row314JointCheap.book177147_161154] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of531441_12771 =>
      simp only [CollatzConjecture.Row314JointCheap.book531441_12771] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of531441_39815 =>
      simp only [CollatzConjecture.Row314JointCheap.book531441_39815] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of531441_58166 =>
      simp only [CollatzConjecture.Row314JointCheap.book531441_58166] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of531441_60007 =>
      simp only [CollatzConjecture.Row314JointCheap.book531441_60007] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of531441_70251 =>
      simp only [CollatzConjecture.Row314JointCheap.book531441_70251] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of531441_106812 =>
      simp only [CollatzConjecture.Row314JointCheap.book531441_106812] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of531441_132630 =>
      simp only [CollatzConjecture.Row314JointCheap.book531441_132630] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of531441_139064 =>
      simp only [CollatzConjecture.Row314JointCheap.book531441_139064] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of531441_152207 =>
      simp only [CollatzConjecture.Row314JointCheap.book531441_152207] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of531441_194351 =>
      simp only [CollatzConjecture.Row314JointCheap.book531441_194351] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of531441_234304 =>
      simp only [CollatzConjecture.Row314JointCheap.book531441_234304] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of531441_243024 =>
      simp only [CollatzConjecture.Row314JointCheap.book531441_243024] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of531441_247398 =>
      simp only [CollatzConjecture.Row314JointCheap.book531441_247398] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of531441_258515 =>
      simp only [CollatzConjecture.Row314JointCheap.book531441_258515] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of531441_287941 =>
      simp only [CollatzConjecture.Row314JointCheap.book531441_287941] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of531441_288392 =>
      simp only [CollatzConjecture.Row314JointCheap.book531441_288392] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of531441_301344 =>
      simp only [CollatzConjecture.Row314JointCheap.book531441_301344] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of531441_347801 =>
      simp only [CollatzConjecture.Row314JointCheap.book531441_347801] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of531441_372923 =>
      simp only [CollatzConjecture.Row314JointCheap.book531441_372923] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of531441_375931 =>
      simp only [CollatzConjecture.Row314JointCheap.book531441_375931] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of531441_422386 =>
      simp only [CollatzConjecture.Row314JointCheap.book531441_422386] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of531441_469824 =>
      simp only [CollatzConjecture.Row314JointCheap.book531441_469824] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of531441_469972 =>
      simp only [CollatzConjecture.Row314JointCheap.book531441_469972] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of531441_486890 =>
      simp only [CollatzConjecture.Row314JointCheap.book531441_486890] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of531441_508794 =>
      simp only [CollatzConjecture.Row314JointCheap.book531441_508794] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of1594323_58757 =>
      simp only [CollatzConjecture.Row314JointCheap.book1594323_58757] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of1594323_69704 =>
      simp only [CollatzConjecture.Row314JointCheap.book1594323_69704] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of1594323_125617 =>
      simp only [CollatzConjecture.Row314JointCheap.book1594323_125617] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of1594323_136727 =>
      simp only [CollatzConjecture.Row314JointCheap.book1594323_136727] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of1594323_180467 =>
      simp only [CollatzConjecture.Row314JointCheap.book1594323_180467] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of1594323_190718 =>
      simp only [CollatzConjecture.Row314JointCheap.book1594323_190718] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of1594323_216465 =>
      simp only [CollatzConjecture.Row314JointCheap.book1594323_216465] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of1594323_229703 =>
      simp only [CollatzConjecture.Row314JointCheap.book1594323_229703] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of1594323_240337 =>
      simp only [CollatzConjecture.Row314JointCheap.book1594323_240337] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of1594323_251573 =>
      simp only [CollatzConjecture.Row314JointCheap.book1594323_251573] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of1594323_253554 =>
      simp only [CollatzConjecture.Row314JointCheap.book1594323_253554] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of1594323_306827 =>
      simp only [CollatzConjecture.Row314JointCheap.book1594323_306827] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of1594323_314753 =>
      simp only [CollatzConjecture.Row314JointCheap.book1594323_314753] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of1594323_405728 =>
      simp only [CollatzConjecture.Row314JointCheap.book1594323_405728] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of1594323_541942 =>
      simp only [CollatzConjecture.Row314JointCheap.book1594323_541942] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of1594323_617193 =>
      simp only [CollatzConjecture.Row314JointCheap.book1594323_617193] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of1594323_629924 =>
      simp only [CollatzConjecture.Row314JointCheap.book1594323_629924] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of1594323_937169 =>
      simp only [CollatzConjecture.Row314JointCheap.book1594323_937169] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of1594323_1025998 =>
      simp only [CollatzConjecture.Row314JointCheap.book1594323_1025998] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of1594323_1086558 =>
      simp only [CollatzConjecture.Row314JointCheap.book1594323_1086558] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of1594323_1103357 =>
      simp only [CollatzConjecture.Row314JointCheap.book1594323_1103357] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of1594323_1161365 =>
      simp only [CollatzConjecture.Row314JointCheap.book1594323_1161365] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of1594323_1181938 =>
      simp only [CollatzConjecture.Row314JointCheap.book1594323_1181938] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of1594323_1184577 =>
      simp only [CollatzConjecture.Row314JointCheap.book1594323_1184577] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of1594323_1188499 =>
      simp only [CollatzConjecture.Row314JointCheap.book1594323_1188499] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of1594323_1229472 =>
      simp only [CollatzConjecture.Row314JointCheap.book1594323_1229472] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of1594323_1269418 =>
      simp only [CollatzConjecture.Row314JointCheap.book1594323_1269418] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of1594323_1274867 =>
      simp only [CollatzConjecture.Row314JointCheap.book1594323_1274867] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of1594323_1411052 =>
      simp only [CollatzConjecture.Row314JointCheap.book1594323_1411052] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of1594323_1471500 =>
      simp only [CollatzConjecture.Row314JointCheap.book1594323_1471500] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of1594323_1516895 =>
      simp only [CollatzConjecture.Row314JointCheap.book1594323_1516895] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of1594323_1522138 =>
      simp only [CollatzConjecture.Row314JointCheap.book1594323_1522138] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of1594323_1592632 =>
      simp only [CollatzConjecture.Row314JointCheap.book1594323_1592632] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of4782969_57311 =>
      simp only [CollatzConjecture.Row314JointCheap.book4782969_57311] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of4782969_125118 =>
      simp only [CollatzConjecture.Row314JointCheap.book4782969_125118] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of4782969_167965 =>
      simp only [CollatzConjecture.Row314JointCheap.book4782969_167965] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of4782969_245322 =>
      simp only [CollatzConjecture.Row314JointCheap.book4782969_245322] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of4782969_290717 =>
      simp only [CollatzConjecture.Row314JointCheap.book4782969_290717] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of4782969_426902 =>
      simp only [CollatzConjecture.Row314JointCheap.book4782969_426902] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of4782969_608482 =>
      simp only [CollatzConjecture.Row314JointCheap.book4782969_608482] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of4782969_944609 =>
      simp only [CollatzConjecture.Row314JointCheap.book4782969_944609] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of4782969_971487 =>
      simp only [CollatzConjecture.Row314JointCheap.book4782969_971487] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of4782969_1062834 =>
      simp only [CollatzConjecture.Row314JointCheap.book4782969_1062834] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of4782969_1157301 =>
      simp only [CollatzConjecture.Row314JointCheap.book4782969_1157301] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of4782969_1197733 =>
      simp only [CollatzConjecture.Row314JointCheap.book4782969_1197733] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of4782969_1202696 =>
      simp only [CollatzConjecture.Row314JointCheap.book4782969_1202696] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of4782969_1204686 =>
      simp only [CollatzConjecture.Row314JointCheap.book4782969_1204686] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of4782969_1250081 =>
      simp only [CollatzConjecture.Row314JointCheap.book4782969_1250081] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of4782969_1338881 =>
      simp only [CollatzConjecture.Row314JointCheap.book4782969_1338881] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of4782969_1386266 =>
      simp only [CollatzConjecture.Row314JointCheap.book4782969_1386266] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of4782969_1520461 =>
      simp only [CollatzConjecture.Row314JointCheap.book4782969_1520461] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of4782969_1567846 =>
      simp only [CollatzConjecture.Row314JointCheap.book4782969_1567846] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of4782969_1719441 =>
      simp only [CollatzConjecture.Row314JointCheap.book4782969_1719441] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of4782969_1762288 =>
      simp only [CollatzConjecture.Row314JointCheap.book4782969_1762288] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of4782969_1839645 =>
      simp only [CollatzConjecture.Row314JointCheap.book4782969_1839645] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of4782969_1885040 =>
      simp only [CollatzConjecture.Row314JointCheap.book4782969_1885040] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of4782969_2021225 =>
      simp only [CollatzConjecture.Row314JointCheap.book4782969_2021225] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of4782969_2202805 =>
      simp only [CollatzConjecture.Row314JointCheap.book4782969_2202805] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of4782969_2270373 =>
      simp only [CollatzConjecture.Row314JointCheap.book4782969_2270373] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of4782969_2425103 =>
      simp only [CollatzConjecture.Row314JointCheap.book4782969_2425103] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of4782969_2447239 =>
      simp only [CollatzConjecture.Row314JointCheap.book4782969_2447239] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of4782969_2536109 =>
      simp only [CollatzConjecture.Row314JointCheap.book4782969_2536109] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of4782969_2766275 =>
      simp only [CollatzConjecture.Row314JointCheap.book4782969_2766275] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of4782969_3023717 =>
      simp only [CollatzConjecture.Row314JointCheap.book4782969_3023717] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of4782969_3050817 =>
      simp only [CollatzConjecture.Row314JointCheap.book4782969_3050817] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of4782969_3116427 =>
      simp only [CollatzConjecture.Row314JointCheap.book4782969_3116427] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of4782969_3160862 =>
      simp only [CollatzConjecture.Row314JointCheap.book4782969_3160862] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of4782969_3305967 =>
      simp only [CollatzConjecture.Row314JointCheap.book4782969_3305967] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of4782969_3532383 =>
      simp only [CollatzConjecture.Row314JointCheap.book4782969_3532383] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of4782969_3553441 =>
      simp only [CollatzConjecture.Row314JointCheap.book4782969_3553441] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of4782969_3577778 =>
      simp only [CollatzConjecture.Row314JointCheap.book4782969_3577778] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of4782969_3586246 =>
      simp only [CollatzConjecture.Row314JointCheap.book4782969_3586246] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of4782969_3612644 =>
      simp only [CollatzConjecture.Row314JointCheap.book4782969_3612644] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of4782969_3681016 =>
      simp only [CollatzConjecture.Row314JointCheap.book4782969_3681016] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of4782969_3713963 =>
      simp only [CollatzConjecture.Row314JointCheap.book4782969_3713963] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of4782969_3895543 =>
      simp only [CollatzConjecture.Row314JointCheap.book4782969_3895543] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of4782969_4251480 =>
      simp only [CollatzConjecture.Row314JointCheap.book4782969_4251480] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of4782969_4360598 =>
      simp only [CollatzConjecture.Row314JointCheap.book4782969_4360598] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of4782969_4698510 =>
      simp only [CollatzConjecture.Row314JointCheap.book4782969_4698510] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of14348907_1677078 =>
      simp only [CollatzConjecture.Row314JointCheap.book14348907_1677078] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of14348907_1866921 =>
      simp only [CollatzConjecture.Row314JointCheap.book14348907_1866921] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of14348907_3082198 =>
      simp only [CollatzConjecture.Row314JointCheap.book14348907_3082198] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of14348907_3236409 =>
      simp only [CollatzConjecture.Row314JointCheap.book14348907_3236409] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of14348907_4625800 =>
      simp only [CollatzConjecture.Row314JointCheap.book14348907_4625800] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of14348907_5076476 =>
      simp only [CollatzConjecture.Row314JointCheap.book14348907_5076476] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of14348907_6614446 =>
      simp only [CollatzConjecture.Row314JointCheap.book14348907_6614446] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of14348907_6823207 =>
      simp only [CollatzConjecture.Row314JointCheap.book14348907_6823207] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of14348907_7744462 =>
      simp only [CollatzConjecture.Row314JointCheap.book14348907_7744462] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of14348907_8382538 =>
      simp only [CollatzConjecture.Row314JointCheap.book14348907_8382538] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of14348907_9978504 =>
      simp only [CollatzConjecture.Row314JointCheap.book14348907_9978504] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of14348907_10652795 =>
      simp only [CollatzConjecture.Row314JointCheap.book14348907_10652795] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of14348907_11288411 =>
      simp only [CollatzConjecture.Row314JointCheap.book14348907_11288411] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of14348907_11424596 =>
      simp only [CollatzConjecture.Row314JointCheap.book14348907_11424596] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of14348907_11865029 =>
      simp only [CollatzConjecture.Row314JointCheap.book14348907_11865029] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of14348907_12418919 =>
      simp only [CollatzConjecture.Row314JointCheap.book14348907_12418919] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of14348907_12748091 =>
      simp only [CollatzConjecture.Row314JointCheap.book14348907_12748091] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of14348907_12847742 =>
      simp only [CollatzConjecture.Row314JointCheap.book14348907_12847742] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of14348907_12983927 =>
      simp only [CollatzConjecture.Row314JointCheap.book14348907_12983927] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of14348907_13030595 =>
      simp only [CollatzConjecture.Row314JointCheap.book14348907_13030595] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of43046721_664615 =>
      simp only [CollatzConjecture.Row314JointCheap.book43046721_664615] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of43046721_3274398 =>
      simp only [CollatzConjecture.Row314JointCheap.book43046721_3274398] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of43046721_3355236 =>
      simp only [CollatzConjecture.Row314JointCheap.book43046721_3355236] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of43046721_5129819 =>
      simp only [CollatzConjecture.Row314JointCheap.book43046721_5129819] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of43046721_5915555 =>
      simp only [CollatzConjecture.Row314JointCheap.book43046721_5915555] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of43046721_6657523 =>
      simp only [CollatzConjecture.Row314JointCheap.book43046721_6657523] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of43046721_7982116 =>
      simp only [CollatzConjecture.Row314JointCheap.book43046721_7982116] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of43046721_13102754 =>
      simp only [CollatzConjecture.Row314JointCheap.book43046721_13102754] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of43046721_16346087 =>
      simp only [CollatzConjecture.Row314JointCheap.book43046721_16346087] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of43046721_22850272 =>
      simp only [CollatzConjecture.Row314JointCheap.book43046721_22850272] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of43046721_24216300 =>
      simp only [CollatzConjecture.Row314JointCheap.book43046721_24216300] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of43046721_27315476 =>
      simp only [CollatzConjecture.Row314JointCheap.book43046721_27315476] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of43046721_28390857 =>
      simp only [CollatzConjecture.Row314JointCheap.book43046721_28390857] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of43046721_31040043 =>
      simp only [CollatzConjecture.Row314JointCheap.book43046721_31040043] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | of43046721_33963818 =>
      simp only [CollatzConjecture.Row314JointCheap.book43046721_33963818] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega

theorem not_interior_2 (z : ℕ) :
    ¬ CollatzConjecture.Row314JointInterior.Donors (126806761930752 * z + 81554664379186) := by
  intro hdon
  obtain ⟨rs, hp, rec, hr, hmod⟩ := hdon
  cases hp with
  | b4608_1202Path =>
      simp only [CollatzConjecture.Row314JointInterior.b4608_1202] at hr
      fin_cases hr <;> dsimp only at hmod <;> norm_num at hmod <;> omega
  | b4608_2738Path =>
      simp only [CollatzConjecture.Row314JointInterior.b4608_2738] at hr
      fin_cases hr <;> dsimp only at hmod <;> norm_num at hmod <;> omega
  | b13824_178Path =>
      simp only [CollatzConjecture.Row314JointInterior.b13824_178] at hr
      fin_cases hr <;> dsimp only at hmod <;> norm_num at hmod <;> omega
  | b13824_10930Path =>
      simp only [CollatzConjecture.Row314JointInterior.b13824_10930] at hr
      fin_cases hr <;> dsimp only at hmod <;> norm_num at hmod <;> omega
  | b13824_12466Path =>
      simp only [CollatzConjecture.Row314JointInterior.b13824_12466] at hr
      fin_cases hr <;> dsimp only at hmod <;> norm_num at hmod <;> omega
  | b13824_11442Path =>
      simp only [CollatzConjecture.Row314JointInterior.b13824_11442] at hr
      fin_cases hr <;> dsimp only at hmod <;> norm_num at hmod <;> omega
  | b13824_12978Path =>
      simp only [CollatzConjecture.Row314JointInterior.b13824_12978] at hr
      fin_cases hr <;> dsimp only at hmod <;> norm_num at hmod <;> omega
  | b13824_4274Path =>
      simp only [CollatzConjecture.Row314JointInterior.b13824_4274] at hr
      fin_cases hr <;> dsimp only at hmod <;> norm_num at hmod <;> omega
  | b13824_8882Path =>
      simp only [CollatzConjecture.Row314JointInterior.b13824_8882] at hr
      fin_cases hr <;> dsimp only at hmod <;> norm_num at hmod <;> omega
  | b41472_18610Path =>
      simp only [CollatzConjecture.Row314JointInterior.b41472_18610] at hr
      fin_cases hr <;> dsimp only at hmod <;> norm_num at hmod <;> omega
  | b41472_9394Path =>
      simp only [CollatzConjecture.Row314JointInterior.b41472_9394] at hr
      fin_cases hr <;> dsimp only at hmod <;> norm_num at hmod <;> omega
  | b41472_23218Path =>
      simp only [CollatzConjecture.Row314JointInterior.b41472_23218] at hr
      fin_cases hr <;> dsimp only at hmod <;> norm_num at hmod <;> omega
  | b41472_37042Path =>
      simp only [CollatzConjecture.Row314JointInterior.b41472_37042] at hr
      fin_cases hr <;> dsimp only at hmod <;> norm_num at hmod <;> omega
  | b41472_1714Path =>
      simp only [CollatzConjecture.Row314JointInterior.b41472_1714] at hr
      fin_cases hr <;> dsimp only at hmod <;> norm_num at hmod <;> omega
  | b41472_15538Path =>
      simp only [CollatzConjecture.Row314JointInterior.b41472_15538] at hr
      fin_cases hr <;> dsimp only at hmod <;> norm_num at hmod <;> omega
  | b41472_17074Path =>
      simp only [CollatzConjecture.Row314JointInterior.b41472_17074] at hr
      fin_cases hr <;> dsimp only at hmod <;> norm_num at hmod <;> omega
  | b41472_7858Path =>
      simp only [CollatzConjecture.Row314JointInterior.b41472_7858] at hr
      fin_cases hr <;> dsimp only at hmod <;> norm_num at hmod <;> omega
  | b41472_21682Path =>
      simp only [CollatzConjecture.Row314JointInterior.b41472_21682] at hr
      fin_cases hr <;> dsimp only at hmod <;> norm_num at hmod <;> omega
  | b41472_35506Path =>
      simp only [CollatzConjecture.Row314JointInterior.b41472_35506] at hr
      fin_cases hr <;> dsimp only at hmod <;> norm_num at hmod <;> omega
  | b41472_28338Path =>
      simp only [CollatzConjecture.Row314JointInterior.b41472_28338] at hr
      fin_cases hr <;> dsimp only at hmod <;> norm_num at hmod <;> omega
  | b41472_16050Path =>
      simp only [CollatzConjecture.Row314JointInterior.b41472_16050] at hr
      fin_cases hr <;> dsimp only at hmod <;> norm_num at hmod <;> omega
  | b41472_29874Path =>
      simp only [CollatzConjecture.Row314JointInterior.b41472_29874] at hr
      fin_cases hr <;> dsimp only at hmod <;> norm_num at hmod <;> omega
  | b41472_6834Path =>
      simp only [CollatzConjecture.Row314JointInterior.b41472_6834] at hr
      fin_cases hr <;> dsimp only at hmod <;> norm_num at hmod <;> omega
  | b41472_3762Path =>
      simp only [CollatzConjecture.Row314JointInterior.b41472_3762] at hr
      fin_cases hr <;> dsimp only at hmod <;> norm_num at hmod <;> omega
  | b41472_17586Path =>
      simp only [CollatzConjecture.Row314JointInterior.b41472_17586] at hr
      fin_cases hr <;> dsimp only at hmod <;> norm_num at hmod <;> omega
  | b41472_22194Path =>
      simp only [CollatzConjecture.Row314JointInterior.b41472_22194] at hr
      fin_cases hr <;> dsimp only at hmod <;> norm_num at hmod <;> omega
  | b41472_13490Path =>
      simp only [CollatzConjecture.Row314JointInterior.b41472_13490] at hr
      fin_cases hr <;> dsimp only at hmod <;> norm_num at hmod <;> omega
  | b41472_41138Path =>
      simp only [CollatzConjecture.Row314JointInterior.b41472_41138] at hr
      fin_cases hr <;> dsimp only at hmod <;> norm_num at hmod <;> omega
  | b124416_46258Path =>
      simp only [CollatzConjecture.Row314JointInterior.b124416_46258] at hr
      fin_cases hr <;> dsimp only at hmod <;> norm_num at hmod <;> omega
  | b124416_73906Path =>
      simp only [CollatzConjecture.Row314JointInterior.b124416_73906] at hr
      fin_cases hr <;> dsimp only at hmod <;> norm_num at hmod <;> omega
  | b124416_115378Path =>
      simp only [CollatzConjecture.Row314JointInterior.b124416_115378] at hr
      fin_cases hr <;> dsimp only at hmod <;> norm_num at hmod <;> omega
  | b124416_6322Path =>
      simp only [CollatzConjecture.Row314JointInterior.b124416_6322] at hr
      fin_cases hr <;> dsimp only at hmod <;> norm_num at hmod <;> omega
  | b124416_89266Path =>
      simp only [CollatzConjecture.Row314JointInterior.b124416_89266] at hr
      fin_cases hr <;> dsimp only at hmod <;> norm_num at hmod <;> omega
  | b124416_20146Path =>
      simp only [CollatzConjecture.Row314JointInterior.b124416_20146] at hr
      fin_cases hr <;> dsimp only at hmod <;> norm_num at hmod <;> omega
  | b124416_103090Path =>
      simp only [CollatzConjecture.Row314JointInterior.b124416_103090] at hr
      fin_cases hr <;> dsimp only at hmod <;> norm_num at hmod <;> omega
  | b124416_33970Path =>
      simp only [CollatzConjecture.Row314JointInterior.b124416_33970] at hr
      fin_cases hr <;> dsimp only at hmod <;> norm_num at hmod <;> omega
  | b124416_44722Path =>
      simp only [CollatzConjecture.Row314JointInterior.b124416_44722] at hr
      fin_cases hr <;> dsimp only at hmod <;> norm_num at hmod <;> omega
  | b124416_86194Path =>
      simp only [CollatzConjecture.Row314JointInterior.b124416_86194] at hr
      fin_cases hr <;> dsimp only at hmod <;> norm_num at hmod <;> omega
  | b124416_113842Path =>
      simp only [CollatzConjecture.Row314JointInterior.b124416_113842] at hr
      fin_cases hr <;> dsimp only at hmod <;> norm_num at hmod <;> omega
  | b124416_42162Path =>
      simp only [CollatzConjecture.Row314JointInterior.b124416_42162] at hr
      fin_cases hr <;> dsimp only at hmod <;> norm_num at hmod <;> omega
  | b124416_60594Path =>
      simp only [CollatzConjecture.Row314JointInterior.b124416_60594] at hr
      fin_cases hr <;> dsimp only at hmod <;> norm_num at hmod <;> omega
  | b124416_32946Path =>
      simp only [CollatzConjecture.Row314JointInterior.b124416_32946] at hr
      fin_cases hr <;> dsimp only at hmod <;> norm_num at hmod <;> omega
  | b124416_9906Path =>
      simp only [CollatzConjecture.Row314JointInterior.b124416_9906] at hr
      fin_cases hr <;> dsimp only at hmod <;> norm_num at hmod <;> omega
  | b124416_51378Path =>
      simp only [CollatzConjecture.Row314JointInterior.b124416_51378] at hr
      fin_cases hr <;> dsimp only at hmod <;> norm_num at hmod <;> omega
  | b124416_23730Path =>
      simp only [CollatzConjecture.Row314JointInterior.b124416_23730] at hr
      fin_cases hr <;> dsimp only at hmod <;> norm_num at hmod <;> omega
  | b124416_65202Path =>
      simp only [CollatzConjecture.Row314JointInterior.b124416_65202] at hr
      fin_cases hr <;> dsimp only at hmod <;> norm_num at hmod <;> omega
  | b124416_106674Path =>
      simp only [CollatzConjecture.Row314JointInterior.b124416_106674] at hr
      fin_cases hr <;> dsimp only at hmod <;> norm_num at hmod <;> omega
  | b124416_37554Path =>
      simp only [CollatzConjecture.Row314JointInterior.b124416_37554] at hr
      fin_cases hr <;> dsimp only at hmod <;> norm_num at hmod <;> omega
  | b124416_79026Path =>
      simp only [CollatzConjecture.Row314JointInterior.b124416_79026] at hr
      fin_cases hr <;> dsimp only at hmod <;> norm_num at hmod <;> omega
  | b124416_20658Path =>
      simp only [CollatzConjecture.Row314JointInterior.b124416_20658] at hr
      fin_cases hr <;> dsimp only at hmod <;> norm_num at hmod <;> omega
  | b124416_103602Path =>
      simp only [CollatzConjecture.Row314JointInterior.b124416_103602] at hr
      fin_cases hr <;> dsimp only at hmod <;> norm_num at hmod <;> omega
  | b124416_75954Path =>
      simp only [CollatzConjecture.Row314JointInterior.b124416_75954] at hr
      fin_cases hr <;> dsimp only at hmod <;> norm_num at hmod <;> omega
  | b124416_31410Path =>
      simp only [CollatzConjecture.Row314JointInterior.b124416_31410] at hr
      fin_cases hr <;> dsimp only at hmod <;> norm_num at hmod <;> omega
  | b124416_114354Path =>
      simp only [CollatzConjecture.Row314JointInterior.b124416_114354] at hr
      fin_cases hr <;> dsimp only at hmod <;> norm_num at hmod <;> omega
  | b124416_8370Path =>
      simp only [CollatzConjecture.Row314JointInterior.b124416_8370] at hr
      fin_cases hr <;> dsimp only at hmod <;> norm_num at hmod <;> omega
  | b124416_49842Path =>
      simp only [CollatzConjecture.Row314JointInterior.b124416_49842] at hr
      fin_cases hr <;> dsimp only at hmod <;> norm_num at hmod <;> omega
  | b124416_77490Path =>
      simp only [CollatzConjecture.Row314JointInterior.b124416_77490] at hr
      fin_cases hr <;> dsimp only at hmod <;> norm_num at hmod <;> omega
  | b124416_27314Path =>
      simp only [CollatzConjecture.Row314JointInterior.b124416_27314] at hr
      fin_cases hr <;> dsimp only at hmod <;> norm_num at hmod <;> omega
  | b41472_100Path =>
      simp only [CollatzConjecture.Row314JointInterior.b41472_100] at hr
      fin_cases hr <;> dsimp only at hmod <;> norm_num at hmod <;> omega
  | b41472_9316Path =>
      simp only [CollatzConjecture.Row314JointInterior.b41472_9316] at hr
      fin_cases hr <;> dsimp only at hmod <;> norm_num at hmod <;> omega
  | b41472_23140Path =>
      simp only [CollatzConjecture.Row314JointInterior.b41472_23140] at hr
      fin_cases hr <;> dsimp only at hmod <;> norm_num at hmod <;> omega
  | b41472_2404Path =>
      simp only [CollatzConjecture.Row314JointInterior.b41472_2404] at hr
      fin_cases hr <;> dsimp only at hmod <;> norm_num at hmod <;> omega
  | b41472_30052Path =>
      simp only [CollatzConjecture.Row314JointInterior.b41472_30052] at hr
      fin_cases hr <;> dsimp only at hmod <;> norm_num at hmod <;> omega
  | b41472_34660Path =>
      simp only [CollatzConjecture.Row314JointInterior.b41472_34660] at hr
      fin_cases hr <;> dsimp only at hmod <;> norm_num at hmod <;> omega
  | b41472_19684Path =>
      simp only [CollatzConjecture.Row314JointInterior.b41472_19684] at hr
      fin_cases hr <;> dsimp only at hmod <;> norm_num at hmod <;> omega
  | b41472_33508Path =>
      simp only [CollatzConjecture.Row314JointInterior.b41472_33508] at hr
      fin_cases hr <;> dsimp only at hmod <;> norm_num at hmod <;> omega
  | b41472_10468Path =>
      simp only [CollatzConjecture.Row314JointInterior.b41472_10468] at hr
      fin_cases hr <;> dsimp only at hmod <;> norm_num at hmod <;> omega
  | b41472_31204Path =>
      simp only [CollatzConjecture.Row314JointInterior.b41472_31204] at hr
      fin_cases hr <;> dsimp only at hmod <;> norm_num at hmod <;> omega
  | b41472_12772Path =>
      simp only [CollatzConjecture.Row314JointInterior.b41472_12772] at hr
      fin_cases hr <;> dsimp only at hmod <;> norm_num at hmod <;> omega
  | b41472_26596Path =>
      simp only [CollatzConjecture.Row314JointInterior.b41472_26596] at hr
      fin_cases hr <;> dsimp only at hmod <;> norm_num at hmod <;> omega
  | b41472_40420Path =>
      simp only [CollatzConjecture.Row314JointInterior.b41472_40420] at hr
      fin_cases hr <;> dsimp only at hmod <;> norm_num at hmod <;> omega

theorem not_direct_2 (z : ℕ) :
    ¬ CollatzConjecture.Row314DirectSupport.Donors (126806761930752 * z + 81554664379186) := by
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

theorem not_virtual_2 (z : ℕ) :
    ¬ CollatzConjecture.Row314VirtualLocalRays.Donors (126806761930752 * z + 81554664379186) := by
  intro h
  obtain ⟨gs, a, d, hused, g, hg, t, hb⟩ := h
  cases hused with
  | u23748 =>
      simp only [CollatzConjecture.Row314JointCheap.book729_212] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | u70404 =>
      simp only [CollatzConjecture.Row314JointCheap.book729_131] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | u74724 =>
      simp only [CollatzConjecture.Row314JointCheap.book729_218] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | u96324 =>
      simp only [CollatzConjecture.Row314JointCheap.book729_653] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | u98916 =>
      simp only [CollatzConjecture.Row314JointCheap.book729_653] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | u101508 =>
      simp only [CollatzConjecture.Row314JointCheap.book729_131] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega
  | u109284 =>
      simp only [CollatzConjecture.Row314JointCheap.book729_185] at hg
      fin_cases hg <;> simp only [CollatzConjecture.ThreeHeightSixGateCertificates.value] at hb <;> omega

theorem not_lowdonors_2 (z : ℕ) :
    ¬ CollatzConjecture.Row314LocalizedFootprints.LowDonors (126806761930752 * z + 81554664379186) := by
  intro h
  simp only [CollatzConjecture.Row314LocalizedFootprints.LowDonors] at h
  rcases h with h | h | h | h
  · exact not_called_2 z h
  · exact not_interior_2 z h
  · exact not_direct_2 z h
  · exact not_virtual_2 z h

theorem not_floor_2 (z : ℕ) :
    ¬ CollatzConjecture.Row314StratifiedPrice.Floor
      CollatzConjecture.Row314LocalizedFootprints.LowDonors (126806761930752 * z + 81554664379186) := by
  intro h
  simp only [CollatzConjecture.Row314StratifiedPrice.Floor,
    CollatzConjecture.Row314StratifiedPrice.Image] at h
  rcases h with hLD | ⟨t, hb, -⟩ | ⟨t, hb, -⟩
  · exact not_lowdonors_2 z hLD
  · simp only [CollatzConjecture.Row314StratifiedPrice.parent,
      CollatzConjecture.Row314JointPrice.parent] at hb
    omega
  · simp only [CollatzConjecture.Row314StratifiedPrice.parent,
      CollatzConjecture.Row314JointPrice.parent] at hb
    omega

theorem keep_2 (z : ℕ) :
    CollatzConjecture.Row314StratifiedPrice.Keep
      CollatzConjecture.Row314LocalizedFootprints.LowDonors
      CollatzConjecture.Row314TwoFamilyIndependentFootprints.Donors (126806761930752 * z + 81554664379186) := by
  unfold CollatzConjecture.Row314StratifiedPrice.Keep
    CollatzConjecture.Row314JointPrice.Keep CollatzConjecture.Row314JointPrice.Base
  exact Or.inl (Or.inl (foot_B2 z))

theorem live_B2 (z : ℕ) : CollatzConjecture.ThreeRow224Price.Live (126806761930752 * z + 81554664379186) := by
  refine ⟨?_, Or.inr (by omega)⟩
  unfold CollatzConjecture.ThreeLowPairRank.Open
  refine Or.inr (Or.inr ⟨283175917983 + 440301256704 * z, by omega, ?_⟩)
  push_neg
  refine ⟨by omega, by omega, ?_⟩
  intro g w h1 h2
  have hdvd : (2 : ℕ) ^ 22 ∣ 3 * (126806761930752 * z + 81554664379186) - 278 := by
    have h22 : (2 : ℕ) ^ 22 ∣ 4 ^ (g + 11) := by
      have he : (4 : ℕ) ^ (g + 11) = 2 ^ (2 * (g + 11)) := by
        show ((2 : ℕ) ^ 2) ^ (g + 11) = 2 ^ (2 * (g + 11))
        rw [← pow_mul]
      rw [he]
      exact pow_dvd_pow 2 (by omega)
    obtain ⟨w', hw'⟩ := h22
    refine ⟨w * w', ?_⟩
    have hsub : 3 * (126806761930752 * z + 81554664379186) - 278 = 4 ^ (g + 11) * w := by omega
    rw [hsub, hw']
    ring
  omega


theorem live_D2 (z : ℕ) : CollatzConjecture.ThreeRow224Price.Live (106993205379072 * z + 68811748070194) := by
  refine ⟨?_, Or.inr (by omega)⟩
  unfold CollatzConjecture.ThreeLowPairRank.Open
  refine Or.inr (Or.inr ⟨238929680799 + 371504185344 * z, by omega, ?_⟩)
  push_neg
  refine ⟨by omega, by omega, ?_⟩
  intro g w h1 h2
  have hdvd : (2 : ℕ) ^ 22 ∣ 3 * (106993205379072 * z + 68811748070194) - 278 := by
    have h22 : (2 : ℕ) ^ 22 ∣ 4 ^ (g + 11) := by
      have he : (4 : ℕ) ^ (g + 11) = 2 ^ (2 * (g + 11)) := by
        show ((2 : ℕ) ^ 2) ^ (g + 11) = 2 ^ (2 * (g + 11))
        rw [← pow_mul]
      rw [he]
      exact pow_dvd_pow 2 (by omega)
    obtain ⟨w', hw'⟩ := h22
    refine ⟨w * w', ?_⟩
    have hsub : 3 * (106993205379072 * z + 68811748070194) - 278 = 4 ^ (g + 11) * w := by omega
    rw [hsub, hw']
    ring
  omega


theorem fee_B_2 (z : ℕ) :
    CollatzConjecture.Row314TwoFamilyIndependentPointed.fee (126806761930752 * z + 81554664379186) = 2 ^ 65 := by
  have hmiddle : CollatzConjecture.Row314StratifiedPrice.Middle (126806761930752 * z + 81554664379186) := by
    unfold CollatzConjecture.Row314StratifiedPrice.Middle
    exact Or.inl (foot_B2 z)
  simp only [CollatzConjecture.Row314TwoFamilyIndependentPointed.fee]
  rw [CollatzConjecture.Row314TwoFamilyPrice.off_six _ (by omega),
    CollatzConjecture.Row314FlexiblePrice.at_not_one _ (by omega)]
  unfold CollatzConjecture.Row314StratifiedPrice.price
  rw [if_pos ⟨by omega, not_raised_B2 z⟩,
    if_neg (not_not_intro (keep_2 z)), if_neg (not_floor_2 z), if_pos hmiddle]
  rfl

theorem fee_D_le_2 (z : ℕ) :
    CollatzConjecture.Row314TwoFamilyIndependentPointed.fee (106993205379072 * z + 68811748070194) ≤ 2 ^ 65 := by
  simp only [CollatzConjecture.Row314TwoFamilyIndependentPointed.fee]
  rw [CollatzConjecture.Row314TwoFamilyPrice.off_six _ (by omega),
    CollatzConjecture.Row314FlexiblePrice.at_not_one _ (by omega)]
  exact CollatzConjecture.Row314StratifiedPrice.of_foot _ (by omega)
    (not_raised_D2 z) (foot_D2 z)

theorem stock_lt_2 (z : ℕ) :
    CollatzConjecture.Row314CostedPointed.oldWeight
        CollatzConjecture.Row314FootRank.high
        CollatzConjecture.Row314TwoFamilyIndependentPointed.fee (106993205379072 * z + 68811748070194) <
      CollatzConjecture.Row314CostedPointed.oldWeight
        CollatzConjecture.Row314FootRank.high
        CollatzConjecture.Row314TwoFamilyIndependentPointed.fee (126806761930752 * z + 81554664379186) := by
  simp only [CollatzConjecture.Row314CostedPointed.oldWeight,
    CollatzConjecture.Row314TariffBottom.weight]
  rw [CollatzConjecture.ThreeRow314Price.at_open314 (live_D2 z) (by omega),
    CollatzConjecture.ThreeRow314Price.at_open314 (live_B2 z) (by omega)]
  have h1 : CollatzConjecture.Row314TwoFamilyIndependentPointed.fee (106993205379072 * z + 68811748070194) * (106993205379072 * z + 68811748070194)
      ≤ 2 ^ 65 * (106993205379072 * z + 68811748070194) := Nat.mul_le_mul_right _ (fee_D_le_2 z)
  have h3 : (2 : ℕ) ^ 65 * (106993205379072 * z + 68811748070194) < 2 ^ 65 * (126806761930752 * z + 81554664379186) :=
    Nat.mul_lt_mul_of_pos_left (by omega) (by decide)
  have hfee : (2 : ℕ) ^ 65 * (126806761930752 * z + 81554664379186)
      = CollatzConjecture.Row314TwoFamilyIndependentPointed.fee (126806761930752 * z + 81554664379186) * (126806761930752 * z + 81554664379186) :=
    (congrArg (· * (126806761930752 * z + 81554664379186)) (fee_B_2 z)).symm
  calc CollatzConjecture.Row314TwoFamilyIndependentPointed.fee (106993205379072 * z + 68811748070194) * (106993205379072 * z + 68811748070194)
      ≤ 2 ^ 65 * (106993205379072 * z + 68811748070194) := h1
    _ < 2 ^ 65 * (126806761930752 * z + 81554664379186) := h3
    _ = CollatzConjecture.Row314TwoFamilyIndependentPointed.fee (126806761930752 * z + 81554664379186) * (126806761930752 * z + 81554664379186) := hfee

theorem paid_row_2 (z : ℕ) :
    CollatzConjecture.Row314CommonRank.Paid
      (CollatzConjecture.Row314CostedPointed.oldWeight
        CollatzConjecture.Row314FootRank.high
        CollatzConjecture.Row314TwoFamilyIndependentPointed.fee)
      (((126806761930752 * z + 81554664379186) - 82) / 288) := by
  have hparent : CollatzConjecture.Row314CommonRank.parent (((126806761930752 * z + 81554664379186) - 82) / 288)
      = (126806761930752 * z + 81554664379186) := by
    simp only [CollatzConjecture.Row314CommonRank.parent]
    omega
  refine Or.inr (Or.inr (Or.inl ⟨(106993205379072 * z + 68811748070194), by omega, by omega, ?_, ?_, ?_⟩))
  · rw [hparent]
    exact stock_lt_2 z
  · rw [hparent]
    exact ⟨31, 26, by rw [armB2_lo z, armD2_lo z]⟩
  · rw [hparent,
      show 9 * (126806761930752 * z + 81554664379186) - 1 = 1141260857376768 * z + 733991979412673 from by omega,
      show 9 * (106993205379072 * z + 68811748070194) - 1 = 962938848411648 * z + 619305732631745 from by omega]
    exact ⟨31, 26, by rw [armB2_up z, armD2_up z]⟩

end SparseMiddleDonorPaid
