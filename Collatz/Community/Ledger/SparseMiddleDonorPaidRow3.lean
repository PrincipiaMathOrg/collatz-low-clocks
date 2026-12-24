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

theorem armB3_lo (z : ℕ) : CollatzConjecture.shortcutStep^[32] (253613523861504 * z + 176659735827250) = 282429536481 * z + 196732124318 := by
  have T0 : ∀ z : ℕ, CollatzConjecture.shortcutStep (253613523861504 * z + 176659735827250) = 126806761930752 * z + 88329867913625 := by
    intro z
    have hev : Even (253613523861504 * z + 176659735827250) := by
      have hm : (253613523861504 * z + 176659735827250) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 253613523861504 * z + 176659735827250 = 2 * (126806761930752 * z + 88329867913625) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T1 : ∀ z : ℕ, CollatzConjecture.shortcutStep (126806761930752 * z + 88329867913625) = 190210142896128 * z + 132494801870438 := by
    intro z
    have hodd : Odd (126806761930752 * z + 88329867913625) := by
      have hm : (126806761930752 * z + 88329867913625) % 2 = 1 := by omega
      exact Nat.odd_iff.mpr hm
    have hne : ¬ Even (126806761930752 * z + 88329867913625) := by
      rintro ⟨r, hr⟩
      obtain ⟨k, hk⟩ := hodd
      omega
    unfold CollatzConjecture.shortcutStep
    rw [if_neg hne, show 3 * (126806761930752 * z + 88329867913625) + 1 = 2 * (190210142896128 * z + 132494801870438) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T2 : ∀ z : ℕ, CollatzConjecture.shortcutStep (190210142896128 * z + 132494801870438) = 95105071448064 * z + 66247400935219 := by
    intro z
    have hev : Even (190210142896128 * z + 132494801870438) := by
      have hm : (190210142896128 * z + 132494801870438) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 190210142896128 * z + 132494801870438 = 2 * (95105071448064 * z + 66247400935219) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T3 : ∀ z : ℕ, CollatzConjecture.shortcutStep (95105071448064 * z + 66247400935219) = 142657607172096 * z + 99371101402829 := by
    intro z
    have hodd : Odd (95105071448064 * z + 66247400935219) := by
      have hm : (95105071448064 * z + 66247400935219) % 2 = 1 := by omega
      exact Nat.odd_iff.mpr hm
    have hne : ¬ Even (95105071448064 * z + 66247400935219) := by
      rintro ⟨r, hr⟩
      obtain ⟨k, hk⟩ := hodd
      omega
    unfold CollatzConjecture.shortcutStep
    rw [if_neg hne, show 3 * (95105071448064 * z + 66247400935219) + 1 = 2 * (142657607172096 * z + 99371101402829) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T4 : ∀ z : ℕ, CollatzConjecture.shortcutStep (142657607172096 * z + 99371101402829) = 213986410758144 * z + 149056652104244 := by
    intro z
    have hodd : Odd (142657607172096 * z + 99371101402829) := by
      have hm : (142657607172096 * z + 99371101402829) % 2 = 1 := by omega
      exact Nat.odd_iff.mpr hm
    have hne : ¬ Even (142657607172096 * z + 99371101402829) := by
      rintro ⟨r, hr⟩
      obtain ⟨k, hk⟩ := hodd
      omega
    unfold CollatzConjecture.shortcutStep
    rw [if_neg hne, show 3 * (142657607172096 * z + 99371101402829) + 1 = 2 * (213986410758144 * z + 149056652104244) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T5 : ∀ z : ℕ, CollatzConjecture.shortcutStep (213986410758144 * z + 149056652104244) = 106993205379072 * z + 74528326052122 := by
    intro z
    have hev : Even (213986410758144 * z + 149056652104244) := by
      have hm : (213986410758144 * z + 149056652104244) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 213986410758144 * z + 149056652104244 = 2 * (106993205379072 * z + 74528326052122) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T6 : ∀ z : ℕ, CollatzConjecture.shortcutStep (106993205379072 * z + 74528326052122) = 53496602689536 * z + 37264163026061 := by
    intro z
    have hev : Even (106993205379072 * z + 74528326052122) := by
      have hm : (106993205379072 * z + 74528326052122) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 106993205379072 * z + 74528326052122 = 2 * (53496602689536 * z + 37264163026061) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T7 : ∀ z : ℕ, CollatzConjecture.shortcutStep (53496602689536 * z + 37264163026061) = 80244904034304 * z + 55896244539092 := by
    intro z
    have hodd : Odd (53496602689536 * z + 37264163026061) := by
      have hm : (53496602689536 * z + 37264163026061) % 2 = 1 := by omega
      exact Nat.odd_iff.mpr hm
    have hne : ¬ Even (53496602689536 * z + 37264163026061) := by
      rintro ⟨r, hr⟩
      obtain ⟨k, hk⟩ := hodd
      omega
    unfold CollatzConjecture.shortcutStep
    rw [if_neg hne, show 3 * (53496602689536 * z + 37264163026061) + 1 = 2 * (80244904034304 * z + 55896244539092) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T8 : ∀ z : ℕ, CollatzConjecture.shortcutStep (80244904034304 * z + 55896244539092) = 40122452017152 * z + 27948122269546 := by
    intro z
    have hev : Even (80244904034304 * z + 55896244539092) := by
      have hm : (80244904034304 * z + 55896244539092) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 80244904034304 * z + 55896244539092 = 2 * (40122452017152 * z + 27948122269546) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T9 : ∀ z : ℕ, CollatzConjecture.shortcutStep (40122452017152 * z + 27948122269546) = 20061226008576 * z + 13974061134773 := by
    intro z
    have hev : Even (40122452017152 * z + 27948122269546) := by
      have hm : (40122452017152 * z + 27948122269546) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 40122452017152 * z + 27948122269546 = 2 * (20061226008576 * z + 13974061134773) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T10 : ∀ z : ℕ, CollatzConjecture.shortcutStep (20061226008576 * z + 13974061134773) = 30091839012864 * z + 20961091702160 := by
    intro z
    have hodd : Odd (20061226008576 * z + 13974061134773) := by
      have hm : (20061226008576 * z + 13974061134773) % 2 = 1 := by omega
      exact Nat.odd_iff.mpr hm
    have hne : ¬ Even (20061226008576 * z + 13974061134773) := by
      rintro ⟨r, hr⟩
      obtain ⟨k, hk⟩ := hodd
      omega
    unfold CollatzConjecture.shortcutStep
    rw [if_neg hne, show 3 * (20061226008576 * z + 13974061134773) + 1 = 2 * (30091839012864 * z + 20961091702160) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T11 : ∀ z : ℕ, CollatzConjecture.shortcutStep (30091839012864 * z + 20961091702160) = 15045919506432 * z + 10480545851080 := by
    intro z
    have hev : Even (30091839012864 * z + 20961091702160) := by
      have hm : (30091839012864 * z + 20961091702160) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 30091839012864 * z + 20961091702160 = 2 * (15045919506432 * z + 10480545851080) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T12 : ∀ z : ℕ, CollatzConjecture.shortcutStep (15045919506432 * z + 10480545851080) = 7522959753216 * z + 5240272925540 := by
    intro z
    have hev : Even (15045919506432 * z + 10480545851080) := by
      have hm : (15045919506432 * z + 10480545851080) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 15045919506432 * z + 10480545851080 = 2 * (7522959753216 * z + 5240272925540) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T13 : ∀ z : ℕ, CollatzConjecture.shortcutStep (7522959753216 * z + 5240272925540) = 3761479876608 * z + 2620136462770 := by
    intro z
    have hev : Even (7522959753216 * z + 5240272925540) := by
      have hm : (7522959753216 * z + 5240272925540) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 7522959753216 * z + 5240272925540 = 2 * (3761479876608 * z + 2620136462770) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T14 : ∀ z : ℕ, CollatzConjecture.shortcutStep (3761479876608 * z + 2620136462770) = 1880739938304 * z + 1310068231385 := by
    intro z
    have hev : Even (3761479876608 * z + 2620136462770) := by
      have hm : (3761479876608 * z + 2620136462770) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 3761479876608 * z + 2620136462770 = 2 * (1880739938304 * z + 1310068231385) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T15 : ∀ z : ℕ, CollatzConjecture.shortcutStep (1880739938304 * z + 1310068231385) = 2821109907456 * z + 1965102347078 := by
    intro z
    have hodd : Odd (1880739938304 * z + 1310068231385) := by
      have hm : (1880739938304 * z + 1310068231385) % 2 = 1 := by omega
      exact Nat.odd_iff.mpr hm
    have hne : ¬ Even (1880739938304 * z + 1310068231385) := by
      rintro ⟨r, hr⟩
      obtain ⟨k, hk⟩ := hodd
      omega
    unfold CollatzConjecture.shortcutStep
    rw [if_neg hne, show 3 * (1880739938304 * z + 1310068231385) + 1 = 2 * (2821109907456 * z + 1965102347078) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T16 : ∀ z : ℕ, CollatzConjecture.shortcutStep (2821109907456 * z + 1965102347078) = 1410554953728 * z + 982551173539 := by
    intro z
    have hev : Even (2821109907456 * z + 1965102347078) := by
      have hm : (2821109907456 * z + 1965102347078) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 2821109907456 * z + 1965102347078 = 2 * (1410554953728 * z + 982551173539) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T17 : ∀ z : ℕ, CollatzConjecture.shortcutStep (1410554953728 * z + 982551173539) = 2115832430592 * z + 1473826760309 := by
    intro z
    have hodd : Odd (1410554953728 * z + 982551173539) := by
      have hm : (1410554953728 * z + 982551173539) % 2 = 1 := by omega
      exact Nat.odd_iff.mpr hm
    have hne : ¬ Even (1410554953728 * z + 982551173539) := by
      rintro ⟨r, hr⟩
      obtain ⟨k, hk⟩ := hodd
      omega
    unfold CollatzConjecture.shortcutStep
    rw [if_neg hne, show 3 * (1410554953728 * z + 982551173539) + 1 = 2 * (2115832430592 * z + 1473826760309) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T18 : ∀ z : ℕ, CollatzConjecture.shortcutStep (2115832430592 * z + 1473826760309) = 3173748645888 * z + 2210740140464 := by
    intro z
    have hodd : Odd (2115832430592 * z + 1473826760309) := by
      have hm : (2115832430592 * z + 1473826760309) % 2 = 1 := by omega
      exact Nat.odd_iff.mpr hm
    have hne : ¬ Even (2115832430592 * z + 1473826760309) := by
      rintro ⟨r, hr⟩
      obtain ⟨k, hk⟩ := hodd
      omega
    unfold CollatzConjecture.shortcutStep
    rw [if_neg hne, show 3 * (2115832430592 * z + 1473826760309) + 1 = 2 * (3173748645888 * z + 2210740140464) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T19 : ∀ z : ℕ, CollatzConjecture.shortcutStep (3173748645888 * z + 2210740140464) = 1586874322944 * z + 1105370070232 := by
    intro z
    have hev : Even (3173748645888 * z + 2210740140464) := by
      have hm : (3173748645888 * z + 2210740140464) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 3173748645888 * z + 2210740140464 = 2 * (1586874322944 * z + 1105370070232) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T20 : ∀ z : ℕ, CollatzConjecture.shortcutStep (1586874322944 * z + 1105370070232) = 793437161472 * z + 552685035116 := by
    intro z
    have hev : Even (1586874322944 * z + 1105370070232) := by
      have hm : (1586874322944 * z + 1105370070232) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 1586874322944 * z + 1105370070232 = 2 * (793437161472 * z + 552685035116) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T21 : ∀ z : ℕ, CollatzConjecture.shortcutStep (793437161472 * z + 552685035116) = 396718580736 * z + 276342517558 := by
    intro z
    have hev : Even (793437161472 * z + 552685035116) := by
      have hm : (793437161472 * z + 552685035116) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 793437161472 * z + 552685035116 = 2 * (396718580736 * z + 276342517558) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T22 : ∀ z : ℕ, CollatzConjecture.shortcutStep (396718580736 * z + 276342517558) = 198359290368 * z + 138171258779 := by
    intro z
    have hev : Even (396718580736 * z + 276342517558) := by
      have hm : (396718580736 * z + 276342517558) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 396718580736 * z + 276342517558 = 2 * (198359290368 * z + 138171258779) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T23 : ∀ z : ℕ, CollatzConjecture.shortcutStep (198359290368 * z + 138171258779) = 297538935552 * z + 207256888169 := by
    intro z
    have hodd : Odd (198359290368 * z + 138171258779) := by
      have hm : (198359290368 * z + 138171258779) % 2 = 1 := by omega
      exact Nat.odd_iff.mpr hm
    have hne : ¬ Even (198359290368 * z + 138171258779) := by
      rintro ⟨r, hr⟩
      obtain ⟨k, hk⟩ := hodd
      omega
    unfold CollatzConjecture.shortcutStep
    rw [if_neg hne, show 3 * (198359290368 * z + 138171258779) + 1 = 2 * (297538935552 * z + 207256888169) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T24 : ∀ z : ℕ, CollatzConjecture.shortcutStep (297538935552 * z + 207256888169) = 446308403328 * z + 310885332254 := by
    intro z
    have hodd : Odd (297538935552 * z + 207256888169) := by
      have hm : (297538935552 * z + 207256888169) % 2 = 1 := by omega
      exact Nat.odd_iff.mpr hm
    have hne : ¬ Even (297538935552 * z + 207256888169) := by
      rintro ⟨r, hr⟩
      obtain ⟨k, hk⟩ := hodd
      omega
    unfold CollatzConjecture.shortcutStep
    rw [if_neg hne, show 3 * (297538935552 * z + 207256888169) + 1 = 2 * (446308403328 * z + 310885332254) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T25 : ∀ z : ℕ, CollatzConjecture.shortcutStep (446308403328 * z + 310885332254) = 223154201664 * z + 155442666127 := by
    intro z
    have hev : Even (446308403328 * z + 310885332254) := by
      have hm : (446308403328 * z + 310885332254) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 446308403328 * z + 310885332254 = 2 * (223154201664 * z + 155442666127) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T26 : ∀ z : ℕ, CollatzConjecture.shortcutStep (223154201664 * z + 155442666127) = 334731302496 * z + 233163999191 := by
    intro z
    have hodd : Odd (223154201664 * z + 155442666127) := by
      have hm : (223154201664 * z + 155442666127) % 2 = 1 := by omega
      exact Nat.odd_iff.mpr hm
    have hne : ¬ Even (223154201664 * z + 155442666127) := by
      rintro ⟨r, hr⟩
      obtain ⟨k, hk⟩ := hodd
      omega
    unfold CollatzConjecture.shortcutStep
    rw [if_neg hne, show 3 * (223154201664 * z + 155442666127) + 1 = 2 * (334731302496 * z + 233163999191) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T27 : ∀ z : ℕ, CollatzConjecture.shortcutStep (334731302496 * z + 233163999191) = 502096953744 * z + 349745998787 := by
    intro z
    have hodd : Odd (334731302496 * z + 233163999191) := by
      have hm : (334731302496 * z + 233163999191) % 2 = 1 := by omega
      exact Nat.odd_iff.mpr hm
    have hne : ¬ Even (334731302496 * z + 233163999191) := by
      rintro ⟨r, hr⟩
      obtain ⟨k, hk⟩ := hodd
      omega
    unfold CollatzConjecture.shortcutStep
    rw [if_neg hne, show 3 * (334731302496 * z + 233163999191) + 1 = 2 * (502096953744 * z + 349745998787) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T28 : ∀ z : ℕ, CollatzConjecture.shortcutStep (502096953744 * z + 349745998787) = 753145430616 * z + 524618998181 := by
    intro z
    have hodd : Odd (502096953744 * z + 349745998787) := by
      have hm : (502096953744 * z + 349745998787) % 2 = 1 := by omega
      exact Nat.odd_iff.mpr hm
    have hne : ¬ Even (502096953744 * z + 349745998787) := by
      rintro ⟨r, hr⟩
      obtain ⟨k, hk⟩ := hodd
      omega
    unfold CollatzConjecture.shortcutStep
    rw [if_neg hne, show 3 * (502096953744 * z + 349745998787) + 1 = 2 * (753145430616 * z + 524618998181) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T29 : ∀ z : ℕ, CollatzConjecture.shortcutStep (753145430616 * z + 524618998181) = 1129718145924 * z + 786928497272 := by
    intro z
    have hodd : Odd (753145430616 * z + 524618998181) := by
      have hm : (753145430616 * z + 524618998181) % 2 = 1 := by omega
      exact Nat.odd_iff.mpr hm
    have hne : ¬ Even (753145430616 * z + 524618998181) := by
      rintro ⟨r, hr⟩
      obtain ⟨k, hk⟩ := hodd
      omega
    unfold CollatzConjecture.shortcutStep
    rw [if_neg hne, show 3 * (753145430616 * z + 524618998181) + 1 = 2 * (1129718145924 * z + 786928497272) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T30 : ∀ z : ℕ, CollatzConjecture.shortcutStep (1129718145924 * z + 786928497272) = 564859072962 * z + 393464248636 := by
    intro z
    have hev : Even (1129718145924 * z + 786928497272) := by
      have hm : (1129718145924 * z + 786928497272) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 1129718145924 * z + 786928497272 = 2 * (564859072962 * z + 393464248636) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T31 : ∀ z : ℕ, CollatzConjecture.shortcutStep (564859072962 * z + 393464248636) = 282429536481 * z + 196732124318 := by
    intro z
    have hev : Even (564859072962 * z + 393464248636) := by
      have hm : (564859072962 * z + 393464248636) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 564859072962 * z + 393464248636 = 2 * (282429536481 * z + 196732124318) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  rw [show (32:ℕ) = 31+1 from rfl, Function.iterate_succ_apply, T0, show (31:ℕ) = 30+1 from rfl, Function.iterate_succ_apply, T1, show (30:ℕ) = 29+1 from rfl, Function.iterate_succ_apply, T2, show (29:ℕ) = 28+1 from rfl, Function.iterate_succ_apply, T3, show (28:ℕ) = 27+1 from rfl, Function.iterate_succ_apply, T4, show (27:ℕ) = 26+1 from rfl, Function.iterate_succ_apply, T5, show (26:ℕ) = 25+1 from rfl, Function.iterate_succ_apply, T6, show (25:ℕ) = 24+1 from rfl, Function.iterate_succ_apply, T7, show (24:ℕ) = 23+1 from rfl, Function.iterate_succ_apply, T8, show (23:ℕ) = 22+1 from rfl, Function.iterate_succ_apply, T9, show (22:ℕ) = 21+1 from rfl, Function.iterate_succ_apply, T10, show (21:ℕ) = 20+1 from rfl, Function.iterate_succ_apply, T11, show (20:ℕ) = 19+1 from rfl, Function.iterate_succ_apply, T12, show (19:ℕ) = 18+1 from rfl, Function.iterate_succ_apply, T13, show (18:ℕ) = 17+1 from rfl, Function.iterate_succ_apply, T14, show (17:ℕ) = 16+1 from rfl, Function.iterate_succ_apply, T15, show (16:ℕ) = 15+1 from rfl, Function.iterate_succ_apply, T16, show (15:ℕ) = 14+1 from rfl, Function.iterate_succ_apply, T17, show (14:ℕ) = 13+1 from rfl, Function.iterate_succ_apply, T18, show (13:ℕ) = 12+1 from rfl, Function.iterate_succ_apply, T19, show (12:ℕ) = 11+1 from rfl, Function.iterate_succ_apply, T20, show (11:ℕ) = 10+1 from rfl, Function.iterate_succ_apply, T21, show (10:ℕ) = 9+1 from rfl, Function.iterate_succ_apply, T22, show (9:ℕ) = 8+1 from rfl, Function.iterate_succ_apply, T23, show (8:ℕ) = 7+1 from rfl, Function.iterate_succ_apply, T24, show (7:ℕ) = 6+1 from rfl, Function.iterate_succ_apply, T25, show (6:ℕ) = 5+1 from rfl, Function.iterate_succ_apply, T26, show (5:ℕ) = 4+1 from rfl, Function.iterate_succ_apply, T27, show (4:ℕ) = 3+1 from rfl, Function.iterate_succ_apply, T28, show (3:ℕ) = 2+1 from rfl, Function.iterate_succ_apply, T29, show (2:ℕ) = 1+1 from rfl, Function.iterate_succ_apply, T30, show (1:ℕ) = 0+1 from rfl, Function.iterate_succ_apply, T31, Function.iterate_zero_apply]

theorem armD3_lo (z : ℕ) : CollatzConjecture.shortcutStep^[27] (213986410758144 * z + 149056652104498) = 282429536481 * z + 196732124318 := by
  have T0 : ∀ z : ℕ, CollatzConjecture.shortcutStep (213986410758144 * z + 149056652104498) = 106993205379072 * z + 74528326052249 := by
    intro z
    have hev : Even (213986410758144 * z + 149056652104498) := by
      have hm : (213986410758144 * z + 149056652104498) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 213986410758144 * z + 149056652104498 = 2 * (106993205379072 * z + 74528326052249) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T1 : ∀ z : ℕ, CollatzConjecture.shortcutStep (106993205379072 * z + 74528326052249) = 160489808068608 * z + 111792489078374 := by
    intro z
    have hodd : Odd (106993205379072 * z + 74528326052249) := by
      have hm : (106993205379072 * z + 74528326052249) % 2 = 1 := by omega
      exact Nat.odd_iff.mpr hm
    have hne : ¬ Even (106993205379072 * z + 74528326052249) := by
      rintro ⟨r, hr⟩
      obtain ⟨k, hk⟩ := hodd
      omega
    unfold CollatzConjecture.shortcutStep
    rw [if_neg hne, show 3 * (106993205379072 * z + 74528326052249) + 1 = 2 * (160489808068608 * z + 111792489078374) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T2 : ∀ z : ℕ, CollatzConjecture.shortcutStep (160489808068608 * z + 111792489078374) = 80244904034304 * z + 55896244539187 := by
    intro z
    have hev : Even (160489808068608 * z + 111792489078374) := by
      have hm : (160489808068608 * z + 111792489078374) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 160489808068608 * z + 111792489078374 = 2 * (80244904034304 * z + 55896244539187) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T3 : ∀ z : ℕ, CollatzConjecture.shortcutStep (80244904034304 * z + 55896244539187) = 120367356051456 * z + 83844366808781 := by
    intro z
    have hodd : Odd (80244904034304 * z + 55896244539187) := by
      have hm : (80244904034304 * z + 55896244539187) % 2 = 1 := by omega
      exact Nat.odd_iff.mpr hm
    have hne : ¬ Even (80244904034304 * z + 55896244539187) := by
      rintro ⟨r, hr⟩
      obtain ⟨k, hk⟩ := hodd
      omega
    unfold CollatzConjecture.shortcutStep
    rw [if_neg hne, show 3 * (80244904034304 * z + 55896244539187) + 1 = 2 * (120367356051456 * z + 83844366808781) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T4 : ∀ z : ℕ, CollatzConjecture.shortcutStep (120367356051456 * z + 83844366808781) = 180551034077184 * z + 125766550213172 := by
    intro z
    have hodd : Odd (120367356051456 * z + 83844366808781) := by
      have hm : (120367356051456 * z + 83844366808781) % 2 = 1 := by omega
      exact Nat.odd_iff.mpr hm
    have hne : ¬ Even (120367356051456 * z + 83844366808781) := by
      rintro ⟨r, hr⟩
      obtain ⟨k, hk⟩ := hodd
      omega
    unfold CollatzConjecture.shortcutStep
    rw [if_neg hne, show 3 * (120367356051456 * z + 83844366808781) + 1 = 2 * (180551034077184 * z + 125766550213172) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T5 : ∀ z : ℕ, CollatzConjecture.shortcutStep (180551034077184 * z + 125766550213172) = 90275517038592 * z + 62883275106586 := by
    intro z
    have hev : Even (180551034077184 * z + 125766550213172) := by
      have hm : (180551034077184 * z + 125766550213172) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 180551034077184 * z + 125766550213172 = 2 * (90275517038592 * z + 62883275106586) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T6 : ∀ z : ℕ, CollatzConjecture.shortcutStep (90275517038592 * z + 62883275106586) = 45137758519296 * z + 31441637553293 := by
    intro z
    have hev : Even (90275517038592 * z + 62883275106586) := by
      have hm : (90275517038592 * z + 62883275106586) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 90275517038592 * z + 62883275106586 = 2 * (45137758519296 * z + 31441637553293) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T7 : ∀ z : ℕ, CollatzConjecture.shortcutStep (45137758519296 * z + 31441637553293) = 67706637778944 * z + 47162456329940 := by
    intro z
    have hodd : Odd (45137758519296 * z + 31441637553293) := by
      have hm : (45137758519296 * z + 31441637553293) % 2 = 1 := by omega
      exact Nat.odd_iff.mpr hm
    have hne : ¬ Even (45137758519296 * z + 31441637553293) := by
      rintro ⟨r, hr⟩
      obtain ⟨k, hk⟩ := hodd
      omega
    unfold CollatzConjecture.shortcutStep
    rw [if_neg hne, show 3 * (45137758519296 * z + 31441637553293) + 1 = 2 * (67706637778944 * z + 47162456329940) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T8 : ∀ z : ℕ, CollatzConjecture.shortcutStep (67706637778944 * z + 47162456329940) = 33853318889472 * z + 23581228164970 := by
    intro z
    have hev : Even (67706637778944 * z + 47162456329940) := by
      have hm : (67706637778944 * z + 47162456329940) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 67706637778944 * z + 47162456329940 = 2 * (33853318889472 * z + 23581228164970) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T9 : ∀ z : ℕ, CollatzConjecture.shortcutStep (33853318889472 * z + 23581228164970) = 16926659444736 * z + 11790614082485 := by
    intro z
    have hev : Even (33853318889472 * z + 23581228164970) := by
      have hm : (33853318889472 * z + 23581228164970) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 33853318889472 * z + 23581228164970 = 2 * (16926659444736 * z + 11790614082485) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T10 : ∀ z : ℕ, CollatzConjecture.shortcutStep (16926659444736 * z + 11790614082485) = 25389989167104 * z + 17685921123728 := by
    intro z
    have hodd : Odd (16926659444736 * z + 11790614082485) := by
      have hm : (16926659444736 * z + 11790614082485) % 2 = 1 := by omega
      exact Nat.odd_iff.mpr hm
    have hne : ¬ Even (16926659444736 * z + 11790614082485) := by
      rintro ⟨r, hr⟩
      obtain ⟨k, hk⟩ := hodd
      omega
    unfold CollatzConjecture.shortcutStep
    rw [if_neg hne, show 3 * (16926659444736 * z + 11790614082485) + 1 = 2 * (25389989167104 * z + 17685921123728) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T11 : ∀ z : ℕ, CollatzConjecture.shortcutStep (25389989167104 * z + 17685921123728) = 12694994583552 * z + 8842960561864 := by
    intro z
    have hev : Even (25389989167104 * z + 17685921123728) := by
      have hm : (25389989167104 * z + 17685921123728) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 25389989167104 * z + 17685921123728 = 2 * (12694994583552 * z + 8842960561864) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T12 : ∀ z : ℕ, CollatzConjecture.shortcutStep (12694994583552 * z + 8842960561864) = 6347497291776 * z + 4421480280932 := by
    intro z
    have hev : Even (12694994583552 * z + 8842960561864) := by
      have hm : (12694994583552 * z + 8842960561864) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 12694994583552 * z + 8842960561864 = 2 * (6347497291776 * z + 4421480280932) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T13 : ∀ z : ℕ, CollatzConjecture.shortcutStep (6347497291776 * z + 4421480280932) = 3173748645888 * z + 2210740140466 := by
    intro z
    have hev : Even (6347497291776 * z + 4421480280932) := by
      have hm : (6347497291776 * z + 4421480280932) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 6347497291776 * z + 4421480280932 = 2 * (3173748645888 * z + 2210740140466) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T14 : ∀ z : ℕ, CollatzConjecture.shortcutStep (3173748645888 * z + 2210740140466) = 1586874322944 * z + 1105370070233 := by
    intro z
    have hev : Even (3173748645888 * z + 2210740140466) := by
      have hm : (3173748645888 * z + 2210740140466) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 3173748645888 * z + 2210740140466 = 2 * (1586874322944 * z + 1105370070233) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T15 : ∀ z : ℕ, CollatzConjecture.shortcutStep (1586874322944 * z + 1105370070233) = 2380311484416 * z + 1658055105350 := by
    intro z
    have hodd : Odd (1586874322944 * z + 1105370070233) := by
      have hm : (1586874322944 * z + 1105370070233) % 2 = 1 := by omega
      exact Nat.odd_iff.mpr hm
    have hne : ¬ Even (1586874322944 * z + 1105370070233) := by
      rintro ⟨r, hr⟩
      obtain ⟨k, hk⟩ := hodd
      omega
    unfold CollatzConjecture.shortcutStep
    rw [if_neg hne, show 3 * (1586874322944 * z + 1105370070233) + 1 = 2 * (2380311484416 * z + 1658055105350) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T16 : ∀ z : ℕ, CollatzConjecture.shortcutStep (2380311484416 * z + 1658055105350) = 1190155742208 * z + 829027552675 := by
    intro z
    have hev : Even (2380311484416 * z + 1658055105350) := by
      have hm : (2380311484416 * z + 1658055105350) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 2380311484416 * z + 1658055105350 = 2 * (1190155742208 * z + 829027552675) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T17 : ∀ z : ℕ, CollatzConjecture.shortcutStep (1190155742208 * z + 829027552675) = 1785233613312 * z + 1243541329013 := by
    intro z
    have hodd : Odd (1190155742208 * z + 829027552675) := by
      have hm : (1190155742208 * z + 829027552675) % 2 = 1 := by omega
      exact Nat.odd_iff.mpr hm
    have hne : ¬ Even (1190155742208 * z + 829027552675) := by
      rintro ⟨r, hr⟩
      obtain ⟨k, hk⟩ := hodd
      omega
    unfold CollatzConjecture.shortcutStep
    rw [if_neg hne, show 3 * (1190155742208 * z + 829027552675) + 1 = 2 * (1785233613312 * z + 1243541329013) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T18 : ∀ z : ℕ, CollatzConjecture.shortcutStep (1785233613312 * z + 1243541329013) = 2677850419968 * z + 1865311993520 := by
    intro z
    have hodd : Odd (1785233613312 * z + 1243541329013) := by
      have hm : (1785233613312 * z + 1243541329013) % 2 = 1 := by omega
      exact Nat.odd_iff.mpr hm
    have hne : ¬ Even (1785233613312 * z + 1243541329013) := by
      rintro ⟨r, hr⟩
      obtain ⟨k, hk⟩ := hodd
      omega
    unfold CollatzConjecture.shortcutStep
    rw [if_neg hne, show 3 * (1785233613312 * z + 1243541329013) + 1 = 2 * (2677850419968 * z + 1865311993520) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T19 : ∀ z : ℕ, CollatzConjecture.shortcutStep (2677850419968 * z + 1865311993520) = 1338925209984 * z + 932655996760 := by
    intro z
    have hev : Even (2677850419968 * z + 1865311993520) := by
      have hm : (2677850419968 * z + 1865311993520) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 2677850419968 * z + 1865311993520 = 2 * (1338925209984 * z + 932655996760) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T20 : ∀ z : ℕ, CollatzConjecture.shortcutStep (1338925209984 * z + 932655996760) = 669462604992 * z + 466327998380 := by
    intro z
    have hev : Even (1338925209984 * z + 932655996760) := by
      have hm : (1338925209984 * z + 932655996760) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 1338925209984 * z + 932655996760 = 2 * (669462604992 * z + 466327998380) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T21 : ∀ z : ℕ, CollatzConjecture.shortcutStep (669462604992 * z + 466327998380) = 334731302496 * z + 233163999190 := by
    intro z
    have hev : Even (669462604992 * z + 466327998380) := by
      have hm : (669462604992 * z + 466327998380) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 669462604992 * z + 466327998380 = 2 * (334731302496 * z + 233163999190) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T22 : ∀ z : ℕ, CollatzConjecture.shortcutStep (334731302496 * z + 233163999190) = 167365651248 * z + 116581999595 := by
    intro z
    have hev : Even (334731302496 * z + 233163999190) := by
      have hm : (334731302496 * z + 233163999190) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 334731302496 * z + 233163999190 = 2 * (167365651248 * z + 116581999595) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T23 : ∀ z : ℕ, CollatzConjecture.shortcutStep (167365651248 * z + 116581999595) = 251048476872 * z + 174872999393 := by
    intro z
    have hodd : Odd (167365651248 * z + 116581999595) := by
      have hm : (167365651248 * z + 116581999595) % 2 = 1 := by omega
      exact Nat.odd_iff.mpr hm
    have hne : ¬ Even (167365651248 * z + 116581999595) := by
      rintro ⟨r, hr⟩
      obtain ⟨k, hk⟩ := hodd
      omega
    unfold CollatzConjecture.shortcutStep
    rw [if_neg hne, show 3 * (167365651248 * z + 116581999595) + 1 = 2 * (251048476872 * z + 174872999393) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T24 : ∀ z : ℕ, CollatzConjecture.shortcutStep (251048476872 * z + 174872999393) = 376572715308 * z + 262309499090 := by
    intro z
    have hodd : Odd (251048476872 * z + 174872999393) := by
      have hm : (251048476872 * z + 174872999393) % 2 = 1 := by omega
      exact Nat.odd_iff.mpr hm
    have hne : ¬ Even (251048476872 * z + 174872999393) := by
      rintro ⟨r, hr⟩
      obtain ⟨k, hk⟩ := hodd
      omega
    unfold CollatzConjecture.shortcutStep
    rw [if_neg hne, show 3 * (251048476872 * z + 174872999393) + 1 = 2 * (376572715308 * z + 262309499090) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T25 : ∀ z : ℕ, CollatzConjecture.shortcutStep (376572715308 * z + 262309499090) = 188286357654 * z + 131154749545 := by
    intro z
    have hev : Even (376572715308 * z + 262309499090) := by
      have hm : (376572715308 * z + 262309499090) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 376572715308 * z + 262309499090 = 2 * (188286357654 * z + 131154749545) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T26 : ∀ z : ℕ, CollatzConjecture.shortcutStep (188286357654 * z + 131154749545) = 282429536481 * z + 196732124318 := by
    intro z
    have hodd : Odd (188286357654 * z + 131154749545) := by
      have hm : (188286357654 * z + 131154749545) % 2 = 1 := by omega
      exact Nat.odd_iff.mpr hm
    have hne : ¬ Even (188286357654 * z + 131154749545) := by
      rintro ⟨r, hr⟩
      obtain ⟨k, hk⟩ := hodd
      omega
    unfold CollatzConjecture.shortcutStep
    rw [if_neg hne, show 3 * (188286357654 * z + 131154749545) + 1 = 2 * (282429536481 * z + 196732124318) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  rw [show (27:ℕ) = 26+1 from rfl, Function.iterate_succ_apply, T0, show (26:ℕ) = 25+1 from rfl, Function.iterate_succ_apply, T1, show (25:ℕ) = 24+1 from rfl, Function.iterate_succ_apply, T2, show (24:ℕ) = 23+1 from rfl, Function.iterate_succ_apply, T3, show (23:ℕ) = 22+1 from rfl, Function.iterate_succ_apply, T4, show (22:ℕ) = 21+1 from rfl, Function.iterate_succ_apply, T5, show (21:ℕ) = 20+1 from rfl, Function.iterate_succ_apply, T6, show (20:ℕ) = 19+1 from rfl, Function.iterate_succ_apply, T7, show (19:ℕ) = 18+1 from rfl, Function.iterate_succ_apply, T8, show (18:ℕ) = 17+1 from rfl, Function.iterate_succ_apply, T9, show (17:ℕ) = 16+1 from rfl, Function.iterate_succ_apply, T10, show (16:ℕ) = 15+1 from rfl, Function.iterate_succ_apply, T11, show (15:ℕ) = 14+1 from rfl, Function.iterate_succ_apply, T12, show (14:ℕ) = 13+1 from rfl, Function.iterate_succ_apply, T13, show (13:ℕ) = 12+1 from rfl, Function.iterate_succ_apply, T14, show (12:ℕ) = 11+1 from rfl, Function.iterate_succ_apply, T15, show (11:ℕ) = 10+1 from rfl, Function.iterate_succ_apply, T16, show (10:ℕ) = 9+1 from rfl, Function.iterate_succ_apply, T17, show (9:ℕ) = 8+1 from rfl, Function.iterate_succ_apply, T18, show (8:ℕ) = 7+1 from rfl, Function.iterate_succ_apply, T19, show (7:ℕ) = 6+1 from rfl, Function.iterate_succ_apply, T20, show (6:ℕ) = 5+1 from rfl, Function.iterate_succ_apply, T21, show (5:ℕ) = 4+1 from rfl, Function.iterate_succ_apply, T22, show (4:ℕ) = 3+1 from rfl, Function.iterate_succ_apply, T23, show (3:ℕ) = 2+1 from rfl, Function.iterate_succ_apply, T24, show (2:ℕ) = 1+1 from rfl, Function.iterate_succ_apply, T25, show (1:ℕ) = 0+1 from rfl, Function.iterate_succ_apply, T26, Function.iterate_zero_apply]

theorem armB3_up (z : ℕ) : CollatzConjecture.shortcutStep^[32] (2282521714753536 * z + 1589937622445249) = 847288609443 * z + 590196372950 := by
  have T0 : ∀ z : ℕ, CollatzConjecture.shortcutStep (2282521714753536 * z + 1589937622445249) = 3423782572130304 * z + 2384906433667874 := by
    intro z
    have hodd : Odd (2282521714753536 * z + 1589937622445249) := by
      have hm : (2282521714753536 * z + 1589937622445249) % 2 = 1 := by omega
      exact Nat.odd_iff.mpr hm
    have hne : ¬ Even (2282521714753536 * z + 1589937622445249) := by
      rintro ⟨r, hr⟩
      obtain ⟨k, hk⟩ := hodd
      omega
    unfold CollatzConjecture.shortcutStep
    rw [if_neg hne, show 3 * (2282521714753536 * z + 1589937622445249) + 1 = 2 * (3423782572130304 * z + 2384906433667874) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T1 : ∀ z : ℕ, CollatzConjecture.shortcutStep (3423782572130304 * z + 2384906433667874) = 1711891286065152 * z + 1192453216833937 := by
    intro z
    have hev : Even (3423782572130304 * z + 2384906433667874) := by
      have hm : (3423782572130304 * z + 2384906433667874) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 3423782572130304 * z + 2384906433667874 = 2 * (1711891286065152 * z + 1192453216833937) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T2 : ∀ z : ℕ, CollatzConjecture.shortcutStep (1711891286065152 * z + 1192453216833937) = 2567836929097728 * z + 1788679825250906 := by
    intro z
    have hodd : Odd (1711891286065152 * z + 1192453216833937) := by
      have hm : (1711891286065152 * z + 1192453216833937) % 2 = 1 := by omega
      exact Nat.odd_iff.mpr hm
    have hne : ¬ Even (1711891286065152 * z + 1192453216833937) := by
      rintro ⟨r, hr⟩
      obtain ⟨k, hk⟩ := hodd
      omega
    unfold CollatzConjecture.shortcutStep
    rw [if_neg hne, show 3 * (1711891286065152 * z + 1192453216833937) + 1 = 2 * (2567836929097728 * z + 1788679825250906) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T3 : ∀ z : ℕ, CollatzConjecture.shortcutStep (2567836929097728 * z + 1788679825250906) = 1283918464548864 * z + 894339912625453 := by
    intro z
    have hev : Even (2567836929097728 * z + 1788679825250906) := by
      have hm : (2567836929097728 * z + 1788679825250906) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 2567836929097728 * z + 1788679825250906 = 2 * (1283918464548864 * z + 894339912625453) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T4 : ∀ z : ℕ, CollatzConjecture.shortcutStep (1283918464548864 * z + 894339912625453) = 1925877696823296 * z + 1341509868938180 := by
    intro z
    have hodd : Odd (1283918464548864 * z + 894339912625453) := by
      have hm : (1283918464548864 * z + 894339912625453) % 2 = 1 := by omega
      exact Nat.odd_iff.mpr hm
    have hne : ¬ Even (1283918464548864 * z + 894339912625453) := by
      rintro ⟨r, hr⟩
      obtain ⟨k, hk⟩ := hodd
      omega
    unfold CollatzConjecture.shortcutStep
    rw [if_neg hne, show 3 * (1283918464548864 * z + 894339912625453) + 1 = 2 * (1925877696823296 * z + 1341509868938180) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T5 : ∀ z : ℕ, CollatzConjecture.shortcutStep (1925877696823296 * z + 1341509868938180) = 962938848411648 * z + 670754934469090 := by
    intro z
    have hev : Even (1925877696823296 * z + 1341509868938180) := by
      have hm : (1925877696823296 * z + 1341509868938180) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 1925877696823296 * z + 1341509868938180 = 2 * (962938848411648 * z + 670754934469090) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T6 : ∀ z : ℕ, CollatzConjecture.shortcutStep (962938848411648 * z + 670754934469090) = 481469424205824 * z + 335377467234545 := by
    intro z
    have hev : Even (962938848411648 * z + 670754934469090) := by
      have hm : (962938848411648 * z + 670754934469090) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 962938848411648 * z + 670754934469090 = 2 * (481469424205824 * z + 335377467234545) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T7 : ∀ z : ℕ, CollatzConjecture.shortcutStep (481469424205824 * z + 335377467234545) = 722204136308736 * z + 503066200851818 := by
    intro z
    have hodd : Odd (481469424205824 * z + 335377467234545) := by
      have hm : (481469424205824 * z + 335377467234545) % 2 = 1 := by omega
      exact Nat.odd_iff.mpr hm
    have hne : ¬ Even (481469424205824 * z + 335377467234545) := by
      rintro ⟨r, hr⟩
      obtain ⟨k, hk⟩ := hodd
      omega
    unfold CollatzConjecture.shortcutStep
    rw [if_neg hne, show 3 * (481469424205824 * z + 335377467234545) + 1 = 2 * (722204136308736 * z + 503066200851818) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T8 : ∀ z : ℕ, CollatzConjecture.shortcutStep (722204136308736 * z + 503066200851818) = 361102068154368 * z + 251533100425909 := by
    intro z
    have hev : Even (722204136308736 * z + 503066200851818) := by
      have hm : (722204136308736 * z + 503066200851818) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 722204136308736 * z + 503066200851818 = 2 * (361102068154368 * z + 251533100425909) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T9 : ∀ z : ℕ, CollatzConjecture.shortcutStep (361102068154368 * z + 251533100425909) = 541653102231552 * z + 377299650638864 := by
    intro z
    have hodd : Odd (361102068154368 * z + 251533100425909) := by
      have hm : (361102068154368 * z + 251533100425909) % 2 = 1 := by omega
      exact Nat.odd_iff.mpr hm
    have hne : ¬ Even (361102068154368 * z + 251533100425909) := by
      rintro ⟨r, hr⟩
      obtain ⟨k, hk⟩ := hodd
      omega
    unfold CollatzConjecture.shortcutStep
    rw [if_neg hne, show 3 * (361102068154368 * z + 251533100425909) + 1 = 2 * (541653102231552 * z + 377299650638864) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T10 : ∀ z : ℕ, CollatzConjecture.shortcutStep (541653102231552 * z + 377299650638864) = 270826551115776 * z + 188649825319432 := by
    intro z
    have hev : Even (541653102231552 * z + 377299650638864) := by
      have hm : (541653102231552 * z + 377299650638864) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 541653102231552 * z + 377299650638864 = 2 * (270826551115776 * z + 188649825319432) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T11 : ∀ z : ℕ, CollatzConjecture.shortcutStep (270826551115776 * z + 188649825319432) = 135413275557888 * z + 94324912659716 := by
    intro z
    have hev : Even (270826551115776 * z + 188649825319432) := by
      have hm : (270826551115776 * z + 188649825319432) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 270826551115776 * z + 188649825319432 = 2 * (135413275557888 * z + 94324912659716) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T12 : ∀ z : ℕ, CollatzConjecture.shortcutStep (135413275557888 * z + 94324912659716) = 67706637778944 * z + 47162456329858 := by
    intro z
    have hev : Even (135413275557888 * z + 94324912659716) := by
      have hm : (135413275557888 * z + 94324912659716) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 135413275557888 * z + 94324912659716 = 2 * (67706637778944 * z + 47162456329858) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T13 : ∀ z : ℕ, CollatzConjecture.shortcutStep (67706637778944 * z + 47162456329858) = 33853318889472 * z + 23581228164929 := by
    intro z
    have hev : Even (67706637778944 * z + 47162456329858) := by
      have hm : (67706637778944 * z + 47162456329858) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 67706637778944 * z + 47162456329858 = 2 * (33853318889472 * z + 23581228164929) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T14 : ∀ z : ℕ, CollatzConjecture.shortcutStep (33853318889472 * z + 23581228164929) = 50779978334208 * z + 35371842247394 := by
    intro z
    have hodd : Odd (33853318889472 * z + 23581228164929) := by
      have hm : (33853318889472 * z + 23581228164929) % 2 = 1 := by omega
      exact Nat.odd_iff.mpr hm
    have hne : ¬ Even (33853318889472 * z + 23581228164929) := by
      rintro ⟨r, hr⟩
      obtain ⟨k, hk⟩ := hodd
      omega
    unfold CollatzConjecture.shortcutStep
    rw [if_neg hne, show 3 * (33853318889472 * z + 23581228164929) + 1 = 2 * (50779978334208 * z + 35371842247394) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T15 : ∀ z : ℕ, CollatzConjecture.shortcutStep (50779978334208 * z + 35371842247394) = 25389989167104 * z + 17685921123697 := by
    intro z
    have hev : Even (50779978334208 * z + 35371842247394) := by
      have hm : (50779978334208 * z + 35371842247394) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 50779978334208 * z + 35371842247394 = 2 * (25389989167104 * z + 17685921123697) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T16 : ∀ z : ℕ, CollatzConjecture.shortcutStep (25389989167104 * z + 17685921123697) = 38084983750656 * z + 26528881685546 := by
    intro z
    have hodd : Odd (25389989167104 * z + 17685921123697) := by
      have hm : (25389989167104 * z + 17685921123697) % 2 = 1 := by omega
      exact Nat.odd_iff.mpr hm
    have hne : ¬ Even (25389989167104 * z + 17685921123697) := by
      rintro ⟨r, hr⟩
      obtain ⟨k, hk⟩ := hodd
      omega
    unfold CollatzConjecture.shortcutStep
    rw [if_neg hne, show 3 * (25389989167104 * z + 17685921123697) + 1 = 2 * (38084983750656 * z + 26528881685546) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T17 : ∀ z : ℕ, CollatzConjecture.shortcutStep (38084983750656 * z + 26528881685546) = 19042491875328 * z + 13264440842773 := by
    intro z
    have hev : Even (38084983750656 * z + 26528881685546) := by
      have hm : (38084983750656 * z + 26528881685546) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 38084983750656 * z + 26528881685546 = 2 * (19042491875328 * z + 13264440842773) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T18 : ∀ z : ℕ, CollatzConjecture.shortcutStep (19042491875328 * z + 13264440842773) = 28563737812992 * z + 19896661264160 := by
    intro z
    have hodd : Odd (19042491875328 * z + 13264440842773) := by
      have hm : (19042491875328 * z + 13264440842773) % 2 = 1 := by omega
      exact Nat.odd_iff.mpr hm
    have hne : ¬ Even (19042491875328 * z + 13264440842773) := by
      rintro ⟨r, hr⟩
      obtain ⟨k, hk⟩ := hodd
      omega
    unfold CollatzConjecture.shortcutStep
    rw [if_neg hne, show 3 * (19042491875328 * z + 13264440842773) + 1 = 2 * (28563737812992 * z + 19896661264160) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T19 : ∀ z : ℕ, CollatzConjecture.shortcutStep (28563737812992 * z + 19896661264160) = 14281868906496 * z + 9948330632080 := by
    intro z
    have hev : Even (28563737812992 * z + 19896661264160) := by
      have hm : (28563737812992 * z + 19896661264160) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 28563737812992 * z + 19896661264160 = 2 * (14281868906496 * z + 9948330632080) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T20 : ∀ z : ℕ, CollatzConjecture.shortcutStep (14281868906496 * z + 9948330632080) = 7140934453248 * z + 4974165316040 := by
    intro z
    have hev : Even (14281868906496 * z + 9948330632080) := by
      have hm : (14281868906496 * z + 9948330632080) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 14281868906496 * z + 9948330632080 = 2 * (7140934453248 * z + 4974165316040) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T21 : ∀ z : ℕ, CollatzConjecture.shortcutStep (7140934453248 * z + 4974165316040) = 3570467226624 * z + 2487082658020 := by
    intro z
    have hev : Even (7140934453248 * z + 4974165316040) := by
      have hm : (7140934453248 * z + 4974165316040) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 7140934453248 * z + 4974165316040 = 2 * (3570467226624 * z + 2487082658020) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T22 : ∀ z : ℕ, CollatzConjecture.shortcutStep (3570467226624 * z + 2487082658020) = 1785233613312 * z + 1243541329010 := by
    intro z
    have hev : Even (3570467226624 * z + 2487082658020) := by
      have hm : (3570467226624 * z + 2487082658020) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 3570467226624 * z + 2487082658020 = 2 * (1785233613312 * z + 1243541329010) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T23 : ∀ z : ℕ, CollatzConjecture.shortcutStep (1785233613312 * z + 1243541329010) = 892616806656 * z + 621770664505 := by
    intro z
    have hev : Even (1785233613312 * z + 1243541329010) := by
      have hm : (1785233613312 * z + 1243541329010) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 1785233613312 * z + 1243541329010 = 2 * (892616806656 * z + 621770664505) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T24 : ∀ z : ℕ, CollatzConjecture.shortcutStep (892616806656 * z + 621770664505) = 1338925209984 * z + 932655996758 := by
    intro z
    have hodd : Odd (892616806656 * z + 621770664505) := by
      have hm : (892616806656 * z + 621770664505) % 2 = 1 := by omega
      exact Nat.odd_iff.mpr hm
    have hne : ¬ Even (892616806656 * z + 621770664505) := by
      rintro ⟨r, hr⟩
      obtain ⟨k, hk⟩ := hodd
      omega
    unfold CollatzConjecture.shortcutStep
    rw [if_neg hne, show 3 * (892616806656 * z + 621770664505) + 1 = 2 * (1338925209984 * z + 932655996758) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T25 : ∀ z : ℕ, CollatzConjecture.shortcutStep (1338925209984 * z + 932655996758) = 669462604992 * z + 466327998379 := by
    intro z
    have hev : Even (1338925209984 * z + 932655996758) := by
      have hm : (1338925209984 * z + 932655996758) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 1338925209984 * z + 932655996758 = 2 * (669462604992 * z + 466327998379) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T26 : ∀ z : ℕ, CollatzConjecture.shortcutStep (669462604992 * z + 466327998379) = 1004193907488 * z + 699491997569 := by
    intro z
    have hodd : Odd (669462604992 * z + 466327998379) := by
      have hm : (669462604992 * z + 466327998379) % 2 = 1 := by omega
      exact Nat.odd_iff.mpr hm
    have hne : ¬ Even (669462604992 * z + 466327998379) := by
      rintro ⟨r, hr⟩
      obtain ⟨k, hk⟩ := hodd
      omega
    unfold CollatzConjecture.shortcutStep
    rw [if_neg hne, show 3 * (669462604992 * z + 466327998379) + 1 = 2 * (1004193907488 * z + 699491997569) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T27 : ∀ z : ℕ, CollatzConjecture.shortcutStep (1004193907488 * z + 699491997569) = 1506290861232 * z + 1049237996354 := by
    intro z
    have hodd : Odd (1004193907488 * z + 699491997569) := by
      have hm : (1004193907488 * z + 699491997569) % 2 = 1 := by omega
      exact Nat.odd_iff.mpr hm
    have hne : ¬ Even (1004193907488 * z + 699491997569) := by
      rintro ⟨r, hr⟩
      obtain ⟨k, hk⟩ := hodd
      omega
    unfold CollatzConjecture.shortcutStep
    rw [if_neg hne, show 3 * (1004193907488 * z + 699491997569) + 1 = 2 * (1506290861232 * z + 1049237996354) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T28 : ∀ z : ℕ, CollatzConjecture.shortcutStep (1506290861232 * z + 1049237996354) = 753145430616 * z + 524618998177 := by
    intro z
    have hev : Even (1506290861232 * z + 1049237996354) := by
      have hm : (1506290861232 * z + 1049237996354) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 1506290861232 * z + 1049237996354 = 2 * (753145430616 * z + 524618998177) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T29 : ∀ z : ℕ, CollatzConjecture.shortcutStep (753145430616 * z + 524618998177) = 1129718145924 * z + 786928497266 := by
    intro z
    have hodd : Odd (753145430616 * z + 524618998177) := by
      have hm : (753145430616 * z + 524618998177) % 2 = 1 := by omega
      exact Nat.odd_iff.mpr hm
    have hne : ¬ Even (753145430616 * z + 524618998177) := by
      rintro ⟨r, hr⟩
      obtain ⟨k, hk⟩ := hodd
      omega
    unfold CollatzConjecture.shortcutStep
    rw [if_neg hne, show 3 * (753145430616 * z + 524618998177) + 1 = 2 * (1129718145924 * z + 786928497266) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T30 : ∀ z : ℕ, CollatzConjecture.shortcutStep (1129718145924 * z + 786928497266) = 564859072962 * z + 393464248633 := by
    intro z
    have hev : Even (1129718145924 * z + 786928497266) := by
      have hm : (1129718145924 * z + 786928497266) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 1129718145924 * z + 786928497266 = 2 * (564859072962 * z + 393464248633) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T31 : ∀ z : ℕ, CollatzConjecture.shortcutStep (564859072962 * z + 393464248633) = 847288609443 * z + 590196372950 := by
    intro z
    have hodd : Odd (564859072962 * z + 393464248633) := by
      have hm : (564859072962 * z + 393464248633) % 2 = 1 := by omega
      exact Nat.odd_iff.mpr hm
    have hne : ¬ Even (564859072962 * z + 393464248633) := by
      rintro ⟨r, hr⟩
      obtain ⟨k, hk⟩ := hodd
      omega
    unfold CollatzConjecture.shortcutStep
    rw [if_neg hne, show 3 * (564859072962 * z + 393464248633) + 1 = 2 * (847288609443 * z + 590196372950) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  rw [show (32:ℕ) = 31+1 from rfl, Function.iterate_succ_apply, T0, show (31:ℕ) = 30+1 from rfl, Function.iterate_succ_apply, T1, show (30:ℕ) = 29+1 from rfl, Function.iterate_succ_apply, T2, show (29:ℕ) = 28+1 from rfl, Function.iterate_succ_apply, T3, show (28:ℕ) = 27+1 from rfl, Function.iterate_succ_apply, T4, show (27:ℕ) = 26+1 from rfl, Function.iterate_succ_apply, T5, show (26:ℕ) = 25+1 from rfl, Function.iterate_succ_apply, T6, show (25:ℕ) = 24+1 from rfl, Function.iterate_succ_apply, T7, show (24:ℕ) = 23+1 from rfl, Function.iterate_succ_apply, T8, show (23:ℕ) = 22+1 from rfl, Function.iterate_succ_apply, T9, show (22:ℕ) = 21+1 from rfl, Function.iterate_succ_apply, T10, show (21:ℕ) = 20+1 from rfl, Function.iterate_succ_apply, T11, show (20:ℕ) = 19+1 from rfl, Function.iterate_succ_apply, T12, show (19:ℕ) = 18+1 from rfl, Function.iterate_succ_apply, T13, show (18:ℕ) = 17+1 from rfl, Function.iterate_succ_apply, T14, show (17:ℕ) = 16+1 from rfl, Function.iterate_succ_apply, T15, show (16:ℕ) = 15+1 from rfl, Function.iterate_succ_apply, T16, show (15:ℕ) = 14+1 from rfl, Function.iterate_succ_apply, T17, show (14:ℕ) = 13+1 from rfl, Function.iterate_succ_apply, T18, show (13:ℕ) = 12+1 from rfl, Function.iterate_succ_apply, T19, show (12:ℕ) = 11+1 from rfl, Function.iterate_succ_apply, T20, show (11:ℕ) = 10+1 from rfl, Function.iterate_succ_apply, T21, show (10:ℕ) = 9+1 from rfl, Function.iterate_succ_apply, T22, show (9:ℕ) = 8+1 from rfl, Function.iterate_succ_apply, T23, show (8:ℕ) = 7+1 from rfl, Function.iterate_succ_apply, T24, show (7:ℕ) = 6+1 from rfl, Function.iterate_succ_apply, T25, show (6:ℕ) = 5+1 from rfl, Function.iterate_succ_apply, T26, show (5:ℕ) = 4+1 from rfl, Function.iterate_succ_apply, T27, show (4:ℕ) = 3+1 from rfl, Function.iterate_succ_apply, T28, show (3:ℕ) = 2+1 from rfl, Function.iterate_succ_apply, T29, show (2:ℕ) = 1+1 from rfl, Function.iterate_succ_apply, T30, show (1:ℕ) = 0+1 from rfl, Function.iterate_succ_apply, T31, Function.iterate_zero_apply]

theorem armD3_up (z : ℕ) : CollatzConjecture.shortcutStep^[27] (1925877696823296 * z + 1341509868940481) = 847288609443 * z + 590196372950 := by
  have T0 : ∀ z : ℕ, CollatzConjecture.shortcutStep (1925877696823296 * z + 1341509868940481) = 2888816545234944 * z + 2012264803410722 := by
    intro z
    have hodd : Odd (1925877696823296 * z + 1341509868940481) := by
      have hm : (1925877696823296 * z + 1341509868940481) % 2 = 1 := by omega
      exact Nat.odd_iff.mpr hm
    have hne : ¬ Even (1925877696823296 * z + 1341509868940481) := by
      rintro ⟨r, hr⟩
      obtain ⟨k, hk⟩ := hodd
      omega
    unfold CollatzConjecture.shortcutStep
    rw [if_neg hne, show 3 * (1925877696823296 * z + 1341509868940481) + 1 = 2 * (2888816545234944 * z + 2012264803410722) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T1 : ∀ z : ℕ, CollatzConjecture.shortcutStep (2888816545234944 * z + 2012264803410722) = 1444408272617472 * z + 1006132401705361 := by
    intro z
    have hev : Even (2888816545234944 * z + 2012264803410722) := by
      have hm : (2888816545234944 * z + 2012264803410722) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 2888816545234944 * z + 2012264803410722 = 2 * (1444408272617472 * z + 1006132401705361) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T2 : ∀ z : ℕ, CollatzConjecture.shortcutStep (1444408272617472 * z + 1006132401705361) = 2166612408926208 * z + 1509198602558042 := by
    intro z
    have hodd : Odd (1444408272617472 * z + 1006132401705361) := by
      have hm : (1444408272617472 * z + 1006132401705361) % 2 = 1 := by omega
      exact Nat.odd_iff.mpr hm
    have hne : ¬ Even (1444408272617472 * z + 1006132401705361) := by
      rintro ⟨r, hr⟩
      obtain ⟨k, hk⟩ := hodd
      omega
    unfold CollatzConjecture.shortcutStep
    rw [if_neg hne, show 3 * (1444408272617472 * z + 1006132401705361) + 1 = 2 * (2166612408926208 * z + 1509198602558042) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T3 : ∀ z : ℕ, CollatzConjecture.shortcutStep (2166612408926208 * z + 1509198602558042) = 1083306204463104 * z + 754599301279021 := by
    intro z
    have hev : Even (2166612408926208 * z + 1509198602558042) := by
      have hm : (2166612408926208 * z + 1509198602558042) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 2166612408926208 * z + 1509198602558042 = 2 * (1083306204463104 * z + 754599301279021) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T4 : ∀ z : ℕ, CollatzConjecture.shortcutStep (1083306204463104 * z + 754599301279021) = 1624959306694656 * z + 1131898951918532 := by
    intro z
    have hodd : Odd (1083306204463104 * z + 754599301279021) := by
      have hm : (1083306204463104 * z + 754599301279021) % 2 = 1 := by omega
      exact Nat.odd_iff.mpr hm
    have hne : ¬ Even (1083306204463104 * z + 754599301279021) := by
      rintro ⟨r, hr⟩
      obtain ⟨k, hk⟩ := hodd
      omega
    unfold CollatzConjecture.shortcutStep
    rw [if_neg hne, show 3 * (1083306204463104 * z + 754599301279021) + 1 = 2 * (1624959306694656 * z + 1131898951918532) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T5 : ∀ z : ℕ, CollatzConjecture.shortcutStep (1624959306694656 * z + 1131898951918532) = 812479653347328 * z + 565949475959266 := by
    intro z
    have hev : Even (1624959306694656 * z + 1131898951918532) := by
      have hm : (1624959306694656 * z + 1131898951918532) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 1624959306694656 * z + 1131898951918532 = 2 * (812479653347328 * z + 565949475959266) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T6 : ∀ z : ℕ, CollatzConjecture.shortcutStep (812479653347328 * z + 565949475959266) = 406239826673664 * z + 282974737979633 := by
    intro z
    have hev : Even (812479653347328 * z + 565949475959266) := by
      have hm : (812479653347328 * z + 565949475959266) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 812479653347328 * z + 565949475959266 = 2 * (406239826673664 * z + 282974737979633) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T7 : ∀ z : ℕ, CollatzConjecture.shortcutStep (406239826673664 * z + 282974737979633) = 609359740010496 * z + 424462106969450 := by
    intro z
    have hodd : Odd (406239826673664 * z + 282974737979633) := by
      have hm : (406239826673664 * z + 282974737979633) % 2 = 1 := by omega
      exact Nat.odd_iff.mpr hm
    have hne : ¬ Even (406239826673664 * z + 282974737979633) := by
      rintro ⟨r, hr⟩
      obtain ⟨k, hk⟩ := hodd
      omega
    unfold CollatzConjecture.shortcutStep
    rw [if_neg hne, show 3 * (406239826673664 * z + 282974737979633) + 1 = 2 * (609359740010496 * z + 424462106969450) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T8 : ∀ z : ℕ, CollatzConjecture.shortcutStep (609359740010496 * z + 424462106969450) = 304679870005248 * z + 212231053484725 := by
    intro z
    have hev : Even (609359740010496 * z + 424462106969450) := by
      have hm : (609359740010496 * z + 424462106969450) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 609359740010496 * z + 424462106969450 = 2 * (304679870005248 * z + 212231053484725) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T9 : ∀ z : ℕ, CollatzConjecture.shortcutStep (304679870005248 * z + 212231053484725) = 457019805007872 * z + 318346580227088 := by
    intro z
    have hodd : Odd (304679870005248 * z + 212231053484725) := by
      have hm : (304679870005248 * z + 212231053484725) % 2 = 1 := by omega
      exact Nat.odd_iff.mpr hm
    have hne : ¬ Even (304679870005248 * z + 212231053484725) := by
      rintro ⟨r, hr⟩
      obtain ⟨k, hk⟩ := hodd
      omega
    unfold CollatzConjecture.shortcutStep
    rw [if_neg hne, show 3 * (304679870005248 * z + 212231053484725) + 1 = 2 * (457019805007872 * z + 318346580227088) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T10 : ∀ z : ℕ, CollatzConjecture.shortcutStep (457019805007872 * z + 318346580227088) = 228509902503936 * z + 159173290113544 := by
    intro z
    have hev : Even (457019805007872 * z + 318346580227088) := by
      have hm : (457019805007872 * z + 318346580227088) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 457019805007872 * z + 318346580227088 = 2 * (228509902503936 * z + 159173290113544) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T11 : ∀ z : ℕ, CollatzConjecture.shortcutStep (228509902503936 * z + 159173290113544) = 114254951251968 * z + 79586645056772 := by
    intro z
    have hev : Even (228509902503936 * z + 159173290113544) := by
      have hm : (228509902503936 * z + 159173290113544) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 228509902503936 * z + 159173290113544 = 2 * (114254951251968 * z + 79586645056772) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T12 : ∀ z : ℕ, CollatzConjecture.shortcutStep (114254951251968 * z + 79586645056772) = 57127475625984 * z + 39793322528386 := by
    intro z
    have hev : Even (114254951251968 * z + 79586645056772) := by
      have hm : (114254951251968 * z + 79586645056772) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 114254951251968 * z + 79586645056772 = 2 * (57127475625984 * z + 39793322528386) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T13 : ∀ z : ℕ, CollatzConjecture.shortcutStep (57127475625984 * z + 39793322528386) = 28563737812992 * z + 19896661264193 := by
    intro z
    have hev : Even (57127475625984 * z + 39793322528386) := by
      have hm : (57127475625984 * z + 39793322528386) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 57127475625984 * z + 39793322528386 = 2 * (28563737812992 * z + 19896661264193) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T14 : ∀ z : ℕ, CollatzConjecture.shortcutStep (28563737812992 * z + 19896661264193) = 42845606719488 * z + 29844991896290 := by
    intro z
    have hodd : Odd (28563737812992 * z + 19896661264193) := by
      have hm : (28563737812992 * z + 19896661264193) % 2 = 1 := by omega
      exact Nat.odd_iff.mpr hm
    have hne : ¬ Even (28563737812992 * z + 19896661264193) := by
      rintro ⟨r, hr⟩
      obtain ⟨k, hk⟩ := hodd
      omega
    unfold CollatzConjecture.shortcutStep
    rw [if_neg hne, show 3 * (28563737812992 * z + 19896661264193) + 1 = 2 * (42845606719488 * z + 29844991896290) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T15 : ∀ z : ℕ, CollatzConjecture.shortcutStep (42845606719488 * z + 29844991896290) = 21422803359744 * z + 14922495948145 := by
    intro z
    have hev : Even (42845606719488 * z + 29844991896290) := by
      have hm : (42845606719488 * z + 29844991896290) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 42845606719488 * z + 29844991896290 = 2 * (21422803359744 * z + 14922495948145) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T16 : ∀ z : ℕ, CollatzConjecture.shortcutStep (21422803359744 * z + 14922495948145) = 32134205039616 * z + 22383743922218 := by
    intro z
    have hodd : Odd (21422803359744 * z + 14922495948145) := by
      have hm : (21422803359744 * z + 14922495948145) % 2 = 1 := by omega
      exact Nat.odd_iff.mpr hm
    have hne : ¬ Even (21422803359744 * z + 14922495948145) := by
      rintro ⟨r, hr⟩
      obtain ⟨k, hk⟩ := hodd
      omega
    unfold CollatzConjecture.shortcutStep
    rw [if_neg hne, show 3 * (21422803359744 * z + 14922495948145) + 1 = 2 * (32134205039616 * z + 22383743922218) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T17 : ∀ z : ℕ, CollatzConjecture.shortcutStep (32134205039616 * z + 22383743922218) = 16067102519808 * z + 11191871961109 := by
    intro z
    have hev : Even (32134205039616 * z + 22383743922218) := by
      have hm : (32134205039616 * z + 22383743922218) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 32134205039616 * z + 22383743922218 = 2 * (16067102519808 * z + 11191871961109) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T18 : ∀ z : ℕ, CollatzConjecture.shortcutStep (16067102519808 * z + 11191871961109) = 24100653779712 * z + 16787807941664 := by
    intro z
    have hodd : Odd (16067102519808 * z + 11191871961109) := by
      have hm : (16067102519808 * z + 11191871961109) % 2 = 1 := by omega
      exact Nat.odd_iff.mpr hm
    have hne : ¬ Even (16067102519808 * z + 11191871961109) := by
      rintro ⟨r, hr⟩
      obtain ⟨k, hk⟩ := hodd
      omega
    unfold CollatzConjecture.shortcutStep
    rw [if_neg hne, show 3 * (16067102519808 * z + 11191871961109) + 1 = 2 * (24100653779712 * z + 16787807941664) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T19 : ∀ z : ℕ, CollatzConjecture.shortcutStep (24100653779712 * z + 16787807941664) = 12050326889856 * z + 8393903970832 := by
    intro z
    have hev : Even (24100653779712 * z + 16787807941664) := by
      have hm : (24100653779712 * z + 16787807941664) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 24100653779712 * z + 16787807941664 = 2 * (12050326889856 * z + 8393903970832) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T20 : ∀ z : ℕ, CollatzConjecture.shortcutStep (12050326889856 * z + 8393903970832) = 6025163444928 * z + 4196951985416 := by
    intro z
    have hev : Even (12050326889856 * z + 8393903970832) := by
      have hm : (12050326889856 * z + 8393903970832) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 12050326889856 * z + 8393903970832 = 2 * (6025163444928 * z + 4196951985416) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T21 : ∀ z : ℕ, CollatzConjecture.shortcutStep (6025163444928 * z + 4196951985416) = 3012581722464 * z + 2098475992708 := by
    intro z
    have hev : Even (6025163444928 * z + 4196951985416) := by
      have hm : (6025163444928 * z + 4196951985416) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 6025163444928 * z + 4196951985416 = 2 * (3012581722464 * z + 2098475992708) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T22 : ∀ z : ℕ, CollatzConjecture.shortcutStep (3012581722464 * z + 2098475992708) = 1506290861232 * z + 1049237996354 := by
    intro z
    have hev : Even (3012581722464 * z + 2098475992708) := by
      have hm : (3012581722464 * z + 2098475992708) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 3012581722464 * z + 2098475992708 = 2 * (1506290861232 * z + 1049237996354) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T23 : ∀ z : ℕ, CollatzConjecture.shortcutStep (1506290861232 * z + 1049237996354) = 753145430616 * z + 524618998177 := by
    intro z
    have hev : Even (1506290861232 * z + 1049237996354) := by
      have hm : (1506290861232 * z + 1049237996354) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 1506290861232 * z + 1049237996354 = 2 * (753145430616 * z + 524618998177) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T24 : ∀ z : ℕ, CollatzConjecture.shortcutStep (753145430616 * z + 524618998177) = 1129718145924 * z + 786928497266 := by
    intro z
    have hodd : Odd (753145430616 * z + 524618998177) := by
      have hm : (753145430616 * z + 524618998177) % 2 = 1 := by omega
      exact Nat.odd_iff.mpr hm
    have hne : ¬ Even (753145430616 * z + 524618998177) := by
      rintro ⟨r, hr⟩
      obtain ⟨k, hk⟩ := hodd
      omega
    unfold CollatzConjecture.shortcutStep
    rw [if_neg hne, show 3 * (753145430616 * z + 524618998177) + 1 = 2 * (1129718145924 * z + 786928497266) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T25 : ∀ z : ℕ, CollatzConjecture.shortcutStep (1129718145924 * z + 786928497266) = 564859072962 * z + 393464248633 := by
    intro z
    have hev : Even (1129718145924 * z + 786928497266) := by
      have hm : (1129718145924 * z + 786928497266) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hm
    unfold CollatzConjecture.shortcutStep
    rw [if_pos hev, show 1129718145924 * z + 786928497266 = 2 * (564859072962 * z + 393464248633) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have T26 : ∀ z : ℕ, CollatzConjecture.shortcutStep (564859072962 * z + 393464248633) = 847288609443 * z + 590196372950 := by
    intro z
    have hodd : Odd (564859072962 * z + 393464248633) := by
      have hm : (564859072962 * z + 393464248633) % 2 = 1 := by omega
      exact Nat.odd_iff.mpr hm
    have hne : ¬ Even (564859072962 * z + 393464248633) := by
      rintro ⟨r, hr⟩
      obtain ⟨k, hk⟩ := hodd
      omega
    unfold CollatzConjecture.shortcutStep
    rw [if_neg hne, show 3 * (564859072962 * z + 393464248633) + 1 = 2 * (847288609443 * z + 590196372950) from by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  rw [show (27:ℕ) = 26+1 from rfl, Function.iterate_succ_apply, T0, show (26:ℕ) = 25+1 from rfl, Function.iterate_succ_apply, T1, show (25:ℕ) = 24+1 from rfl, Function.iterate_succ_apply, T2, show (24:ℕ) = 23+1 from rfl, Function.iterate_succ_apply, T3, show (23:ℕ) = 22+1 from rfl, Function.iterate_succ_apply, T4, show (22:ℕ) = 21+1 from rfl, Function.iterate_succ_apply, T5, show (21:ℕ) = 20+1 from rfl, Function.iterate_succ_apply, T6, show (20:ℕ) = 19+1 from rfl, Function.iterate_succ_apply, T7, show (19:ℕ) = 18+1 from rfl, Function.iterate_succ_apply, T8, show (18:ℕ) = 17+1 from rfl, Function.iterate_succ_apply, T9, show (17:ℕ) = 16+1 from rfl, Function.iterate_succ_apply, T10, show (16:ℕ) = 15+1 from rfl, Function.iterate_succ_apply, T11, show (15:ℕ) = 14+1 from rfl, Function.iterate_succ_apply, T12, show (14:ℕ) = 13+1 from rfl, Function.iterate_succ_apply, T13, show (13:ℕ) = 12+1 from rfl, Function.iterate_succ_apply, T14, show (12:ℕ) = 11+1 from rfl, Function.iterate_succ_apply, T15, show (11:ℕ) = 10+1 from rfl, Function.iterate_succ_apply, T16, show (10:ℕ) = 9+1 from rfl, Function.iterate_succ_apply, T17, show (9:ℕ) = 8+1 from rfl, Function.iterate_succ_apply, T18, show (8:ℕ) = 7+1 from rfl, Function.iterate_succ_apply, T19, show (7:ℕ) = 6+1 from rfl, Function.iterate_succ_apply, T20, show (6:ℕ) = 5+1 from rfl, Function.iterate_succ_apply, T21, show (5:ℕ) = 4+1 from rfl, Function.iterate_succ_apply, T22, show (4:ℕ) = 3+1 from rfl, Function.iterate_succ_apply, T23, show (3:ℕ) = 2+1 from rfl, Function.iterate_succ_apply, T24, show (2:ℕ) = 1+1 from rfl, Function.iterate_succ_apply, T25, show (1:ℕ) = 0+1 from rfl, Function.iterate_succ_apply, T26, Function.iterate_zero_apply]

theorem foot_B3 (z : ℕ) : CollatzConjecture.Row314FootRank.Foot (253613523861504 * z + 176659735827250) := by
  refine ⟨CollatzConjecture.Row314FootRank.b243_97,
    CollatzConjecture.Row314FootRank.CompanionBook.of243_97,
    ⟨⟨105698098, 75497472⟩, 23, false⟩, ?_, ?_⟩
  · rw [show CollatzConjecture.Row314FootRank.b243_97 = [⟨⟨105698098,75497472⟩,23,false⟩] from rfl]; exact List.mem_cons_self
  · dsimp only
    omega


theorem foot_D3 (z : ℕ) : CollatzConjecture.Row314FootRank.Foot (213986410758144 * z + 149056652104498) := by
  refine ⟨CollatzConjecture.Row314FootRank.b243_97,
    CollatzConjecture.Row314FootRank.CompanionBook.of243_97,
    ⟨⟨105698098, 75497472⟩, 23, false⟩, ?_, ?_⟩
  · rw [show CollatzConjecture.Row314FootRank.b243_97 = [⟨⟨105698098,75497472⟩,23,false⟩] from rfl]; exact List.mem_cons_self
  · dsimp only
    omega


theorem not_raised_B3 (z : ℕ) :
    ¬ CollatzConjecture.Row314OwnThreeFourFive.Raised (253613523861504 * z + 176659735827250) := by
  unfold CollatzConjecture.Row314OwnThreeFourFive.Raised
  simp only [not_or]
  exact ⟨by omega, by omega, by omega, by omega⟩


theorem not_raised_D3 (z : ℕ) :
    ¬ CollatzConjecture.Row314OwnThreeFourFive.Raised (213986410758144 * z + 149056652104498) := by
  unfold CollatzConjecture.Row314OwnThreeFourFive.Raised
  simp only [not_or]
  exact ⟨by omega, by omega, by omega, by omega⟩


theorem not_called_3 (z : ℕ) :
    ¬ CollatzConjecture.Row314FootCallerCheap.Called (253613523861504 * z + 176659735827250) := by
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

theorem not_interior_3 (z : ℕ) :
    ¬ CollatzConjecture.Row314JointInterior.Donors (253613523861504 * z + 176659735827250) := by
  intro hdon
  obtain ⟨rs, hp, rec, hr, hmod⟩ := hdon
  cases hp with
  | b4608_1202Path =>
      rw [show CollatzConjecture.Row314JointInterior.b4608_1202 = [⟨⟨⟨1687762,746496⟩,10,false⟩,some (CollatzConjecture.Row314FootInterior.sponsorAt .of81_28 1 (by decide +kernel))⟩,⟨⟨⟨699159234610,309237645312⟩,35,false⟩,none⟩,⟨⟨⟨6913073458,3057647616⟩,22,false⟩,none⟩,⟨⟨⟨21848725810,9663676416⟩,30,true⟩,none⟩,⟨⟨⟨995482570546,440301256704⟩,26,false⟩,none⟩,⟨⟨⟨9438649558066,4174708211712⟩,34,false⟩,none⟩,⟨⟨⟨169895691998002,75144747810816⟩,35,false⟩,none⟩,⟨⟨⟨15927721124914,7044820107264⟩,30,true⟩,none⟩,⟨⟨⟨4719324777778,2087354105856⟩,33,false⟩,none⟩,⟨⟨⟨28315948667698,12524124635136⟩,34,false⟩,none⟩,⟨⟨⟨322536352799026,142657607172096⟩,28,true⟩,none⟩,⟨⟨⟨382265307021106,169075682574336⟩,33,true⟩,none⟩,⟨⟨⟨6719507350066,2972033482752⟩,24,false⟩,none⟩,⟨⟨⟨84947846005810,37572373905408⟩,34,true⟩,none⟩,⟨⟨⟨32773088818,14495514624⟩,29,true⟩,none⟩,⟨⟨⟨47783163635506,21134460321792⟩,30,false⟩,none⟩,⟨⟨⟨56631897642034,25048249270272⟩,35,false⟩,none⟩,⟨⟨⟨18877299213106,8349416423424⟩,35,false⟩,none⟩,⟨⟨⟨2654620201522,1174136684544⟩,29,true⟩,none⟩,⟨⟨⟨2097477688114,927712935936⟩,35,false⟩,none⟩,⟨⟨⟨1327310099506,587068342272⟩,28,true⟩,none⟩,⟨⟨⟨43697451826,19327352832⟩,31,true⟩,none⟩] from rfl] at hr
      fin_cases hr
      · change (253613523861504 * z + 176659735827250) % 746496 = 1687762 % 746496 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 309237645312 = 699159234610 % 309237645312 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 3057647616 = 6913073458 % 3057647616 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 9663676416 = 21848725810 % 9663676416 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 440301256704 = 995482570546 % 440301256704 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 4174708211712 = 9438649558066 % 4174708211712 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 75144747810816 = 169895691998002 % 75144747810816 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 7044820107264 = 15927721124914 % 7044820107264 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 2087354105856 = 4719324777778 % 2087354105856 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 12524124635136 = 28315948667698 % 12524124635136 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 142657607172096 = 322536352799026 % 142657607172096 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 169075682574336 = 382265307021106 % 169075682574336 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 2972033482752 = 6719507350066 % 2972033482752 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 37572373905408 = 84947846005810 % 37572373905408 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 14495514624 = 32773088818 % 14495514624 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 21134460321792 = 47783163635506 % 21134460321792 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 25048249270272 = 56631897642034 % 25048249270272 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 8349416423424 = 18877299213106 % 8349416423424 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 1174136684544 = 2654620201522 % 1174136684544 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 927712935936 = 2097477688114 % 927712935936 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 587068342272 = 1327310099506 % 587068342272 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 19327352832 = 43697451826 % 19327352832 at hmod; omega
  | b4608_2738Path =>
      rw [show CollatzConjecture.Row314JointInterior.b4608_2738 = [⟨⟨⟨1936594,746496⟩,10,false⟩,some (CollatzConjecture.Row314FootInterior.sponsorAt .of81_28 1 (by decide +kernel))⟩,⟨⟨⟨21152772658,8153726976⟩,25,true⟩,none⟩,⟨⟨⟨601678870066,231928233984⟩,33,true⟩,none⟩,⟨⟨⟨64981317973042,25048249270272⟩,35,true⟩,none⟩,⟨⟨⟨61681485420082,23776267862016⟩,27,false⟩,none⟩,⟨⟨⟨50139905842,19327352832⟩,31,true⟩,none⟩] from rfl] at hr
      fin_cases hr
      · change (253613523861504 * z + 176659735827250) % 746496 = 1936594 % 746496 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 8153726976 = 21152772658 % 8153726976 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 231928233984 = 601678870066 % 231928233984 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 25048249270272 = 64981317973042 % 25048249270272 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 23776267862016 = 61681485420082 % 23776267862016 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 19327352832 = 50139905842 % 19327352832 at hmod; omega
  | b13824_178Path =>
      rw [show CollatzConjecture.Row314JointInterior.b13824_178 = [⟨⟨⟨2268370,2239488⟩,10,false⟩,some (CollatzConjecture.Row314FootInterior.sponsorAt .of81_28 1 (by decide +kernel))⟩,⟨⟨⟨19576613170,19327352832⟩,31,true⟩,none⟩,⟨⟨⟨1057137117490,1043677052928⟩,32,false⟩,none⟩,⟨⟨⟨528568558642,521838526464⟩,31,false⟩,none⟩,⟨⟨⟨3010363119154,2972033482752⟩,24,true⟩,none⟩,⟨⟨⟨39153226546,38654705664⟩,32,true⟩,none⟩] from rfl] at hr
      fin_cases hr
      · change (253613523861504 * z + 176659735827250) % 2239488 = 2268370 % 2239488 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 19327352832 = 19576613170 % 19327352832 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 1043677052928 = 1057137117490 % 1043677052928 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 521838526464 = 528568558642 % 521838526464 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 2972033482752 = 3010363119154 % 2972033482752 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 38654705664 = 39153226546 % 38654705664 at hmod; omega
  | b13824_10930Path =>
      rw [show CollatzConjecture.Row314JointInterior.b13824_10930 = [⟨⟨⟨6249682,2239488⟩,10,false⟩,some (CollatzConjecture.Row314FootInterior.sponsorAt .of81_28 1 (by decide +kernel))⟩,⟨⟨⟨862981613362,309237645312⟩,35,false⟩,none⟩,⟨⟨⟨2184422208562,782757789696⟩,30,false⟩,none⟩,⟨⟨⟨26213066502706,9393093476352⟩,32,false⟩,none⟩,⟨⟨⟨33175912292146,11888133931008⟩,26,false⟩,none⟩,⟨⟨⟨431490806578,154618822656⟩,34,true⟩,none⟩] from rfl] at hr
      fin_cases hr
      · change (253613523861504 * z + 176659735827250) % 2239488 = 6249682 % 2239488 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 309237645312 = 862981613362 % 309237645312 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 782757789696 = 2184422208562 % 782757789696 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 9393093476352 = 26213066502706 % 9393093476352 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 11888133931008 = 33175912292146 % 11888133931008 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 154618822656 = 431490806578 % 154618822656 at hmod; omega
  | b13824_12466Path =>
      rw [show CollatzConjecture.Row314JointInterior.b13824_12466 = [⟨⟨⟨6498514,2239488⟩,10,false⟩,some (CollatzConjecture.Row314FootInterior.sponsorAt .of81_28 1 (by decide +kernel))⟩,⟨⟨⟨13628371930930,4696546738176⟩,31,false⟩,none⟩,⟨⟨⟨23660367922,8153726976⟩,25,false⟩,none⟩,⟨⟨⟨897341361202,309237645312⟩,35,true⟩,none⟩] from rfl] at hr
      fin_cases hr
      · change (253613523861504 * z + 176659735827250) % 2239488 = 6498514 % 2239488 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 4696546738176 = 13628371930930 % 4696546738176 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 8153726976 = 23660367922 % 8153726976 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 309237645312 = 897341361202 % 309237645312 at hmod; omega
  | b13824_11442Path =>
      rw [show CollatzConjecture.Row314JointInterior.b13824_11442 = [⟨⟨⟨6332626,2239488⟩,10,false⟩,some (CollatzConjecture.Row314FootInterior.sponsorAt .of81_28 1 (by decide +kernel))⟩,⟨⟨⟨1967478423346,695784701952⟩,33,false⟩,none⟩,⟨⟨⟨4084369924932658,1444408272617472⟩,25,false⟩,none⟩,⟨⟨⟨268929706991410,95105071448064⟩,29,true⟩,none⟩,⟨⟨⟨1912389027471154,676302730297344⟩,35,false⟩,none⟩,⟨⟨⟨1434291770603314,507227047723008⟩,33,false⟩,none⟩,⟨⟨⟨119524314216754,42268920643584⟩,31,true⟩,none⟩,⟨⟨⟨1660059919666,587068342272⟩,28,true⟩,none⟩,⟨⟨⟨983739211570,347892350976⟩,32,false⟩,none⟩,⟨⟨⟨11804870538802,4174708211712⟩,34,false⟩,none⟩,⟨⟨⟨491869605682,173946175488⟩,31,true⟩,none⟩,⟨⟨⟨163956535858,57982058496⟩,31,false⟩,none⟩,⟨⟨⟨13663044658,4831838208⟩,29,true⟩,none⟩] from rfl] at hr
      fin_cases hr
      · change (253613523861504 * z + 176659735827250) % 2239488 = 6332626 % 2239488 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 695784701952 = 1967478423346 % 695784701952 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 1444408272617472 = 4084369924932658 % 1444408272617472 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 95105071448064 = 268929706991410 % 95105071448064 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 676302730297344 = 1912389027471154 % 676302730297344 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 507227047723008 = 1434291770603314 % 507227047723008 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 42268920643584 = 119524314216754 % 42268920643584 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 587068342272 = 1660059919666 % 587068342272 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 347892350976 = 983739211570 % 347892350976 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 4174708211712 = 11804870538802 % 4174708211712 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 173946175488 = 491869605682 % 173946175488 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 57982058496 = 163956535858 % 57982058496 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 4831838208 = 13663044658 % 4831838208 at hmod; omega
  | b13824_12978Path =>
      rw [show CollatzConjecture.Row314JointInterior.b13824_12978 = [⟨⟨⟨6581458,2239488⟩,10,false⟩,some (CollatzConjecture.Row314FootInterior.sponsorAt .of81_28 1 (by decide +kernel))⟩,⟨⟨⟨71887073842,24461180928⟩,25,true⟩,none⟩,⟨⟨⟨1022393940274,347892350976⟩,32,true⟩,none⟩,⟨⟨⟨4089575761714,1391569403904⟩,34,true⟩,none⟩,⟨⟨⟨24537454645042,8349416423424⟩,35,false⟩,none⟩,⟨⟨⟨908794612018,309237645312⟩,35,false⟩,none⟩] from rfl] at hr
      fin_cases hr
      · change (253613523861504 * z + 176659735827250) % 2239488 = 6581458 % 2239488 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 24461180928 = 71887073842 % 24461180928 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 347892350976 = 1022393940274 % 347892350976 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 1391569403904 = 4089575761714 % 1391569403904 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 8349416423424 = 24537454645042 % 8349416423424 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 309237645312 = 908794612018 % 309237645312 at hmod; omega
  | b13824_4274Path =>
      rw [show CollatzConjecture.Row314JointInterior.b13824_4274 = [⟨⟨⟨5171410,2239488⟩,10,false⟩,some (CollatzConjecture.Row314FootInterior.sponsorAt .of81_28 1 (by decide +kernel))⟩,⟨⟨⟨56485589554,24461180928⟩,25,true⟩,none⟩,⟨⟨⟨200837652274,86973087744⟩,30,true⟩,none⟩,⟨⟨⟨401675307058,173946175488⟩,31,true⟩,none⟩,⟨⟨⟨2142268305202,927712935936⟩,35,true⟩,none⟩,⟨⟨⟨10845233289010,4696546738176⟩,31,false⟩,none⟩,⟨⟨⟨267783537970,115964116992⟩,32,false⟩,none⟩,⟨⟨⟨28920622090546,12524124635136⟩,34,true⟩,none⟩,⟨⟨⟨11157647410,4831838208⟩,29,true⟩,none⟩] from rfl] at hr
      fin_cases hr
      · change (253613523861504 * z + 176659735827250) % 2239488 = 5171410 % 2239488 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 24461180928 = 56485589554 % 24461180928 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 86973087744 = 200837652274 % 86973087744 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 173946175488 = 401675307058 % 173946175488 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 927712935936 = 2142268305202 % 927712935936 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 4696546738176 = 10845233289010 % 4696546738176 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 115964116992 = 267783537970 % 115964116992 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 12524124635136 = 28920622090546 % 12524124635136 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 4831838208 = 11157647410 % 4831838208 at hmod; omega
  | b13824_8882Path =>
      rw [show CollatzConjecture.Row314JointInterior.b13824_8882 = [⟨⟨⟨5917906,2239488⟩,10,false⟩,some (CollatzConjecture.Row314FootInterior.sponsorAt .of81_28 1 (by decide +kernel))⟩,⟨⟨⟨28728585010,10871635968⟩,27,true⟩,none⟩,⟨⟨⟨3677258870578,1391569403904⟩,34,false⟩,none⟩,⟨⟨⟨817168637746,309237645312⟩,35,true⟩,none⟩] from rfl] at hr
      fin_cases hr
      · change (253613523861504 * z + 176659735827250) % 2239488 = 5917906 % 2239488 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 10871635968 = 28728585010 % 10871635968 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 1391569403904 = 3677258870578 % 1391569403904 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 309237645312 = 817168637746 % 309237645312 at hmod; omega
  | b41472_18610Path =>
      rw [show CollatzConjecture.Row314JointInterior.b41472_18610 = [⟨⟨⟨831932722,339738624⟩,22,false⟩,none⟩,⟨⟨⟨10222789374514,4174708211712⟩,34,true⟩,none⟩,⟨⟨⟨7667092030258,3131031158784⟩,32,false⟩,none⟩,⟨⟨⟨378621828658,154618822656⟩,34,true⟩,none⟩] from rfl] at hr
      fin_cases hr
      · change (253613523861504 * z + 176659735827250) % 339738624 = 831932722 % 339738624 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 4174708211712 = 10222789374514 % 4174708211712 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 3131031158784 = 7667092030258 % 3131031158784 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 154618822656 = 378621828658 % 154618822656 at hmod; omega
  | b41472_9394Path =>
      rw [show CollatzConjecture.Row314JointInterior.b41472_9394 = [⟨⟨⟨8240338,6718464⟩,10,false⟩,some (CollatzConjecture.Row314FootInterior.sponsorAt .of81_28 1 (by decide +kernel))⟩,⟨⟨⟨284464880434,231928233984⟩,33,false⟩,none⟩,⟨⟨⟨455657734450,371504185344⟩,21,true⟩,none⟩,⟨⟨⟨23041655313202,18786186952704⟩,33,true⟩,none⟩,⟨⟨⟨33752424754,27518828544⟩,22,false⟩,none⟩,⟨⟨⟨1280091958066,1043677052928⟩,32,false⟩,none⟩,⟨⟨⟨47410813234,38654705664⟩,32,false⟩,none⟩] from rfl] at hr
      fin_cases hr
      · change (253613523861504 * z + 176659735827250) % 6718464 = 8240338 % 6718464 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 231928233984 = 284464880434 % 231928233984 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 371504185344 = 455657734450 % 371504185344 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 18786186952704 = 23041655313202 % 18786186952704 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 27518828544 = 33752424754 % 27518828544 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 1043677052928 = 1280091958066 % 1043677052928 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 38654705664 = 47410813234 % 38654705664 at hmod; omega
  | b41472_23218Path =>
      rw [show CollatzConjecture.Row314JointInterior.b41472_23218 = [⟨⟨⟨10479826,6718464⟩,10,false⟩,some (CollatzConjecture.Row314FootInterior.sponsorAt .of81_28 1 (by decide +kernel))⟩,⟨⟨⟨21977788354354,14089640214528⟩,31,false⟩,none⟩,⟨⟨⟨1831482362674,1174136684544⟩,29,false⟩,none⟩,⟨⟨⟨43955576704306,28179280429056⟩,32,false⟩,none⟩,⟨⟨⟨93877779543346,60183678025728⟩,22,false⟩,none⟩,⟨⟨⟨2670301284788530,1711891286065152⟩,30,true⟩,none⟩,⟨⟨⟨915741181234,587068342272⟩,28,false⟩,none⟩,⟨⟨⟨6181252973362,3962711310336⟩,26,true⟩,none⟩,⟨⟨⟨457870590514,293534171136⟩,27,false⟩,none⟩,⟨⟨⟨120591431218,77309411328⟩,33,false⟩,none⟩] from rfl] at hr
      fin_cases hr
      · change (253613523861504 * z + 176659735827250) % 6718464 = 10479826 % 6718464 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 14089640214528 = 21977788354354 % 14089640214528 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 1174136684544 = 1831482362674 % 1174136684544 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 28179280429056 = 43955576704306 % 28179280429056 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 60183678025728 = 93877779543346 % 60183678025728 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 1711891286065152 = 2670301284788530 % 1711891286065152 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 587068342272 = 915741181234 % 587068342272 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 3962711310336 = 6181252973362 % 3962711310336 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 293534171136 = 457870590514 % 293534171136 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 77309411328 = 120591431218 % 77309411328 at hmod; omega
  | b41472_37042Path =>
      rw [show CollatzConjecture.Row314JointInterior.b41472_37042 = [⟨⟨⟨571723570,301989888⟩,25,false⟩,none⟩] from rfl] at hr
      fin_cases hr
      · change (253613523861504 * z + 176659735827250) % 301989888 = 571723570 % 301989888 at hmod; omega
  | b41472_1714Path =>
      rw [show CollatzConjecture.Row314JointInterior.b41472_1714 = [⟨⟨⟨13714642,6718464⟩,10,false⟩,some (CollatzConjecture.Row314FootInterior.sponsorAt .of81_28 1 (by decide +kernel))⟩,⟨⟨⟨299600925490,146767085568⟩,26,false⟩,none⟩,⟨⟨⟨8521981880626,4174708211712⟩,34,false⟩,none⟩,⟨⟨⟨25565945637682,12524124635136⟩,34,false⟩,none⟩,⟨⟨⟨38348918456626,18786186952704⟩,33,true⟩,none⟩,⟨⟨⟨17043963763762,8349416423424⟩,35,true⟩,none⟩,⟨⟨⟨3195743205682,1565515579392⟩,31,false⟩,none⟩,⟨⟨⟨97070699874610,47552535724032⟩,28,true⟩,none⟩,⟨⟨⟨12782972823346,6262062317568⟩,33,true⟩,none⟩,⟨⟨⟨1420330314034,695784701952⟩,33,true⟩,none⟩,⟨⟨⟨5681321358130,2783138807808⟩,35,false⟩,none⟩,⟨⟨⟨690280544636722,338151365148672⟩,34,false⟩,none⟩,⟨⟨⟨345140272318258,169075682574336⟩,33,false⟩,none⟩,⟨⟨⟨230093514878770,112717121716224⟩,34,false⟩,none⟩,⟨⟨⟨315628964146,154618822656⟩,34,true⟩,none⟩] from rfl] at hr
      fin_cases hr
      · change (253613523861504 * z + 176659735827250) % 6718464 = 13714642 % 6718464 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 146767085568 = 299600925490 % 146767085568 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 4174708211712 = 8521981880626 % 4174708211712 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 12524124635136 = 25565945637682 % 12524124635136 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 18786186952704 = 38348918456626 % 18786186952704 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 8349416423424 = 17043963763762 % 8349416423424 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 1565515579392 = 3195743205682 % 1565515579392 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 47552535724032 = 97070699874610 % 47552535724032 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 6262062317568 = 12782972823346 % 6262062317568 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 695784701952 = 1420330314034 % 695784701952 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 2783138807808 = 5681321358130 % 2783138807808 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 338151365148672 = 690280544636722 % 338151365148672 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 169075682574336 = 345140272318258 % 169075682574336 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 112717121716224 = 230093514878770 % 112717121716224 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 154618822656 = 315628964146 % 154618822656 at hmod; omega
  | b41472_15538Path =>
      rw [show CollatzConjecture.Row314JointInterior.b41472_15538 = [⟨⟨⟨34422054706,14495514624⟩,29,false⟩,none⟩,⟨⟨⟨5576372863282,2348273369088⟩,30,false⟩,none⟩,⟨⟨⟨4956775879474,2087354105856⟩,33,true⟩,none⟩,⟨⟨⟨66916474391602,28179280429056⟩,32,false⟩,none⟩,⟨⟨⟨21172790725426,8916100448256⟩,24,false⟩,none⟩,⟨⟨⟨19827103523122,8349416423424⟩,35,true⟩,none⟩,⟨⟨⟨10586395362610,4458050224128⟩,23,true⟩,none⟩,⟨⟨⟨112921550534962,47552535724032⟩,28,false⟩,none⟩,⟨⟨⟨59481310569778,25048249270272⟩,35,true⟩,none⟩,⟨⟨⟨1652258621746,695784701952⟩,33,false⟩,none⟩,⟨⟨⟨9913551729202,4174708211712⟩,34,false⟩,none⟩,⟨⟨⟨4956775861042,2087354105856⟩,33,false⟩,none⟩,⟨⟨⟨401498844760882,169075682574336⟩,33,false⟩,none⟩,⟨⟨⟨602248267141426,253613523861504⟩,32,false⟩,none⟩,⟨⟨⟨535331793014578,225434243432448⟩,35,true⟩,none⟩,⟨⟨⟨59481310334770,25048249270272⟩,35,true⟩,none⟩,⟨⟨⟨183584291122,77309411328⟩,33,false⟩,none⟩] from rfl] at hr
      fin_cases hr
      · change (253613523861504 * z + 176659735827250) % 14495514624 = 34422054706 % 14495514624 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 2348273369088 = 5576372863282 % 2348273369088 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 2087354105856 = 4956775879474 % 2087354105856 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 28179280429056 = 66916474391602 % 28179280429056 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 8916100448256 = 21172790725426 % 8916100448256 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 8349416423424 = 19827103523122 % 8349416423424 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 4458050224128 = 10586395362610 % 4458050224128 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 47552535724032 = 112921550534962 % 47552535724032 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 25048249270272 = 59481310569778 % 25048249270272 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 695784701952 = 1652258621746 % 695784701952 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 4174708211712 = 9913551729202 % 4174708211712 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 2087354105856 = 4956775861042 % 2087354105856 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 169075682574336 = 401498844760882 % 169075682574336 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 253613523861504 = 602248267141426 % 253613523861504 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 225434243432448 = 535331793014578 % 225434243432448 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 25048249270272 = 59481310334770 % 25048249270272 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 77309411328 = 183584291122 % 77309411328 at hmod; omega
  | b41472_17074Path =>
      rw [show CollatzConjecture.Row314JointInterior.b41472_17074 = [⟨⟨⟨16202962,6718464⟩,10,false⟩,some (CollatzConjecture.Row314FootInterior.sponsorAt .of81_28 1 (by decide +kernel))⟩,⟨⟨⟨33980074463026,14089640214528⟩,31,false⟩,none⟩,⟨⟨⟨559342789426,231928233984⟩,33,false⟩,none⟩,⟨⟨⟨90613531887922,37572373905408⟩,34,true⟩,none⟩,⟨⟨⟨372895192882,154618822656⟩,34,true⟩,none⟩] from rfl] at hr
      fin_cases hr
      · change (253613523861504 * z + 176659735827250) % 6718464 = 16202962 % 6718464 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 14089640214528 = 33980074463026 % 14089640214528 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 231928233984 = 559342789426 % 231928233984 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 37572373905408 = 90613531887922 % 37572373905408 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 154618822656 = 372895192882 % 154618822656 at hmod; omega
  | b41472_7858Path =>
      rw [show CollatzConjecture.Row314JointInterior.b41472_7858 = [⟨⟨⟨7991506,6718464⟩,10,false⟩,some (CollatzConjecture.Row314FootInterior.sponsorAt .of81_28 1 (by decide +kernel))⟩,⟨⟨⟨1241437270834,1043677052928⟩,32,false⟩,none⟩,⟨⟨⟨33518806313266,28179280429056⟩,32,true⟩,none⟩,⟨⟨⟨67037612626738,56358560858112⟩,33,true⟩,none⟩,⟨⟨⟨33518806308658,28179280429056⟩,32,false⟩,none⟩,⟨⟨⟨8379701577010,7044820107264⟩,30,false⟩,none⟩,⟨⟨⟨3724311808306,3131031158784⟩,32,false⟩,none⟩,⟨⟨⟨1862155904050,1565515579392⟩,31,false⟩,none⟩,⟨⟨⟨10605559797298,8916100448256⟩,24,true⟩,none⟩,⟨⟨⟨22989579058,19327352832⟩,31,true⟩,none⟩] from rfl] at hr
      fin_cases hr
      · change (253613523861504 * z + 176659735827250) % 6718464 = 7991506 % 6718464 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 1043677052928 = 1241437270834 % 1043677052928 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 28179280429056 = 33518806313266 % 28179280429056 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 56358560858112 = 67037612626738 % 56358560858112 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 28179280429056 = 33518806308658 % 28179280429056 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 7044820107264 = 8379701577010 % 7044820107264 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 3131031158784 = 3724311808306 % 3131031158784 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 1565515579392 = 1862155904050 % 1565515579392 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 8916100448256 = 10605559797298 % 8916100448256 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 19327352832 = 22989579058 % 19327352832 at hmod; omega
  | b41472_21682Path =>
      rw [show CollatzConjecture.Row314JointInterior.b41472_21682 = [⟨⟨⟨16949458,6718464⟩,10,false⟩,some (CollatzConjecture.Row314FootInterior.sponsorAt .of81_28 1 (by decide +kernel))⟩,⟨⟨⟨2633006674738,1043677052928⟩,32,false⟩,none⟩,⟨⟨⟨189576480584242,75144747810816⟩,35,true⟩,none⟩,⟨⟨⟨71091180214066,28179280429056⟩,32,false⟩,none⟩,⟨⟨⟨17772795053362,7044820107264⟩,30,false⟩,none⟩,⟨⟨⟨833099767858,330225942528⟩,24,false⟩,none⟩,⟨⟨⟨15355694921167666,6086724572676096⟩,35,false⟩,none⟩,⟨⟨⟨3838923730291762,1521681143169024⟩,33,true⟩,none⟩,⟨⟨⟨189576480508210,75144747810816⟩,35,true⟩,none⟩,⟨⟨⟨7021351129906,2783138807808⟩,35,true⟩,none⟩,⟨⟨⟨3047461426,1207959552⟩,27,true⟩,none⟩] from rfl] at hr
      fin_cases hr
      · change (253613523861504 * z + 176659735827250) % 6718464 = 16949458 % 6718464 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 1043677052928 = 2633006674738 % 1043677052928 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 75144747810816 = 189576480584242 % 75144747810816 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 28179280429056 = 71091180214066 % 28179280429056 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 7044820107264 = 17772795053362 % 7044820107264 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 330225942528 = 833099767858 % 330225942528 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 6086724572676096 = 15355694921167666 % 6086724572676096 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 1521681143169024 = 3838923730291762 % 1521681143169024 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 75144747810816 = 189576480508210 % 75144747810816 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 2783138807808 = 7021351129906 % 2783138807808 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 1207959552 = 3047461426 % 1207959552 at hmod; omega
  | b41472_35506Path =>
      rw [show CollatzConjecture.Row314JointInterior.b41472_35506 = [⟨⟨⟨19188946,6718464⟩,10,false⟩,some (CollatzConjecture.Row314FootInterior.sponsorAt .of81_28 1 (by decide +kernel))⟩,⟨⟨⟨2980899025714,1043677052928⟩,32,false⟩,none⟩,⟨⟨⟨214624729854514,75144747810816⟩,35,true⟩,none⟩,⟨⟨⟨80484273690418,28179280429056⟩,32,false⟩,none⟩,⟨⟨⟨20121068422450,7044820107264⟩,30,false⟩,none⟩,⟨⟨⟨8942697072946,3131031158784⟩,32,false⟩,none⟩,⟨⟨⟨4471348536370,1565515579392⟩,31,false⟩,none⟩,⟨⟨⟨965811283856434,338151365148672⟩,34,true⟩,none⟩,⟨⟨⟨76397181633586,26748301344768⟩,24,true⟩,none⟩,⟨⟨⟨883229340466,309237645312⟩,35,true⟩,none⟩] from rfl] at hr
      fin_cases hr
      · change (253613523861504 * z + 176659735827250) % 6718464 = 19188946 % 6718464 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 1043677052928 = 2980899025714 % 1043677052928 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 75144747810816 = 214624729854514 % 75144747810816 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 28179280429056 = 80484273690418 % 28179280429056 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 7044820107264 = 20121068422450 % 7044820107264 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 3131031158784 = 8942697072946 % 3131031158784 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 1565515579392 = 4471348536370 % 1565515579392 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 338151365148672 = 965811283856434 % 338151365148672 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 26748301344768 = 76397181633586 % 26748301344768 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 309237645312 = 883229340466 % 309237645312 at hmod; omega
  | b41472_28338Path =>
      rw [show CollatzConjecture.Row314JointInterior.b41472_28338 = [⟨⟨⟨1620665650,603979776⟩,26,false⟩,none⟩,⟨⟨⟨2489342584114,927712935936⟩,35,false⟩,none⟩,⟨⟨⟨103722607666,38654705664⟩,32,true⟩,none⟩,⟨⟨⟨700127605810,260919263232⟩,30,true⟩,none⟩,⟨⟨⟨3241331506,1207959552⟩,27,true⟩,none⟩] from rfl] at hr
      fin_cases hr
      · change (253613523861504 * z + 176659735827250) % 603979776 = 1620665650 % 603979776 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 927712935936 = 2489342584114 % 927712935936 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 38654705664 = 103722607666 % 38654705664 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 260919263232 = 700127605810 % 260919263232 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 1207959552 = 3241331506 % 1207959552 at hmod; omega
  | b41472_16050Path =>
      rw [show CollatzConjecture.Row314JointInterior.b41472_16050 = [⟨⟨⟨16037074,6718464⟩,10,false⟩,some (CollatzConjecture.Row314FootInterior.sponsorAt .of81_28 1 (by decide +kernel))⟩,⟨⟨⟨738154883890,309237645312⟩,35,true⟩,none⟩,⟨⟨⟨1107232325938,463856467968⟩,34,true⟩,none⟩] from rfl] at hr
      fin_cases hr
      · change (253613523861504 * z + 176659735827250) % 6718464 = 16037074 % 6718464 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 309237645312 = 738154883890 % 309237645312 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 463856467968 = 1107232325938 % 463856467968 at hmod; omega
  | b41472_29874Path =>
      rw [show CollatzConjecture.Row314JointInterior.b41472_29874 = [⟨⟨⟨105154264882,38654705664⟩,32,false⟩,none⟩,⟨⟨⟨102209945462578,37572373905408⟩,34,false⟩,none⟩,⟨⟨⟨1197772798258,440301256704⟩,26,false⟩,none⟩,⟨⟨⟨88723910962,32614907904⟩,27,true⟩,none⟩,⟨⟨⟨252655199794,92876046336⟩,19,false⟩,none⟩,⟨⟨⟨689917132246834,253613523861504⟩,32,false⟩,none⟩,⟨⟨⟨1164235160666674,427972821516288⟩,28,true⟩,none⟩,⟨⟨⟨204419891035954,75144747810816⟩,35,true⟩,none⟩,⟨⟨⟨798515200306,293534171136⟩,27,false⟩,none⟩,⟨⟨⟨841234120498,309237645312⟩,35,true⟩,none⟩] from rfl] at hr
      fin_cases hr
      · change (253613523861504 * z + 176659735827250) % 38654705664 = 105154264882 % 38654705664 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 37572373905408 = 102209945462578 % 37572373905408 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 440301256704 = 1197772798258 % 440301256704 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 32614907904 = 88723910962 % 32614907904 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 92876046336 = 252655199794 % 92876046336 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 253613523861504 = 689917132246834 % 253613523861504 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 427972821516288 = 1164235160666674 % 427972821516288 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 75144747810816 = 204419891035954 % 75144747810816 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 293534171136 = 798515200306 % 293534171136 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 309237645312 = 841234120498 % 309237645312 at hmod; omega
  | b41472_6834Path =>
      rw [show CollatzConjecture.Row314JointInterior.b41472_6834 = [⟨⟨⟨14544082,6718464⟩,10,false⟩,some (CollatzConjecture.Row314FootInterior.sponsorAt .of81_28 1 (by decide +kernel))⟩,⟨⟨⟨158860161586,73383542784⟩,25,true⟩,none⟩,⟨⟨⟨2259344521522,1043677052928⟩,32,true⟩,none⟩,⟨⟨⟨9037378086706,4174708211712⟩,34,true⟩,none⟩,⟨⟨⟨334717707826,154618822656⟩,34,false⟩,none⟩,⟨⟨⟨81336403030834,37572373905408⟩,34,false⟩,none⟩,⟨⟨⟨40668201515314,18786186952704⟩,33,true⟩,none⟩,⟨⟨⟨18074756228914,8349416423424⟩,35,false⟩,none⟩,⟨⟨⟨6588248645440306,3043362286338048⟩,34,true⟩,none⟩,⟨⟨⟨4518689057074,2087354105856⟩,33,true⟩,none⟩,⟨⟨⟨669435415858,309237645312⟩,35,false⟩,none⟩,⟨⟨⟨564836135986,260919263232⟩,30,true⟩,none⟩,⟨⟨⟨9037378178866,4174708211712⟩,34,false⟩,none⟩,⟨⟨⟨1004153130802,463856467968⟩,34,true⟩,none⟩,⟨⟨⟨366013816256818,169075682574336⟩,33,true⟩,none⟩,⟨⟨⟨669435420466,309237645312⟩,35,true⟩,none⟩] from rfl] at hr
      fin_cases hr
      · change (253613523861504 * z + 176659735827250) % 6718464 = 14544082 % 6718464 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 73383542784 = 158860161586 % 73383542784 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 1043677052928 = 2259344521522 % 1043677052928 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 4174708211712 = 9037378086706 % 4174708211712 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 154618822656 = 334717707826 % 154618822656 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 37572373905408 = 81336403030834 % 37572373905408 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 18786186952704 = 40668201515314 % 18786186952704 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 8349416423424 = 18074756228914 % 8349416423424 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 3043362286338048 = 6588248645440306 % 3043362286338048 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 2087354105856 = 4518689057074 % 2087354105856 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 309237645312 = 669435415858 % 309237645312 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 260919263232 = 564836135986 % 260919263232 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 4174708211712 = 9037378178866 % 4174708211712 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 463856467968 = 1004153130802 % 463856467968 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 169075682574336 = 366013816256818 % 169075682574336 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 309237645312 = 669435420466 % 309237645312 at hmod; omega
  | b41472_3762Path =>
      rw [show CollatzConjecture.Row314JointInterior.b41472_3762 = [⟨⟨⟨323264470834,154618822656⟩,34,false⟩,none⟩,⟨⟨⟨646528939570,309237645312⟩,35,false⟩,none⟩,⟨⟨⟨41942381130802,20061226008576⟩,22,false⟩,none⟩,⟨⟨⟨471319597013554,225434243432448⟩,35,false⟩,none⟩,⟨⟨⟨2013234294274354,962938848411648⟩,26,true⟩,none⟩,⟨⟨⟨4241876373121330,2028908190892032⟩,35,true⟩,none⟩,⟨⟨⟨157106532340018,75144747810816⟩,35,true⟩,none⟩,⟨⟨⟨969793406002,463856467968⟩,34,false⟩,none⟩,⟨⟨⟨17456281306930,8349416423424⟩,35,false⟩,none⟩,⟨⟨⟨176744848232242,84537841287168⟩,32,false⟩,none⟩,⟨⟨⟨6546105489970,3131031158784⟩,32,false⟩,none⟩,⟨⟨⟨706979392915762,338151365148672⟩,34,true⟩,none⟩,⟨⟨⟨4364070326578,2087354105856⟩,33,true⟩,none⟩,⟨⟨⟨1227394777906,587068342272⟩,28,true⟩,none⟩,⟨⟨⟨49709488508722,23776267862016⟩,27,false⟩,none⟩,⟨⟨⟨530234544093490,253613523861504⟩,32,false⟩,none⟩,⟨⟨⟨149128465526578,71328803586048⟩,27,true⟩,none⟩,⟨⟨⟨335539047435058,160489808068608⟩,25,false⟩,none⟩,⟨⟨⟨2182035160882,1043677052928⟩,32,true⟩,none⟩] from rfl] at hr
      fin_cases hr
      · change (253613523861504 * z + 176659735827250) % 154618822656 = 323264470834 % 154618822656 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 309237645312 = 646528939570 % 309237645312 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 20061226008576 = 41942381130802 % 20061226008576 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 225434243432448 = 471319597013554 % 225434243432448 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 962938848411648 = 2013234294274354 % 962938848411648 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 2028908190892032 = 4241876373121330 % 2028908190892032 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 75144747810816 = 157106532340018 % 75144747810816 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 463856467968 = 969793406002 % 463856467968 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 8349416423424 = 17456281306930 % 8349416423424 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 84537841287168 = 176744848232242 % 84537841287168 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 3131031158784 = 6546105489970 % 3131031158784 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 338151365148672 = 706979392915762 % 338151365148672 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 2087354105856 = 4364070326578 % 2087354105856 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 587068342272 = 1227394777906 % 587068342272 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 23776267862016 = 49709488508722 % 23776267862016 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 253613523861504 = 530234544093490 % 253613523861504 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 71328803586048 = 149128465526578 % 71328803586048 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 160489808068608 = 335539047435058 % 160489808068608 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 1043677052928 = 2182035160882 % 1043677052928 at hmod; omega
  | b41472_17586Path =>
      rw [show CollatzConjecture.Row314JointInterior.b41472_17586 = [⟨⟨⟨16285906,6718464⟩,10,false⟩,some (CollatzConjecture.Row314FootInterior.sponsorAt .of81_28 1 (by decide +kernel))⟩,⟨⟨⟨210827287090,86973087744⟩,30,false⟩,none⟩,⟨⟨⟨204924123057970,84537841287168⟩,32,false⟩,none⟩,⟨⟨⟨1383237830642482,570630428688384⟩,30,false⟩,none⟩,⟨⟨⟨2459089476697906,1014454095446016⟩,34,true⟩,none⟩,⟨⟨⟨900545462578,371504185344⟩,21,true⟩,none⟩,⟨⟨⟨45538694009650,18786186952704⟩,33,true⟩,none⟩,⟨⟨⟨66707071282,27518828544⟩,22,false⟩,none⟩,⟨⟨⟨93701016370,38654705664⟩,32,true⟩,none⟩] from rfl] at hr
      fin_cases hr
      · change (253613523861504 * z + 176659735827250) % 6718464 = 16285906 % 6718464 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 86973087744 = 210827287090 % 86973087744 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 84537841287168 = 204924123057970 % 84537841287168 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 570630428688384 = 1383237830642482 % 570630428688384 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 1014454095446016 = 2459089476697906 % 1014454095446016 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 371504185344 = 900545462578 % 371504185344 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 18786186952704 = 45538694009650 % 18786186952704 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 27518828544 = 66707071282 % 27518828544 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 38654705664 = 93701016370 % 38654705664 at hmod; omega
  | b41472_22194Path =>
      rw [show CollatzConjecture.Row314JointInterior.b41472_22194 = [⟨⟨⟨463603762,301989888⟩,25,false⟩,none⟩] from rfl] at hr
      fin_cases hr
      · change (253613523861504 * z + 176659735827250) % 301989888 = 463603762 % 301989888 at hmod; omega
  | b41472_13490Path =>
      rw [show CollatzConjecture.Row314JointInterior.b41472_13490 = [⟨⟨⟨15622354,6718464⟩,10,false⟩,some (CollatzConjecture.Row314FootInterior.sponsorAt .of81_28 1 (by decide +kernel))⟩,⟨⟨⟨75839007538,32614907904⟩,27,true⟩,none⟩,⟨⟨⟨2157198439474,927712935936⟩,35,true⟩,none⟩,⟨⟨⟨719066147122,309237645312⟩,35,true⟩,none⟩] from rfl] at hr
      fin_cases hr
      · change (253613523861504 * z + 176659735827250) % 6718464 = 15622354 % 6718464 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 32614907904 = 75839007538 % 32614907904 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 927712935936 = 2157198439474 % 927712935936 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 309237645312 = 719066147122 % 309237645312 at hmod; omega
  | b41472_41138Path =>
      rw [show CollatzConjecture.Row314JointInterior.b41472_41138 = [⟨⟨⟨13382866,6718464⟩,10,false⟩,some (CollatzConjecture.Row314FootInterior.sponsorAt .of81_28 1 (by decide +kernel))⟩,⟨⟨⟨146176586290,73383542784⟩,25,true⟩,none⟩,⟨⟨⟨519738974002,260919263232⟩,30,true⟩,none⟩,⟨⟨⟨153996733234,77309411328⟩,33,true⟩,none⟩] from rfl] at hr
      fin_cases hr
      · change (253613523861504 * z + 176659735827250) % 6718464 = 13382866 % 6718464 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 73383542784 = 146176586290 % 73383542784 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 260919263232 = 519738974002 % 260919263232 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 77309411328 = 153996733234 % 77309411328 at hmod; omega
  | b124416_46258Path =>
      rw [show CollatzConjecture.Row314JointInterior.b124416_46258 = [⟨⟨⟨2417379634,1019215872⟩,22,false⟩,none⟩,⟨⟨⟨2406085643160370,1014454095446016⟩,34,false⟩,none⟩,⟨⟨⟨14852380513330,6262062317568⟩,33,true⟩,none⟩,⟨⟨⟨12531696058162,5283615080448⟩,28,true⟩,none⟩,⟨⟨⟨183362722354,77309411328⟩,33,true⟩,none⟩] from rfl] at hr
      fin_cases hr
      · change (253613523861504 * z + 176659735827250) % 1019215872 = 2417379634 % 1019215872 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 1014454095446016 = 2406085643160370 % 1014454095446016 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 6262062317568 = 14852380513330 % 6262062317568 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 5283615080448 = 12531696058162 % 5283615080448 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 77309411328 = 183362722354 % 77309411328 at hmod; omega
  | b124416_73906Path =>
      rw [show CollatzConjecture.Row314JointInterior.b124416_73906 = [⟨⟨⟨52283602,20155392⟩,10,false⟩,some (CollatzConjecture.Row314FootInterior.sponsorAt .of81_28 1 (by decide +kernel))⟩,⟨⟨⟨109646660800306,42268920643584⟩,31,false⟩,none⟩,⟨⟨⟨21658599663922,8349416423424⟩,35,true⟩,none⟩,⟨⟨⟨10829299834162,4174708211712⟩,34,false⟩,none⟩,⟨⟨⟨986819947388722,380420285792256⟩,31,false⟩,none⟩,⟨⟨⟨1665258661218610,641959232274432⟩,27,true⟩,none⟩,⟨⟨⟨2631519859700530,1014454095446016⟩,34,false⟩,none⟩,⟨⟨⟨3045740578354,1174136684544⟩,29,true⟩,none⟩,⟨⟨⟨802170358066,309237645312⟩,35,true⟩,none⟩] from rfl] at hr
      fin_cases hr
      · change (253613523861504 * z + 176659735827250) % 20155392 = 52283602 % 20155392 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 42268920643584 = 109646660800306 % 42268920643584 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 8349416423424 = 21658599663922 % 8349416423424 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 4174708211712 = 10829299834162 % 4174708211712 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 380420285792256 = 986819947388722 % 380420285792256 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 641959232274432 = 1665258661218610 % 641959232274432 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 1014454095446016 = 2631519859700530 % 1014454095446016 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 1174136684544 = 3045740578354 % 1174136684544 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 309237645312 = 802170358066 % 309237645312 at hmod; omega
  | b124416_115378Path =>
      rw [show CollatzConjecture.Row314JointInterior.b124416_115378 = [⟨⟨⟨59002066,20155392⟩,10,false⟩,some (CollatzConjecture.Row314FootInterior.sponsorAt .of81_28 1 (by decide +kernel))⟩,⟨⟨⟨452624785714,154618822656⟩,34,true⟩,none⟩] from rfl] at hr
      fin_cases hr
      · change (253613523861504 * z + 176659735827250) % 20155392 = 59002066 % 20155392 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 154618822656 = 452624785714 % 154618822656 at hmod; omega
  | b124416_6322Path =>
      rw [show CollatzConjecture.Row314JointInterior.b124416_6322 = [⟨⟨⟨29727629362,14495514624⟩,29,false⟩,none⟩,⟨⟨⟨346743068914738,169075682574336⟩,33,false⟩,none⟩,⟨⟨⟨25684671771442,12524124635136⟩,34,true⟩,none⟩,⟨⟨⟨713463104818,347892350976⟩,32,true⟩,none⟩,⟨⟨⟨356731552306,173946175488⟩,31,true⟩,none⟩,⟨⟨⟨267548663602,130459631616⟩,29,false⟩,none⟩,⟨⟨⟨4280778606898,2087354105856⟩,33,false⟩,none⟩,⟨⟨⟨25684671640114,12524124635136⟩,34,false⟩,none⟩,⟨⟨⟨33443582770,16307453952⟩,26,false⟩,none⟩,⟨⟨⟨951284132146,463856467968⟩,34,false⟩,none⟩,⟨⟨⟨634189418290,309237645312⟩,35,false⟩,none⟩,⟨⟨⟨51369342897970,25048249270272⟩,35,false⟩,none⟩,⟨⟨⟨57790510760242,28179280429056⟩,32,true⟩,none⟩,⟨⟨⟨38527007173426,18786186952704⟩,33,false⟩,none⟩,⟨⟨⟨1902568255282,927712935936⟩,35,false⟩,none⟩,⟨⟨⟨237821031730,115964116992⟩,32,false⟩,none⟩,⟨⟨⟨158547354418,77309411328⟩,33,false⟩,none⟩,⟨⟨⟨1040229192448306,507227047723008⟩,33,true⟩,none⟩,⟨⟨⟨1902568252978,927712935936⟩,35,false⟩,none⟩,⟨⟨⟨16721791282,8153726976⟩,25,true⟩,none⟩] from rfl] at hr
      fin_cases hr
      · change (253613523861504 * z + 176659735827250) % 14495514624 = 29727629362 % 14495514624 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 169075682574336 = 346743068914738 % 169075682574336 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 12524124635136 = 25684671771442 % 12524124635136 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 347892350976 = 713463104818 % 347892350976 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 173946175488 = 356731552306 % 173946175488 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 130459631616 = 267548663602 % 130459631616 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 2087354105856 = 4280778606898 % 2087354105856 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 12524124635136 = 25684671640114 % 12524124635136 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 16307453952 = 33443582770 % 16307453952 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 463856467968 = 951284132146 % 463856467968 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 309237645312 = 634189418290 % 309237645312 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 25048249270272 = 51369342897970 % 25048249270272 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 28179280429056 = 57790510760242 % 28179280429056 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 18786186952704 = 38527007173426 % 18786186952704 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 927712935936 = 1902568255282 % 927712935936 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 115964116992 = 237821031730 % 115964116992 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 77309411328 = 158547354418 % 77309411328 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 507227047723008 = 1040229192448306 % 507227047723008 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 927712935936 = 1902568252978 % 927712935936 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 8153726976 = 16721791282 % 8153726976 at hmod; omega
  | b124416_89266Path =>
      rw [show CollatzConjecture.Row314JointInterior.b124416_89266 = [⟨⟨⟨54771922,20155392⟩,10,false⟩,some (CollatzConjecture.Row314FootInterior.sponsorAt .of81_28 1 (by decide +kernel))⟩,⟨⟨⟨8508521935666,3131031158784⟩,32,false⟩,none⟩,⟨⟨⟨612613579371058,225434243432448⟩,35,true⟩,none⟩,⟨⟨⟨229730092259122,84537841287168⟩,32,false⟩,none⟩,⟨⟨⟨57432523064626,21134460321792⟩,30,false⟩,none⟩,⟨⟨⟨918920368991026,338151365148672⟩,34,false⟩,none⟩,⟨⟨⟨102102263221042,37572373905408⟩,34,false⟩,none⟩,⟨⟨⟨327096166500658,120367356051456⟩,23,false⟩,none⟩,⟨⟨⟨13956103104028210,5135673858195456⟩,30,false⟩,none⟩,⟨⟨⟨16540566641809714,6086724572676096⟩,35,true⟩,none⟩,⟨⟨⟨1550678122669618,570630428688384⟩,30,false⟩,none⟩,⟨⟨⟨5513522213928754,2028908190892032⟩,35,false⟩,none⟩,⟨⟨⟨8270283320893234,3043362286338048⟩,34,true⟩,none⟩,⟨⟨⟨1744512888001330,641959232274432⟩,27,true⟩,none⟩,⟨⟨⟨2127130483762,782757789696⟩,30,true⟩,none⟩,⟨⟨⟨840347845426,309237645312⟩,35,false⟩,none⟩,⟨⟨⟨420173922610,154618822656⟩,34,false⟩,none⟩] from rfl] at hr
      fin_cases hr
      · change (253613523861504 * z + 176659735827250) % 20155392 = 54771922 % 20155392 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 3131031158784 = 8508521935666 % 3131031158784 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 225434243432448 = 612613579371058 % 225434243432448 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 84537841287168 = 229730092259122 % 84537841287168 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 21134460321792 = 57432523064626 % 21134460321792 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 338151365148672 = 918920368991026 % 338151365148672 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 37572373905408 = 102102263221042 % 37572373905408 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 120367356051456 = 327096166500658 % 120367356051456 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 5135673858195456 = 13956103104028210 % 5135673858195456 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 6086724572676096 = 16540566641809714 % 6086724572676096 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 570630428688384 = 1550678122669618 % 570630428688384 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 2028908190892032 = 5513522213928754 % 2028908190892032 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 3043362286338048 = 8270283320893234 % 3043362286338048 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 641959232274432 = 1744512888001330 % 641959232274432 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 782757789696 = 2127130483762 % 782757789696 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 309237645312 = 840347845426 % 309237645312 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 154618822656 = 420173922610 % 154618822656 at hmod; omega
  | b124416_20146Path =>
      rw [show CollatzConjecture.Row314JointInterior.b124416_20146 = [⟨⟨⟨23419090,20155392⟩,10,false⟩,some (CollatzConjecture.Row314FootInterior.sponsorAt .of81_28 1 (by decide +kernel))⟩,⟨⟨⟨44913938482,38654705664⟩,32,true⟩,none⟩] from rfl] at hr
      fin_cases hr
      · change (253613523861504 * z + 176659735827250) % 20155392 = 23419090 % 20155392 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 38654705664 = 44913938482 % 38654705664 at hmod; omega
  | b124416_103090Path =>
      rw [show CollatzConjecture.Row314JointInterior.b124416_103090 = [⟨⟨⟨874707590962,309237645312⟩,35,false⟩,none⟩,⟨⟨⟨5604449711410,1981355655168⟩,25,false⟩,none⟩,⟨⟨⟨3228163033773106,1141260857376768⟩,31,false⟩,none⟩,⟨⟨⟨159415458457906,56358560858112⟩,33,true⟩,none⟩,⟨⟨⟨984046039858,347892350976⟩,32,true⟩,none⟩,⟨⟨⟨1312061386546,463856467968⟩,34,true⟩,none⟩,⟨⟨⟨2952138119986,1043677052928⟩,32,false⟩,none⟩,⟨⟨⟨591094305586,208971104256⟩,17,true⟩,none⟩,⟨⟨⟨2624122761778,927712935936⟩,35,false⟩,none⟩,⟨⟨⟨4203337266226,1486016741376⟩,23,false⟩,none⟩,⟨⟨⟨5904276214834,2087354105856⟩,33,true⟩,none⟩,⟨⟨⟨4981733056306,1761205026816⟩,28,true⟩,none⟩,⟨⟨⟨1968092070706,695784701952⟩,33,false⟩,none⟩,⟨⟨⟨538027169831218,190210142896128⟩,30,false⟩,none⟩,⟨⟨⟨4981733054002,1761205026816⟩,28,true⟩,none⟩,⟨⟨⟨70851314545714,25048249270272⟩,35,true⟩,none⟩,⟨⟨⟨2624122759474,927712935936⟩,35,false⟩,none⟩,⟨⟨⟨3936184139314,1391569403904⟩,34,true⟩,none⟩,⟨⟨⟨1434739118782258,507227047723008⟩,33,false⟩,none⟩,⟨⟨⟨37830035358514,13374150672384⟩,23,true⟩,none⟩,⟨⟨⟨23063578930,8153726976⟩,25,true⟩,none⟩] from rfl] at hr
      fin_cases hr
      · change (253613523861504 * z + 176659735827250) % 309237645312 = 874707590962 % 309237645312 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 1981355655168 = 5604449711410 % 1981355655168 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 1141260857376768 = 3228163033773106 % 1141260857376768 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 56358560858112 = 159415458457906 % 56358560858112 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 347892350976 = 984046039858 % 347892350976 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 463856467968 = 1312061386546 % 463856467968 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 1043677052928 = 2952138119986 % 1043677052928 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 208971104256 = 591094305586 % 208971104256 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 927712935936 = 2624122761778 % 927712935936 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 1486016741376 = 4203337266226 % 1486016741376 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 2087354105856 = 5904276214834 % 2087354105856 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 1761205026816 = 4981733056306 % 1761205026816 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 695784701952 = 1968092070706 % 695784701952 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 190210142896128 = 538027169831218 % 190210142896128 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 1761205026816 = 4981733054002 % 1761205026816 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 25048249270272 = 70851314545714 % 25048249270272 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 927712935936 = 2624122759474 % 927712935936 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 1391569403904 = 3936184139314 % 1391569403904 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 507227047723008 = 1434739118782258 % 507227047723008 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 13374150672384 = 37830035358514 % 13374150672384 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 8153726976 = 23063578930 % 8153726976 at hmod; omega
  | b124416_33970Path =>
      rw [show CollatzConjecture.Row314JointInterior.b124416_33970 = [⟨⟨⟨25658578,20155392⟩,10,false⟩,some (CollatzConjecture.Row314FootInterior.sponsorAt .of81_28 1 (by decide +kernel))⟩,⟨⟨⟨147626716978,115964116992⟩,32,false⟩,none⟩,⟨⟨⟨105097535794,82556485632⟩,22,false⟩,none⟩,⟨⟨⟨98417811250,77309411328⟩,33,true⟩,none⟩] from rfl] at hr
      fin_cases hr
      · change (253613523861504 * z + 176659735827250) % 20155392 = 25658578 % 20155392 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 115964116992 = 147626716978 % 115964116992 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 82556485632 = 105097535794 % 82556485632 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 77309411328 = 98417811250 % 77309411328 at hmod; omega
  | b124416_44722Path =>
      rw [show CollatzConjecture.Row314JointInterior.b124416_44722 = [⟨⟨⟨47555794,20155392⟩,10,false⟩,some (CollatzConjecture.Row314FootInterior.sponsorAt .of81_28 1 (by decide +kernel))⟩,⟨⟨⟨1038872171314,440301256704⟩,26,false⟩,none⟩,⟨⟨⟨29550141761842,12524124635136⟩,34,false⟩,none⟩,⟨⟨⟨88650425281330,37572373905408⟩,34,false⟩,none⟩,⟨⟨⟨132975637922098,56358560858112⟩,33,true⟩,none⟩,⟨⟨⟨59100283526194,25048249270272⟩,35,true⟩,none⟩,⟨⟨⟨364816564786,154618822656⟩,34,true⟩,none⟩,⟨⟨⟨91204141618,38654705664⟩,32,false⟩,none⟩] from rfl] at hr
      fin_cases hr
      · change (253613523861504 * z + 176659735827250) % 20155392 = 47555794 % 20155392 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 440301256704 = 1038872171314 % 440301256704 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 12524124635136 = 29550141761842 % 12524124635136 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 37572373905408 = 88650425281330 % 37572373905408 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 56358560858112 = 132975637922098 % 56358560858112 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 25048249270272 = 59100283526194 % 25048249270272 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 154618822656 = 364816564786 % 154618822656 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 38654705664 = 91204141618 % 38654705664 at hmod; omega
  | b124416_86194Path =>
      rw [show CollatzConjecture.Row314JointInterior.b124416_86194 = [⟨⟨⟨54274258,20155392⟩,10,false⟩,some (CollatzConjecture.Row314FootInterior.sponsorAt .of81_28 1 (by decide +kernel))⟩,⟨⟨⟨416356173874,154618822656⟩,34,true⟩,none⟩,⟨⟨⟨832712347954,309237645312⟩,35,true⟩,none⟩] from rfl] at hr
      fin_cases hr
      · change (253613523861504 * z + 176659735827250) % 20155392 = 54274258 % 20155392 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 154618822656 = 416356173874 % 154618822656 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 309237645312 = 832712347954 % 309237645312 at hmod; omega
  | b124416_113842Path =>
      rw [show CollatzConjecture.Row314JointInterior.b124416_113842 = [⟨⟨⟨58753234,20155392⟩,10,false⟩,some (CollatzConjecture.Row314FootInterior.sponsorAt .of81_28 1 (by decide +kernel))⟩,⟨⟨⟨641741992498,220150628352⟩,25,true⟩,none⟩,⟨⟨⟨450715912498,154618822656⟩,34,true⟩,none⟩,⟨⟨⟨901431825202,309237645312⟩,35,true⟩,none⟩] from rfl] at hr
      fin_cases hr
      · change (253613523861504 * z + 176659735827250) % 20155392 = 58753234 % 20155392 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 220150628352 = 641741992498 % 220150628352 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 154618822656 = 450715912498 % 154618822656 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 309237645312 = 901431825202 % 309237645312 at hmod; omega
  | b124416_42162Path =>
      rw [show CollatzConjecture.Row314JointInterior.b124416_42162 = [⟨⟨⟨67806581554,28991029248⟩,30,false⟩,none⟩,⟨⟨⟨175754663202610,75144747810816⟩,35,false⟩,none⟩,⟨⟨⟨131815997424946,56358560858112⟩,33,false⟩,none⟩,⟨⟨⟨43938665807410,18786186952704⟩,33,true⟩,none⟩,⟨⟨⟨977517314866,417942208512⟩,18,true⟩,none⟩,⟨⟨⟨375366648913714,160489808068608⟩,25,false⟩,none⟩,⟨⟨⟨723270219058,309237645312⟩,35,true⟩,none⟩,⟨⟨⟨98861998085938,42268920643584⟩,31,false⟩,none⟩,⟨⟨⟨74146498564402,31701690482688⟩,29,false⟩,none⟩,⟨⟨⟨21354191586579250,9130086859014144⟩,34,true⟩,none⟩,⟨⟨⟨148292997129010,63403380965376⟩,30,true⟩,none⟩,⟨⟨⟨263631994896178,112717121716224⟩,34,true⟩,none⟩,⟨⟨⟨2169810657586,927712935936⟩,35,true⟩,none⟩] from rfl] at hr
      fin_cases hr
      · change (253613523861504 * z + 176659735827250) % 28991029248 = 67806581554 % 28991029248 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 75144747810816 = 175754663202610 % 75144747810816 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 56358560858112 = 131815997424946 % 56358560858112 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 18786186952704 = 43938665807410 % 18786186952704 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 417942208512 = 977517314866 % 417942208512 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 160489808068608 = 375366648913714 % 160489808068608 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 309237645312 = 723270219058 % 309237645312 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 42268920643584 = 98861998085938 % 42268920643584 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 31701690482688 = 74146498564402 % 31701690482688 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 9130086859014144 = 21354191586579250 % 9130086859014144 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 63403380965376 = 148292997129010 % 63403380965376 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 112717121716224 = 263631994896178 % 112717121716224 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 927712935936 = 2169810657586 % 927712935936 at hmod; omega
  | b124416_60594Path =>
      rw [show CollatzConjecture.Row314JointInterior.b124416_60594 = [⟨⟨⟨1502115634,603979776⟩,26,false⟩,none⟩,⟨⟨⟨769083208498,309237645312⟩,35,false⟩,none⟩,⟨⟨⟨10382623314994,4174708211712⟩,34,true⟩,none⟩,⟨⟨⟨384541604146,154618822656⟩,34,true⟩,none⟩,⟨⟨⟨1231922594098,495338913792⟩,23,false⟩,none⟩,⟨⟨⟨144203102002,57982058496⟩,31,true⟩,none⟩,⟨⟨⟨10382623344946,4174708211712⟩,34,false⟩,none⟩,⟨⟨⟨39421523012914,15850845241344⟩,28,true⟩,none⟩,⟨⟨⟨140165415157042,56358560858112⟩,33,false⟩,none⟩,⟨⟨⟨6921748896562,2783138807808⟩,35,true⟩,none⟩,⟨⟨⟨5191311672370,2087354105856⟩,33,true⟩,none⟩] from rfl] at hr
      fin_cases hr
      · change (253613523861504 * z + 176659735827250) % 603979776 = 1502115634 % 603979776 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 309237645312 = 769083208498 % 309237645312 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 4174708211712 = 10382623314994 % 4174708211712 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 154618822656 = 384541604146 % 154618822656 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 495338913792 = 1231922594098 % 495338913792 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 57982058496 = 144203102002 % 57982058496 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 4174708211712 = 10382623344946 % 4174708211712 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 15850845241344 = 39421523012914 % 15850845241344 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 56358560858112 = 140165415157042 % 56358560858112 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 2783138807808 = 6921748896562 % 2783138807808 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 2087354105856 = 5191311672370 % 2087354105856 at hmod; omega
  | b124416_32946Path =>
      rw [show CollatzConjecture.Row314JointInterior.b124416_32946 = [⟨⟨⟨45648082,20155392⟩,10,false⟩,some (CollatzConjecture.Row314FootInterior.sponsorAt .of81_28 1 (by decide +kernel))⟩,⟨⟨⟨3151636763698,1391569403904⟩,34,false⟩,none⟩,⟨⟨⟨87545465650,38654705664⟩,32,true⟩,none⟩,⟨⟨⟨175090931506,77309411328⟩,33,true⟩,none⟩] from rfl] at hr
      fin_cases hr
      · change (253613523861504 * z + 176659735827250) % 20155392 = 45648082 % 20155392 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 1391569403904 = 3151636763698 % 1391569403904 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 38654705664 = 87545465650 % 38654705664 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 77309411328 = 175090931506 % 77309411328 at hmod; omega
  | b124416_9906Path =>
      rw [show CollatzConjecture.Row314JointInterior.b124416_9906 = [⟨⟨⟨41915602,20155392⟩,10,false⟩,some (CollatzConjecture.Row314FootInterior.sponsorAt .of81_28 1 (by decide +kernel))⟩,⟨⟨⟨542613509938,260919263232⟩,30,false⟩,none⟩,⟨⟨⟨52090896941362,25048249270272⟩,35,false⟩,none⟩,⟨⟨⟨296673936486706,142657607172096⟩,28,false⟩,none⟩,⟨⟨⟨18987131935150642,9130086859014144⟩,34,false⟩,none⟩,⟨⟨⟨1582260994595890,760840571584512⟩,32,true⟩,none⟩,⟨⟨⟨3164521989191986,1521681143169024⟩,33,true⟩,none⟩,⟨⟨⟨43951694293810,21134460321792⟩,30,false⟩,none⟩,⟨⟨⟨2002549071262258,962938848411648⟩,26,true⟩,none⟩,⟨⟨⟨6329043978310450,3043362286338048⟩,34,true⟩,none⟩,⟨⟨⟨321548746546,154618822656⟩,34,true⟩,none⟩] from rfl] at hr
      fin_cases hr
      · change (253613523861504 * z + 176659735827250) % 20155392 = 41915602 % 20155392 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 260919263232 = 542613509938 % 260919263232 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 25048249270272 = 52090896941362 % 25048249270272 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 142657607172096 = 296673936486706 % 142657607172096 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 9130086859014144 = 18987131935150642 % 9130086859014144 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 760840571584512 = 1582260994595890 % 760840571584512 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 1521681143169024 = 3164521989191986 % 1521681143169024 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 21134460321792 = 43951694293810 % 21134460321792 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 962938848411648 = 2002549071262258 % 962938848411648 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 3043362286338048 = 6329043978310450 % 3043362286338048 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 154618822656 = 321548746546 % 154618822656 at hmod; omega
  | b124416_51378Path =>
      rw [show CollatzConjecture.Row314JointInterior.b124416_51378 = [⟨⟨⟨48634066,20155392⟩,10,false⟩,some (CollatzConjecture.Row314FootInterior.sponsorAt .of81_28 1 (by decide +kernel))⟩,⟨⟨⟨746176709170,309237645312⟩,35,false⟩,none⟩] from rfl] at hr
      fin_cases hr
      · change (253613523861504 * z + 176659735827250) % 20155392 = 48634066 % 20155392 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 309237645312 = 746176709170 % 309237645312 at hmod; omega
  | b124416_23730Path =>
      rw [show CollatzConjecture.Row314JointInterior.b124416_23730 = [⟨⟨⟨11506862386,9663676416⟩,30,false⟩,none⟩] from rfl] at hr
      fin_cases hr
      · change (253613523861504 * z + 176659735827250) % 9663676416 = 11506862386 % 9663676416 at hmod; omega
  | b124416_65202Path =>
      rw [show CollatzConjecture.Row314JointInterior.b124416_65202 = [⟨⟨⟨50873554,20155392⟩,10,false⟩,some (CollatzConjecture.Row314FootInterior.sponsorAt .of81_28 1 (by decide +kernel))⟩,⟨⟨⟨658577626930,260919263232⟩,30,false⟩,none⟩,⟨⟨⟨439051751218,173946175488⟩,31,true⟩,none⟩,⟨⟨⟨208378077490,82556485632⟩,22,true⟩,none⟩,⟨⟨⟨390268223794,154618822656⟩,34,true⟩,none⟩] from rfl] at hr
      fin_cases hr
      · change (253613523861504 * z + 176659735827250) % 20155392 = 50873554 % 20155392 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 260919263232 = 658577626930 % 260919263232 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 173946175488 = 439051751218 % 173946175488 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 82556485632 = 208378077490 % 82556485632 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 154618822656 = 390268223794 % 154618822656 at hmod; omega
  | b124416_106674Path =>
      rw [show CollatzConjecture.Row314JointInterior.b124416_106674 = [⟨⟨⟨57592018,20155392⟩,10,false⟩,some (CollatzConjecture.Row314FootInterior.sponsorAt .of81_28 1 (by decide +kernel))⟩,⟨⟨⟨629058417202,220150628352⟩,25,true⟩,none⟩,⟨⟨⟨8946608601394,3131031158784⟩,32,true⟩,none⟩,⟨⟨⟨35786434406194,12524124635136⟩,34,true⟩,none⟩,⟨⟨⟨110451958066,38654705664⟩,32,true⟩,none⟩] from rfl] at hr
      fin_cases hr
      · change (253613523861504 * z + 176659735827250) % 20155392 = 57592018 % 20155392 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 220150628352 = 629058417202 % 220150628352 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 3131031158784 = 8946608601394 % 3131031158784 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 12524124635136 = 35786434406194 % 12524124635136 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 38654705664 = 110451958066 % 38654705664 at hmod; omega
  | b124416_37554Path =>
      rw [show CollatzConjecture.Row314JointInterior.b124416_37554 = [⟨⟨⟨5561070130,2415919104⟩,28,false⟩,none⟩,⟨⟨⟨3203176398130,1391569403904⟩,34,false⟩,none⟩,⟨⟨⟨2335115594289970,1014454095446016⟩,34,false⟩,none⟩,⟨⟨⟨4804764597298,2087354105856⟩,33,true⟩,none⟩,⟨⟨⟨19219058389810,8349416423424⟩,35,false⟩,none⟩,⟨⟨⟨518914576525618,225434243432448⟩,35,true⟩,none⟩,⟨⟨⟨4054020129586,1761205026816⟩,28,true⟩,none⟩,⟨⟨⟨164187815251762,71328803586048⟩,27,false⟩,none⟩,⟨⟨⟨1751336696019250,760840571584512⟩,32,false⟩,none⟩,⟨⟨⟨492563445755698,213986410758144⟩,27,true⟩,none⟩,⟨⟨⟨1108267752950578,481469424205824⟩,25,false⟩,none⟩,⟨⟨⟨7207146897202,3131031158784⟩,32,true⟩,none⟩] from rfl] at hr
      fin_cases hr
      · change (253613523861504 * z + 176659735827250) % 2415919104 = 5561070130 % 2415919104 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 1391569403904 = 3203176398130 % 1391569403904 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 1014454095446016 = 2335115594289970 % 1014454095446016 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 2087354105856 = 4804764597298 % 2087354105856 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 8349416423424 = 19219058389810 % 8349416423424 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 225434243432448 = 518914576525618 % 225434243432448 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 1761205026816 = 4054020129586 % 1761205026816 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 71328803586048 = 164187815251762 % 71328803586048 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 760840571584512 = 1751336696019250 % 760840571584512 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 213986410758144 = 492563445755698 % 213986410758144 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 481469424205824 = 1108267752950578 % 481469424205824 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 3131031158784 = 7207146897202 % 3131031158784 at hmod; omega
  | b124416_79026Path =>
      rw [show CollatzConjecture.Row314JointInterior.b124416_79026 = [⟨⟨⟨53113042,20155392⟩,10,false⟩,some (CollatzConjecture.Row314FootInterior.sponsorAt .of81_28 1 (by decide +kernel))⟩,⟨⟨⟨687568656178,260919263232⟩,30,false⟩,none⟩,⟨⟨⟨458379104050,173946175488⟩,31,true⟩,none⟩,⟨⟨⟨217551020338,82556485632⟩,22,true⟩,none⟩,⟨⟨⟨22002197024818,8349416423424⟩,35,false⟩,none⟩,⟨⟨⟨74257414960690,28179280429056⟩,32,false⟩,none⟩,⟨⟨⟨326326530610,123834728448⟩,21,true⟩,none⟩,⟨⟨⟨445544489926450,169075682574336⟩,33,false⟩,none⟩,⟨⟨⟨66006591100210,25048249270272⟩,35,true⟩,none⟩,⟨⟨⟨814896186418,309237645312⟩,35,true⟩,none⟩,⟨⟨⟨24752471689522,9393093476352⟩,32,false⟩,none⟩,⟨⟨⟨12376235844658,4696546738176⟩,31,false⟩,none⟩,⟨⟨⟨2673266942446642,1014454095446016⟩,34,true⟩,none⟩,⟨⟨⟨211459592127538,80244904034304⟩,24,true⟩,none⟩,⟨⟨⟨1833516421426,695784701952⟩,33,true⟩,none⟩,⟨⟨⟨2444688561970,927712935936⟩,35,true⟩,none⟩] from rfl] at hr
      fin_cases hr
      · change (253613523861504 * z + 176659735827250) % 20155392 = 53113042 % 20155392 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 260919263232 = 687568656178 % 260919263232 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 173946175488 = 458379104050 % 173946175488 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 82556485632 = 217551020338 % 82556485632 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 8349416423424 = 22002197024818 % 8349416423424 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 28179280429056 = 74257414960690 % 28179280429056 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 123834728448 = 326326530610 % 123834728448 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 169075682574336 = 445544489926450 % 169075682574336 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 25048249270272 = 66006591100210 % 25048249270272 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 309237645312 = 814896186418 % 309237645312 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 9393093476352 = 24752471689522 % 9393093476352 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 4696546738176 = 12376235844658 % 4696546738176 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 1014454095446016 = 2673266942446642 % 1014454095446016 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 80244904034304 = 211459592127538 % 80244904034304 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 695784701952 = 1833516421426 % 695784701952 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 927712935936 = 2444688561970 % 927712935936 at hmod; omega
  | b124416_20658Path =>
      rw [show CollatzConjecture.Row314JointInterior.b124416_20658 = [⟨⟨⟨43657426,20155392⟩,10,false⟩,some (CollatzConjecture.Row314FootInterior.sponsorAt .of81_28 1 (by decide +kernel))⟩,⟨⟨⟨2260648359730,1043677052928⟩,32,false⟩,none⟩,⟨⟨⟨2543229404722,1174136684544⟩,29,false⟩,none⟩,⟨⟨⟨2197350205682482,1014454095446016⟩,34,true⟩,none⟩,⟨⟨⟨309002372674354,142657607172096⟩,28,false⟩,none⟩,⟨⟨⟨732450068561458,338151365148672⟩,34,false⟩,none⟩,⟨⟨⟨412003163565874,190210142896128⟩,30,true⟩,none⟩,⟨⟨⟨81383340943666,37572373905408⟩,34,false⟩,none⟩,⟨⟨⟨4394700410964274,2028908190892032⟩,35,false⟩,none⟩,⟨⟨⟨162766681887538,75144747810816⟩,35,true⟩,none⟩,⟨⟨⟨1130324179762,521838526464⟩,31,false⟩,none⟩,⟨⟨⟨167455434034,77309411328⟩,33,true⟩,none⟩] from rfl] at hr
      fin_cases hr
      · change (253613523861504 * z + 176659735827250) % 20155392 = 43657426 % 20155392 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 1043677052928 = 2260648359730 % 1043677052928 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 1174136684544 = 2543229404722 % 1174136684544 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 1014454095446016 = 2197350205682482 % 1014454095446016 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 142657607172096 = 309002372674354 % 142657607172096 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 338151365148672 = 732450068561458 % 338151365148672 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 190210142896128 = 412003163565874 % 190210142896128 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 37572373905408 = 81383340943666 % 37572373905408 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 2028908190892032 = 4394700410964274 % 2028908190892032 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 75144747810816 = 162766681887538 % 75144747810816 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 521838526464 = 1130324179762 % 521838526464 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 77309411328 = 167455434034 % 77309411328 at hmod; omega
  | b124416_103602Path =>
      rw [show CollatzConjecture.Row314JointInterior.b124416_103602 = [⟨⟨⟨57094354,20155392⟩,10,false⟩,some (CollatzConjecture.Row314FootInterior.sponsorAt .of81_28 1 (by decide +kernel))⟩,⟨⟨⟨119735538978610,42268920643584⟩,31,false⟩,none⟩,⟨⟨⟨739108265266,260919263232⟩,30,false⟩,none⟩,⟨⟨⟨319294770596146,112717121716224⟩,34,true⟩,none⟩,⟨⟨⟨875980166194,309237645312⟩,35,true⟩,none⟩] from rfl] at hr
      fin_cases hr
      · change (253613523861504 * z + 176659735827250) % 20155392 = 57094354 % 20155392 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 42268920643584 = 119735538978610 % 42268920643584 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 260919263232 = 739108265266 % 260919263232 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 112717121716224 = 319294770596146 % 112717121716224 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 309237645312 = 875980166194 % 309237645312 at hmod; omega
  | b124416_75954Path =>
      rw [show CollatzConjecture.Row314JointInterior.b124416_75954 = [⟨⟨⟨32459986,20155392⟩,10,false⟩,some (CollatzConjecture.Row314FootInterior.sponsorAt .of81_28 1 (by decide +kernel))⟩,⟨⟨⟨7781610034,4831838208⟩,29,true⟩,none⟩] from rfl] at hr
      fin_cases hr
      · change (253613523861504 * z + 176659735827250) % 20155392 = 32459986 % 20155392 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 4831838208 = 7781610034 % 4831838208 at hmod; omega
  | b124416_31410Path =>
      rw [show CollatzConjecture.Row314JointInterior.b124416_31410 = [⟨⟨⟨45399250,20155392⟩,10,false⟩,some (CollatzConjecture.Row314FootInterior.sponsorAt .of81_28 1 (by decide +kernel))⟩,⟨⟨⟨495880876594,220150628352⟩,25,true⟩,none⟩,⟨⟨⟨7052528023858,3131031158784⟩,32,true⟩,none⟩,⟨⟨⟨28210112096050,12524124635136⟩,34,true⟩,none⟩,⟨⟨⟨696545977906,309237645312⟩,35,false⟩,none⟩,⟨⟨⟨126945504511282,56358560858112⟩,33,false⟩,none⟩,⟨⟨⟨3526264014130,1565515579392⟩,31,false⟩,none⟩,⟨⟨⟨146927667250,65229815808⟩,28,true⟩,none⟩,⟨⟨⟨107110269466930,47552535724032⟩,28,false⟩,none⟩,⟨⟨⟨6268913805106,2783138807808⟩,35,true⟩,none⟩,⟨⟨⟨174136494898,77309411328⟩,33,true⟩,none⟩] from rfl] at hr
      fin_cases hr
      · change (253613523861504 * z + 176659735827250) % 20155392 = 45399250 % 20155392 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 220150628352 = 495880876594 % 220150628352 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 3131031158784 = 7052528023858 % 3131031158784 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 12524124635136 = 28210112096050 % 12524124635136 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 309237645312 = 696545977906 % 309237645312 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 56358560858112 = 126945504511282 % 56358560858112 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 1565515579392 = 3526264014130 % 1565515579392 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 65229815808 = 146927667250 % 65229815808 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 47552535724032 = 107110269466930 % 47552535724032 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 2783138807808 = 6268913805106 % 2783138807808 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 77309411328 = 174136494898 % 77309411328 at hmod; omega
  | b124416_114354Path =>
      rw [show CollatzConjecture.Row314JointInterior.b124416_114354 = [⟨⟨⟨58836178,20155392⟩,10,false⟩,some (CollatzConjecture.Row314FootInterior.sponsorAt .of81_28 1 (by decide +kernel))⟩,⟨⟨⟨123388408663858,42268920643584⟩,31,false⟩,none⟩,⟨⟨⟨12186509497138,4174708211712⟩,34,false⟩,none⟩,⟨⟨⟨329035756423474,112717121716224⟩,34,true⟩,none⟩,⟨⟨⟨2570591846962,880602513408⟩,27,false⟩,none⟩,⟨⟨⟨2220991355731762,760840571584512⟩,32,false⟩,none⟩,⟨⟨⟨14991691651183666,5135673858195456⟩,30,false⟩,none⟩,⟨⟨⟨416435879199538,142657607172096⟩,28,true⟩,none⟩,⟨⟨⟨658071512810290,225434243432448⟩,35,false⟩,none⟩,⟨⟨⟨451352203570,154618822656⟩,34,true⟩,none⟩] from rfl] at hr
      fin_cases hr
      · change (253613523861504 * z + 176659735827250) % 20155392 = 58836178 % 20155392 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 42268920643584 = 123388408663858 % 42268920643584 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 4174708211712 = 12186509497138 % 4174708211712 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 112717121716224 = 329035756423474 % 112717121716224 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 880602513408 = 2570591846962 % 880602513408 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 760840571584512 = 2220991355731762 % 760840571584512 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 5135673858195456 = 14991691651183666 % 5135673858195456 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 142657607172096 = 416435879199538 % 142657607172096 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 225434243432448 = 658071512810290 % 225434243432448 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 154618822656 = 451352203570 % 154618822656 at hmod; omega
  | b124416_8370Path =>
      rw [show CollatzConjecture.Row314JointInterior.b124416_8370 = [⟨⟨⟨21511378,20155392⟩,10,false⟩,some (CollatzConjecture.Row314FootInterior.sponsorAt .of81_28 1 (by decide +kernel))⟩,⟨⟨⟨41255262514,38654705664⟩,32,false⟩,none⟩] from rfl] at hr
      fin_cases hr
      · change (253613523861504 * z + 176659735827250) % 20155392 = 21511378 % 20155392 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 38654705664 = 41255262514 % 38654705664 at hmod; omega
  | b124416_49842Path =>
      rw [show CollatzConjecture.Row314JointInterior.b124416_49842 = [⟨⟨⟨48385234,20155392⟩,10,false⟩,some (CollatzConjecture.Row314FootInterior.sponsorAt .of81_28 1 (by decide +kernel))⟩,⟨⟨⟨626365372978,260919263232⟩,30,false⟩,none⟩,⟨⟨⟨2227076881714,927712935936⟩,35,false⟩,none⟩,⟨⟨⟨2675509903666,1114512556032⟩,21,true⟩,none⟩,⟨⟨⟨135294920561458,56358560858112⟩,33,true⟩,none⟩,⟨⟨⟨198185918770,82556485632⟩,22,false⟩,none⟩,⟨⟨⟨180393227352370,75144747810816⟩,35,false⟩,none⟩,⟨⟨⟨14611851415544626,6086724572676096⟩,35,true⟩,none⟩,⟨⟨⟨2739722140415026,1141260857376768⟩,31,true⟩,none⟩,⟨⟨⟨770546851992370,320979616137216⟩,26,true⟩,none⟩,⟨⟨⟨16911865064242,7044820107264⟩,30,false⟩,none⟩,⟨⟨⟨28538772295474,11888133931008⟩,26,false⟩,none⟩,⟨⟨⟨270589841024050,112717121716224⟩,34,false⟩,none⟩,⟨⟨⟨4870617138385714,2028908190892032⟩,35,false⟩,none⟩,⟨⟨⟨456620356723762,190210142896128⟩,30,true⟩,none⟩,⟨⟨⟨171232633771570,71328803586048⟩,27,true⟩,none⟩,⟨⟨⟨27739686670995250,11555266180939776⟩,28,false⟩,none⟩,⟨⟨⟨270589841021746,112717121716224⟩,34,true⟩,none⟩,⟨⟨⟨15032768944690,6262062317568⟩,33,false⟩,none⟩,⟨⟨⟨371179480114,154618822656⟩,34,true⟩,none⟩] from rfl] at hr
      fin_cases hr
      · change (253613523861504 * z + 176659735827250) % 20155392 = 48385234 % 20155392 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 260919263232 = 626365372978 % 260919263232 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 927712935936 = 2227076881714 % 927712935936 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 1114512556032 = 2675509903666 % 1114512556032 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 56358560858112 = 135294920561458 % 56358560858112 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 82556485632 = 198185918770 % 82556485632 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 75144747810816 = 180393227352370 % 75144747810816 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 6086724572676096 = 14611851415544626 % 6086724572676096 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 1141260857376768 = 2739722140415026 % 1141260857376768 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 320979616137216 = 770546851992370 % 320979616137216 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 7044820107264 = 16911865064242 % 7044820107264 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 11888133931008 = 28538772295474 % 11888133931008 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 112717121716224 = 270589841024050 % 112717121716224 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 2028908190892032 = 4870617138385714 % 2028908190892032 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 190210142896128 = 456620356723762 % 190210142896128 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 71328803586048 = 171232633771570 % 71328803586048 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 11555266180939776 = 27739686670995250 % 11555266180939776 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 112717121716224 = 270589841021746 % 112717121716224 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 6262062317568 = 15032768944690 % 6262062317568 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 154618822656 = 371179480114 % 154618822656 at hmod; omega
  | b124416_77490Path =>
      rw [show CollatzConjecture.Row314JointInterior.b124416_77490 = [⟨⟨⟨52864210,20155392⟩,10,false⟩,some (CollatzConjecture.Row314FootInterior.sponsorAt .of81_28 1 (by decide +kernel))⟩,⟨⟨⟨405539218738,154618822656⟩,34,true⟩,none⟩] from rfl] at hr
      fin_cases hr
      · change (253613523861504 * z + 176659735827250) % 20155392 = 52864210 % 20155392 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 154618822656 = 405539218738 % 154618822656 at hmod; omega
  | b124416_27314Path =>
      rw [show CollatzConjecture.Row314JointInterior.b124416_27314 = [⟨⟨⟨44735698,20155392⟩,10,false⟩,some (CollatzConjecture.Row314FootInterior.sponsorAt .of81_28 1 (by decide +kernel))⟩,⟨⟨⟨217170275122,97844723712⟩,27,true⟩,none⟩,⟨⟨⟨343182656818,154618822656⟩,34,true⟩,none⟩] from rfl] at hr
      fin_cases hr
      · change (253613523861504 * z + 176659735827250) % 20155392 = 44735698 % 20155392 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 97844723712 = 217170275122 % 97844723712 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 154618822656 = 343182656818 % 154618822656 at hmod; omega
  | b41472_100Path =>
      rw [show CollatzConjecture.Row314JointInterior.b41472_100 = [⟨⟨⟨1209420082,603979776⟩,26,false⟩,none⟩,⟨⟨⟨16719023259442,8349416423424⟩,35,false⟩,none⟩,⟨⟨⟨619223083570,309237645312⟩,35,false⟩,none⟩,⟨⟨⟨1857669248818,927712935936⟩,35,false⟩,none⟩,⟨⟨⟨2786503873330,1391569403904⟩,34,true⟩,none⟩,⟨⟨⟨77402884402,38654705664⟩,32,false⟩,none⟩] from rfl] at hr
      fin_cases hr
      · change (253613523861504 * z + 176659735827250) % 603979776 = 1209420082 % 603979776 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 8349416423424 = 16719023259442 % 8349416423424 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 309237645312 = 619223083570 % 309237645312 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 927712935936 = 1857669248818 % 927712935936 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 1391569403904 = 2786503873330 % 1391569403904 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 38654705664 = 77402884402 % 38654705664 at hmod; omega
  | b41472_9316Path =>
      rw [show CollatzConjecture.Row314JointInterior.b41472_9316 = [⟨⟨⟨687942549298,309237645312⟩,35,false⟩,none⟩,⟨⟨⟨846298324866610,380420285792256⟩,31,true⟩,none⟩,⟨⟨⟨62688764804914,28179280429056⟩,32,true⟩,none⟩,⟨⟨⟨1031913824050,463856467968⟩,34,false⟩,none⟩,⟨⟨⟨290225762866,130459631616⟩,29,false⟩,none⟩] from rfl] at hr
      fin_cases hr
      · change (253613523861504 * z + 176659735827250) % 309237645312 = 687942549298 % 309237645312 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 380420285792256 = 846298324866610 % 380420285792256 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 28179280429056 = 62688764804914 % 28179280429056 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 463856467968 = 1031913824050 % 463856467968 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 130459631616 = 290225762866 % 130459631616 at hmod; omega
  | b41472_23140Path =>
      rw [show CollatzConjecture.Row314JointInterior.b41472_23140 = [⟨⟨⟨1881969202,1207959552⟩,27,false⟩,none⟩] from rfl] at hr
      fin_cases hr
      · change (253613523861504 * z + 176659735827250) % 1207959552 = 1881969202 % 1207959552 at hmod; omega
  | b41472_2404Path =>
      rw [show CollatzConjecture.Row314JointInterior.b41472_2404 = [⟨⟨⟨1277989426,1207959552⟩,27,false⟩,none⟩] from rfl] at hr
      fin_cases hr
      · change (253613523861504 * z + 176659735827250) % 1207959552 = 1277989426 % 1207959552 at hmod; omega
  | b41472_30052Path =>
      rw [show CollatzConjecture.Row314JointInterior.b41472_30052 = [⟨⟨⟨66665465650,38654705664⟩,32,false⟩,none⟩,⟨⟨⟨899983786546,521838526464⟩,31,true⟩,none⟩,⟨⟨⟨126560219698,73383542784⟩,25,false⟩,none⟩,⟨⟨⟨1799967568690,1043677052928⟩,32,false⟩,none⟩,⟨⟨⟨899983784242,521838526464⟩,31,false⟩,none⟩,⟨⟨⟨7688533344562,4458050224128⟩,23,false⟩,none⟩,⟨⟨⟨48599124350770,28179280429056⟩,32,true⟩,none⟩,⟨⟨⟨84373479730,48922361856⟩,26,false⟩,none⟩] from rfl] at hr
      fin_cases hr
      · change (253613523861504 * z + 176659735827250) % 38654705664 = 66665465650 % 38654705664 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 521838526464 = 899983786546 % 521838526464 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 73383542784 = 126560219698 % 73383542784 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 1043677052928 = 1799967568690 % 1043677052928 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 521838526464 = 899983784242 % 521838526464 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 4458050224128 = 7688533344562 % 4458050224128 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 28179280429056 = 48599124350770 % 28179280429056 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 48922361856 = 84373479730 % 48922361856 at hmod; omega
  | b41472_34660Path =>
      rw [show CollatzConjecture.Row314JointInterior.b41472_34660 = [⟨⟨⟨438460563250,154618822656⟩,34,false⟩,none⟩,⟨⟨⟨11838435206194,4174708211712⟩,34,false⟩,none⟩,⟨⟨⟨67423588010290,23776267862016⟩,27,true⟩,none⟩,⟨⟨⟨328845422386,115964116992⟩,32,true⟩,none⟩,⟨⟨⟨26636479220530,9393093476352⟩,32,true⟩,none⟩,⟨⟨⟨1917826503819058,676302730297344⟩,35,false⟩,none⟩,⟨⟨⟨1078777408398130,380420285792256⟩,31,false⟩,none⟩,⟨⟨⟨119864156488498,42268920643584⟩,31,true⟩,none⟩,⟨⟨⟨319637750634802,112717121716224⟩,34,true⟩,none⟩,⟨⟨⟨17757652812850,6262062317568⟩,33,false⟩,none⟩,⟨⟨⟨8427948502834,2972033482752⟩,24,false⟩,none⟩,⟨⟨⟨1917826503754546,676302730297344⟩,35,true⟩,none⟩,⟨⟨⟨2666655580978,940369969152⟩,16,true⟩,none⟩,⟨⟨⟨493268133682,173946175488⟩,31,true⟩,none⟩,⟨⟨⟨219230281522,77309411328⟩,33,false⟩,none⟩,⟨⟨⟨3329559843634,1174136684544⟩,29,false⟩,none⟩,⟨⟨⟨1664779921714,587068342272⟩,28,true⟩,none⟩,⟨⟨⟨351164514610,123834728448⟩,21,true⟩,none⟩,⟨⟨⟨2630763332146,927712935936⟩,35,true⟩,none⟩,⟨⟨⟨739902186802,260919263232⟩,30,false⟩,none⟩,⟨⟨⟨53272957450546,18786186952704⟩,33,true⟩,none⟩,⟨⟨⟨175582257202,61917364224⟩,20,false⟩,none⟩,⟨⟨⟨6659119680562,2348273369088⟩,30,true⟩,none⟩,⟨⟨⟨369951093298,130459631616⟩,29,false⟩,none⟩] from rfl] at hr
      fin_cases hr
      · change (253613523861504 * z + 176659735827250) % 154618822656 = 438460563250 % 154618822656 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 4174708211712 = 11838435206194 % 4174708211712 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 23776267862016 = 67423588010290 % 23776267862016 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 115964116992 = 328845422386 % 115964116992 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 9393093476352 = 26636479220530 % 9393093476352 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 676302730297344 = 1917826503819058 % 676302730297344 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 380420285792256 = 1078777408398130 % 380420285792256 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 42268920643584 = 119864156488498 % 42268920643584 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 112717121716224 = 319637750634802 % 112717121716224 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 6262062317568 = 17757652812850 % 6262062317568 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 2972033482752 = 8427948502834 % 2972033482752 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 676302730297344 = 1917826503754546 % 676302730297344 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 940369969152 = 2666655580978 % 940369969152 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 173946175488 = 493268133682 % 173946175488 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 77309411328 = 219230281522 % 77309411328 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 1174136684544 = 3329559843634 % 1174136684544 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 587068342272 = 1664779921714 % 587068342272 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 123834728448 = 351164514610 % 123834728448 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 927712935936 = 2630763332146 % 927712935936 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 260919263232 = 739902186802 % 260919263232 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 18786186952704 = 53272957450546 % 18786186952704 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 61917364224 = 175582257202 % 61917364224 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 2348273369088 = 6659119680562 % 2348273369088 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 130459631616 = 369951093298 % 130459631616 at hmod; omega
  | b41472_19684Path =>
      rw [show CollatzConjecture.Row314JointInterior.b41472_19684 = [⟨⟨⟨57001789234,38654705664⟩,32,false⟩,none⟩,⟨⟨⟨108214334002,73383542784⟩,25,false⟩,none⟩,⟨⟨⟨72142889266,48922361856⟩,26,false⟩,none⟩] from rfl] at hr
      fin_cases hr
      · change (253613523861504 * z + 176659735827250) % 38654705664 = 57001789234 % 38654705664 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 73383542784 = 108214334002 % 73383542784 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 48922361856 = 72142889266 % 48922361856 at hmod; omega
  | b41472_33508Path =>
      rw [show CollatzConjecture.Row314JointInterior.b41472_33508 = [⟨⟨⟨2183959090,1207959552⟩,27,false⟩,none⟩] from rfl] at hr
      fin_cases hr
      · change (253613523861504 * z + 176659735827250) % 1207959552 = 2183959090 % 1207959552 at hmod; omega
  | b41472_10468Path =>
      rw [show CollatzConjecture.Row314JointInterior.b41472_10468 = [⟨⟨⟨1360415026,603979776⟩,26,false⟩,none⟩,⟨⟨⟨18806377365298,8349416423424⟩,35,false⟩,none⟩,⟨⟨⟨13709849099424562,6086724572676096⟩,35,false⟩,none⟩,⟨⟨⟨95207285412658,42268920643584⟩,31,true⟩,none⟩,⟨⟨⟨2089597482802,927712935936⟩,35,false⟩,none⟩,⟨⟨⟨3134396224306,1391569403904⟩,34,true⟩,none⟩,⟨⟨⟨87066560818,38654705664⟩,32,false⟩,none⟩,⟨⟨⟨42314348565298,18786186952704⟩,33,false⟩,none⟩,⟨⟨⟨18806377139506,8349416423424⟩,35,true⟩,none⟩,⟨⟨⟨126943045691698,56358560858112⟩,33,false⟩,none⟩,⟨⟨⟨53554097401138,23776267862016⟩,27,true⟩,none⟩,⟨⟨⟨63471522845746,28179280429056⟩,32,true⟩,none⟩,⟨⟨⟨10578587141170,4696546738176⟩,31,true⟩,none⟩,⟨⟨⟨4701594288178,2087354105856⟩,33,true⟩,none⟩,⟨⟨⟨18806377153330,8349416423424⟩,35,false⟩,none⟩] from rfl] at hr
      fin_cases hr
      · change (253613523861504 * z + 176659735827250) % 603979776 = 1360415026 % 603979776 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 8349416423424 = 18806377365298 % 8349416423424 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 6086724572676096 = 13709849099424562 % 6086724572676096 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 42268920643584 = 95207285412658 % 42268920643584 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 927712935936 = 2089597482802 % 927712935936 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 1391569403904 = 3134396224306 % 1391569403904 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 38654705664 = 87066560818 % 38654705664 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 18786186952704 = 42314348565298 % 18786186952704 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 8349416423424 = 18806377139506 % 8349416423424 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 56358560858112 = 126943045691698 % 56358560858112 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 23776267862016 = 53554097401138 % 23776267862016 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 28179280429056 = 63471522845746 % 28179280429056 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 4696546738176 = 10578587141170 % 4696546738176 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 2087354105856 = 4701594288178 % 2087354105856 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 8349416423424 = 18806377153330 % 8349416423424 at hmod; omega
  | b41472_31204Path =>
      rw [show CollatzConjecture.Row314JointInterior.b41472_31204 = [⟨⟨⟨1662404914,603979776⟩,26,false⟩,none⟩,⟨⟨⟨7660361871154,2783138807808⟩,35,false⟩,none⟩,⟨⟨⟨77561163945010,28179280429056⟩,32,true⟩,none⟩,⟨⟨⟨39897718066,14495514624⟩,29,false⟩,none⟩,⟨⟨⟨359079461938,130459631616⟩,29,false⟩,none⟩,⟨⟨⟨113614986034,41278242816⟩,21,true⟩,none⟩,⟨⟨⟨51707442541618,18786186952704⟩,33,true⟩,none⟩,⟨⟨⟨34471628361010,12524124635136⟩,34,true⟩,none⟩,⟨⟨⟨2553453950770,927712935936⟩,35,false⟩,none⟩,⟨⟨⟨3830180926258,1391569403904⟩,34,true⟩,none⟩,⟨⟨⟨3231715119922,1174136684544⟩,29,false⟩,none⟩,⟨⟨⟨17235813973042,6262062317568⟩,33,true⟩,none⟩,⟨⟨⟨349025232964402,126806761930752⟩,31,false⟩,none⟩,⟨⟨⟨6463430240050,2348273369088⟩,30,true⟩,none⟩,⟨⟨⟨718158914866,260919263232⟩,30,false⟩,none⟩,⟨⟨⟨51707441871154,18786186952704⟩,33,true⟩,none⟩,⟨⟨⟨170422476850,61917364224⟩,20,false⟩,none⟩,⟨⟨⟨6463430233138,2348273369088⟩,30,true⟩,none⟩,⟨⟨⟨359079457330,130459631616⟩,29,false⟩,none⟩] from rfl] at hr
      fin_cases hr
      · change (253613523861504 * z + 176659735827250) % 603979776 = 1662404914 % 603979776 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 2783138807808 = 7660361871154 % 2783138807808 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 28179280429056 = 77561163945010 % 28179280429056 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 14495514624 = 39897718066 % 14495514624 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 130459631616 = 359079461938 % 130459631616 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 41278242816 = 113614986034 % 41278242816 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 18786186952704 = 51707442541618 % 18786186952704 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 12524124635136 = 34471628361010 % 12524124635136 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 927712935936 = 2553453950770 % 927712935936 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 1391569403904 = 3830180926258 % 1391569403904 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 1174136684544 = 3231715119922 % 1174136684544 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 6262062317568 = 17235813973042 % 6262062317568 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 126806761930752 = 349025232964402 % 126806761930752 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 2348273369088 = 6463430240050 % 2348273369088 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 260919263232 = 718158914866 % 260919263232 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 18786186952704 = 51707441871154 % 18786186952704 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 61917364224 = 170422476850 % 61917364224 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 2348273369088 = 6463430233138 % 2348273369088 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 130459631616 = 359079457330 % 130459631616 at hmod; omega
  | b41472_12772Path =>
      rw [show CollatzConjecture.Row314JointInterior.b41472_12772 = [⟨⟨⟨1579979314,1207959552⟩,27,false⟩,none⟩] from rfl] at hr
      fin_cases hr
      · change (253613523861504 * z + 176659735827250) % 1207959552 = 1579979314 % 1207959552 at hmod; omega
  | b41472_26596Path =>
      rw [show CollatzConjecture.Row314JointInterior.b41472_26596 = [⟨⟨⟨816791565106,309237645312⟩,35,false⟩,none⟩,⟨⟨⟨167467795586866,63403380965376⟩,30,true⟩,none⟩,⟨⟨⟨83733897793330,31701690482688⟩,29,false⟩,none⟩,⟨⟨⟨334935591173938,126806761930752⟩,31,true⟩,none⟩,⟨⟨⟨38287104562,14495514624⟩,29,true⟩,none⟩,⟨⟨⟨129218978098,48922361856⟩,26,false⟩,none⟩] from rfl] at hr
      fin_cases hr
      · change (253613523861504 * z + 176659735827250) % 309237645312 = 816791565106 % 309237645312 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 63403380965376 = 167467795586866 % 63403380965376 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 31701690482688 = 83733897793330 % 31701690482688 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 126806761930752 = 334935591173938 % 126806761930752 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 14495514624 = 38287104562 % 14495514624 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 48922361856 = 129218978098 % 48922361856 at hmod; omega
  | b41472_40420Path =>
      rw [show CollatzConjecture.Row314JointInterior.b41472_40420 = [⟨⟨⟨76329142066,38654705664⟩,32,false⟩,none⟩,⟨⟨⟨144906105394,73383542784⟩,25,false⟩,none⟩,⟨⟨⟨2060886831922,1043677052928⟩,32,false⟩,none⟩,⟨⟨⟨1030443415858,521838526464⟩,31,false⟩,none⟩,⟨⟨⟨8803045900594,4458050224128⟩,23,false⟩,none⟩,⟨⟨⟨55643944458034,28179280429056⟩,32,true⟩,none⟩,⟨⟨⟨96604070194,48922361856⟩,26,false⟩,none⟩] from rfl] at hr
      fin_cases hr
      · change (253613523861504 * z + 176659735827250) % 38654705664 = 76329142066 % 38654705664 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 73383542784 = 144906105394 % 73383542784 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 1043677052928 = 2060886831922 % 1043677052928 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 521838526464 = 1030443415858 % 521838526464 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 4458050224128 = 8803045900594 % 4458050224128 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 28179280429056 = 55643944458034 % 28179280429056 at hmod; omega
      · change (253613523861504 * z + 176659735827250) % 48922361856 = 96604070194 % 48922361856 at hmod; omega

theorem not_direct_3 (z : ℕ) :
    ¬ CollatzConjecture.Row314DirectSupport.Donors (253613523861504 * z + 176659735827250) := by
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

theorem not_virtual_3 (z : ℕ) :
    ¬ CollatzConjecture.Row314VirtualLocalRays.Donors (253613523861504 * z + 176659735827250) := by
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

theorem not_lowdonors_3 (z : ℕ) :
    ¬ CollatzConjecture.Row314LocalizedFootprints.LowDonors (253613523861504 * z + 176659735827250) := by
  intro h
  rcases h with h | h | h | h
  · exact not_called_3 z h
  · exact not_interior_3 z h
  · exact not_direct_3 z h
  · exact not_virtual_3 z h

theorem not_floor_3 (z : ℕ) :
    ¬ CollatzConjecture.Row314StratifiedPrice.Floor
      CollatzConjecture.Row314LocalizedFootprints.LowDonors (253613523861504 * z + 176659735827250) := by
  intro h
  rcases h with hLD | ⟨t, hb, -⟩ | ⟨t, hb, -⟩
  · exact not_lowdonors_3 z hLD
  · simp only [CollatzConjecture.Row314StratifiedPrice.parent,
      CollatzConjecture.Row314JointPrice.parent] at hb
    omega
  · simp only [CollatzConjecture.Row314StratifiedPrice.parent,
      CollatzConjecture.Row314JointPrice.parent] at hb
    omega

theorem keep_3 (z : ℕ) :
    CollatzConjecture.Row314StratifiedPrice.Keep
      CollatzConjecture.Row314LocalizedFootprints.LowDonors
      CollatzConjecture.Row314TwoFamilyIndependentFootprints.Donors (253613523861504 * z + 176659735827250) := by
  unfold CollatzConjecture.Row314StratifiedPrice.Keep
    CollatzConjecture.Row314JointPrice.Keep CollatzConjecture.Row314JointPrice.Base
  exact Or.inl (Or.inl (foot_B3 z))

theorem live_B3 (z : ℕ) : CollatzConjecture.ThreeRow224Price.Live (253613523861504 * z + 176659735827250) := by
  refine ⟨?_, Or.inr (by omega)⟩
  unfold CollatzConjecture.ThreeLowPairRank.Open
  refine Or.inr (Or.inr ⟨613401860511 + 880602513408 * z, by omega, ?_⟩)
  push_neg
  refine ⟨by omega, by omega, ?_⟩
  intro g w h1 h2
  have hdvd : (2 : ℕ) ^ 22 ∣ 3 * (253613523861504 * z + 176659735827250) - 278 := by
    have h22 : (2 : ℕ) ^ 22 ∣ 4 ^ (g + 11) := by
      have he : (4 : ℕ) ^ (g + 11) = 2 ^ (2 * (g + 11)) := by
        show ((2 : ℕ) ^ 2) ^ (g + 11) = 2 ^ (2 * (g + 11))
        rw [← pow_mul]
      rw [he]
      exact pow_dvd_pow 2 (by omega)
    obtain ⟨w', hw'⟩ := h22
    refine ⟨w * w', ?_⟩
    have hsub : 3 * (253613523861504 * z + 176659735827250) - 278 = 4 ^ (g + 11) * w := by omega
    rw [hsub, hw']
    ring
  omega


theorem live_D3 (z : ℕ) : CollatzConjecture.ThreeRow224Price.Live (213986410758144 * z + 149056652104498) := by
  refine ⟨?_, Or.inr (by omega)⟩
  unfold CollatzConjecture.ThreeLowPairRank.Open
  refine Or.inr (Or.inr ⟨517557819807 + 743008370688 * z, by omega, ?_⟩)
  push_neg
  refine ⟨by omega, by omega, ?_⟩
  intro g w h1 h2
  have hdvd : (2 : ℕ) ^ 22 ∣ 3 * (213986410758144 * z + 149056652104498) - 278 := by
    have h22 : (2 : ℕ) ^ 22 ∣ 4 ^ (g + 11) := by
      have he : (4 : ℕ) ^ (g + 11) = 2 ^ (2 * (g + 11)) := by
        show ((2 : ℕ) ^ 2) ^ (g + 11) = 2 ^ (2 * (g + 11))
        rw [← pow_mul]
      rw [he]
      exact pow_dvd_pow 2 (by omega)
    obtain ⟨w', hw'⟩ := h22
    refine ⟨w * w', ?_⟩
    have hsub : 3 * (213986410758144 * z + 149056652104498) - 278 = 4 ^ (g + 11) * w := by omega
    rw [hsub, hw']
    ring
  omega


theorem fee_B_3 (z : ℕ) :
    CollatzConjecture.Row314TwoFamilyIndependentPointed.fee (253613523861504 * z + 176659735827250) = 2 ^ 65 := by
  have hmiddle : CollatzConjecture.Row314StratifiedPrice.Middle (253613523861504 * z + 176659735827250) := by
    unfold CollatzConjecture.Row314StratifiedPrice.Middle
    exact Or.inl (foot_B3 z)
  simp only [CollatzConjecture.Row314TwoFamilyIndependentPointed.fee]
  rw [CollatzConjecture.Row314TwoFamilyPrice.off_six _ (by omega),
    CollatzConjecture.Row314FlexiblePrice.at_not_one _ (by omega)]
  unfold CollatzConjecture.Row314StratifiedPrice.price
  rw [if_pos ⟨by omega, not_raised_B3 z⟩,
    if_neg (not_not_intro (keep_3 z)), if_neg (not_floor_3 z), if_pos hmiddle]
  rfl

theorem fee_D_le_3 (z : ℕ) :
    CollatzConjecture.Row314TwoFamilyIndependentPointed.fee (213986410758144 * z + 149056652104498) ≤ 2 ^ 65 := by
  simp only [CollatzConjecture.Row314TwoFamilyIndependentPointed.fee]
  rw [CollatzConjecture.Row314TwoFamilyPrice.off_six _ (by omega),
    CollatzConjecture.Row314FlexiblePrice.at_not_one _ (by omega)]
  exact CollatzConjecture.Row314StratifiedPrice.of_foot _ (by omega)
    (not_raised_D3 z) (foot_D3 z)

theorem stock_lt_3 (z : ℕ) :
    CollatzConjecture.Row314CostedPointed.oldWeight
        CollatzConjecture.Row314FootRank.high
        CollatzConjecture.Row314TwoFamilyIndependentPointed.fee (213986410758144 * z + 149056652104498) <
      CollatzConjecture.Row314CostedPointed.oldWeight
        CollatzConjecture.Row314FootRank.high
        CollatzConjecture.Row314TwoFamilyIndependentPointed.fee (253613523861504 * z + 176659735827250) := by
  simp only [CollatzConjecture.Row314CostedPointed.oldWeight,
    CollatzConjecture.Row314TariffBottom.weight]
  rw [CollatzConjecture.ThreeRow314Price.at_open314 (live_D3 z) (by omega),
    CollatzConjecture.ThreeRow314Price.at_open314 (live_B3 z) (by omega)]
  have h1 : CollatzConjecture.Row314TwoFamilyIndependentPointed.fee (213986410758144 * z + 149056652104498) * (213986410758144 * z + 149056652104498)
      ≤ 2 ^ 65 * (213986410758144 * z + 149056652104498) := Nat.mul_le_mul_right _ (fee_D_le_3 z)
  have h3 : (2 : ℕ) ^ 65 * (213986410758144 * z + 149056652104498) < 2 ^ 65 * (253613523861504 * z + 176659735827250) :=
    Nat.mul_lt_mul_of_pos_left (by omega) (by decide)
  have hfee : (2 : ℕ) ^ 65 * (253613523861504 * z + 176659735827250)
      = CollatzConjecture.Row314TwoFamilyIndependentPointed.fee (253613523861504 * z + 176659735827250) * (253613523861504 * z + 176659735827250) :=
    (congrArg (· * (253613523861504 * z + 176659735827250)) (fee_B_3 z)).symm
  show CollatzConjecture.Row314TwoFamilyIndependentPointed.fee (213986410758144 * z + 149056652104498) * (213986410758144 * z + 149056652104498) < CollatzConjecture.Row314TwoFamilyIndependentPointed.fee (253613523861504 * z + 176659735827250) * (253613523861504 * z + 176659735827250)
  calc CollatzConjecture.Row314TwoFamilyIndependentPointed.fee (213986410758144 * z + 149056652104498) * (213986410758144 * z + 149056652104498) ≤ 2 ^ 65 * (213986410758144 * z + 149056652104498) := h1
    _ < 2 ^ 65 * (253613523861504 * z + 176659735827250) := h3
    _ = CollatzConjecture.Row314TwoFamilyIndependentPointed.fee (253613523861504 * z + 176659735827250) * (253613523861504 * z + 176659735827250) := hfee

theorem paid_row_3 (z : ℕ) :
    CollatzConjecture.Row314CommonRank.Paid
      (CollatzConjecture.Row314CostedPointed.oldWeight
        CollatzConjecture.Row314FootRank.high
        CollatzConjecture.Row314TwoFamilyIndependentPointed.fee)
      (((253613523861504 * z + 176659735827250) - 82) / 288) := by
  have hparent : CollatzConjecture.Row314CommonRank.parent (((253613523861504 * z + 176659735827250) - 82) / 288)
      = (253613523861504 * z + 176659735827250) := by
    simp only [CollatzConjecture.Row314CommonRank.parent]
    omega
  refine Or.inr (Or.inr (Or.inl ⟨(213986410758144 * z + 149056652104498), by omega, by omega, ?_, ?_, ?_⟩))
  · rw [hparent]
    exact stock_lt_3 z
  · rw [hparent]
    exact ⟨32, 27, by rw [armB3_lo z, armD3_lo z]⟩
  · rw [hparent,
      show 9 * (253613523861504 * z + 176659735827250) - 1 = 2282521714753536 * z + 1589937622445249 from by omega,
      show 9 * (213986410758144 * z + 149056652104498) - 1 = 1925877696823296 * z + 1341509868940481 from by omega]
    exact ⟨32, 27, by rw [armB3_up z, armD3_up z]⟩

end SparseMiddleDonorPaid
