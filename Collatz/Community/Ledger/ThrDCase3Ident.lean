import Mathlib
import Collatz.Community.Ledger.ThrDCase34Thr
import Collatz.Community.Ledger.ThrDNormalizedIdent
import Collatz.Community.Ledger.ThrDIdentFeed

/-! [lean-c] Stage 35 draft for lean-18a4a177c455: case (iii),
both z branches, specialized to the identified
e1 = (z+9/4)/2^D, e2 = (9/4)/2^D (stage 31 bounds, D >= 3),
feeding thr_D directly via stage 32.  Identification of z, z3,
corr with the (3,1) parameters is a later stage, NOT claimed. -/

namespace CollatzConjecture.ThrDCase3Ident

open CollatzConjecture.ThrDCase34Thr
open CollatzConjecture.ThrDNormalizedIdent
open CollatzConjecture.ThrDIdentFeed

theorem case_iii_gt_lt_normalized_ident {AN corr z z3 : ℝ} {D : ℕ}
    (hz1 : 8 / 3 < z) (hz2 : z ≤ 3) (hz3 : 3 * z / 4 ≤ z3)
    (hAN : AN ≤ 1 / 8 + 11 / (64 * z3) + corr) (hcorr : corr ≤ 1 / 144)
    (hD : 3 ≤ D) :
    AN < min ((2 * z + 1 / 2) / (8 * z - (z + 9 / 4) / 2 ^ D))
      ((5 / 2) / (4 * z - (9 / 4) / 2 ^ D)) := by
  obtain ⟨he1, hd1, he2, hd2⟩ := e1_e2_bounds (z := z) (D := D) (by linarith) hD
  exact case_iii_gt_lt_normalized_thr hz1 hz2 hz3 hAN hcorr he1 hd1 he2 hd2

theorem case_iii_le_lt_normalized_ident {AN corr z z3 : ℝ} {D : ℕ}
    (hz1 : 2 < z) (hz2 : z ≤ 8 / 3) (hz3 : 9 * z / 8 ≤ z3)
    (hAN : AN ≤ 1 / 8 + 11 / (64 * z3) + corr) (hcorr : corr ≤ 5 / 96)
    (hD : 3 ≤ D) :
    AN < min ((2 * z + 1 / 2) / (8 * z - (z + 9 / 4) / 2 ^ D))
      ((5 / 2) / (4 * z - (9 / 4) / 2 ^ D)) := by
  obtain ⟨he1, hd1, he2, hd2⟩ := e1_e2_bounds hz1 hD
  exact case_iii_le_lt_normalized_thr hz1 hz2 hz3 hAN hcorr he1 hd1 he2 hd2

theorem min_le_thrD_of_case_iii_gt {cA cM AN corr z z3 W : ℝ} {D : ℕ}
    (hW : W = z * 2 ^ (D + 2)) (hcA : cA = AN / 2 ^ D)
    (hz1 : 8 / 3 < z) (hz2 : z ≤ 3) (hz3 : 3 * z / 4 ≤ z3)
    (hAN : AN ≤ 1 / 8 + 11 / (64 * z3) + corr) (hcorr : corr ≤ 1 / 144)
    (hD : 3 ≤ D) :
    min cA cM
      ≤ min ((2 * z + 1 / 2) / (2 * W - z - 9 / 4))
          ((5 / 2) / (W - 9 / 4)) :=
  min_le_thrD_of_case_lt hW hcA
    (case_iii_gt_lt_normalized_ident hz1 hz2 hz3 hAN hcorr hD)

theorem min_le_thrD_of_case_iii_le {cA cM AN corr z z3 W : ℝ} {D : ℕ}
    (hW : W = z * 2 ^ (D + 2)) (hcA : cA = AN / 2 ^ D)
    (hz1 : 2 < z) (hz2 : z ≤ 8 / 3) (hz3 : 9 * z / 8 ≤ z3)
    (hAN : AN ≤ 1 / 8 + 11 / (64 * z3) + corr) (hcorr : corr ≤ 5 / 96)
    (hD : 3 ≤ D) :
    min cA cM
      ≤ min ((2 * z + 1 / 2) / (2 * W - z - 9 / 4))
          ((5 / 2) / (W - 9 / 4)) :=
  min_le_thrD_of_case_lt hW hcA
    (case_iii_le_lt_normalized_ident hz1 hz2 hz3 hAN hcorr hD)

theorem cA_lt_thrD_of_case_iii_gt {cA AN corr z z3 W : ℝ} {D : ℕ}
    (hW : W = z * 2 ^ (D + 2)) (hcA : cA = AN / 2 ^ D)
    (hz1 : 8 / 3 < z) (hz2 : z ≤ 3) (hz3 : 3 * z / 4 ≤ z3)
    (hAN : AN ≤ 1 / 8 + 11 / (64 * z3) + corr) (hcorr : corr ≤ 1 / 144)
    (hD : 3 ≤ D) :
    cA < min ((2 * z + 1 / 2) / (2 * W - z - 9 / 4))
          ((5 / 2) / (W - 9 / 4)) := by
  rw [thrD_eq_normalized_div z W D hW, hcA]
  gcongr
  exact case_iii_gt_lt_normalized_ident hz1 hz2 hz3 hAN hcorr hD

theorem cA_lt_thrD_of_case_iii_le {cA AN corr z z3 W : ℝ} {D : ℕ}
    (hW : W = z * 2 ^ (D + 2)) (hcA : cA = AN / 2 ^ D)
    (hz1 : 2 < z) (hz2 : z ≤ 8 / 3) (hz3 : 9 * z / 8 ≤ z3)
    (hAN : AN ≤ 1 / 8 + 11 / (64 * z3) + corr) (hcorr : corr ≤ 5 / 96)
    (hD : 3 ≤ D) :
    cA < min ((2 * z + 1 / 2) / (2 * W - z - 9 / 4))
          ((5 / 2) / (W - 9 / 4)) := by
  rw [thrD_eq_normalized_div z W D hW, hcA]
  gcongr
  exact case_iii_le_lt_normalized_ident hz1 hz2 hz3 hAN hcorr hD

end CollatzConjecture.ThrDCase3Ident
