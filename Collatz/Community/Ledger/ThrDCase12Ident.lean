import Mathlib
import Collatz.Community.Ledger.ThrDCase12Thr
import Collatz.Community.Ledger.ThrDNormalizedIdent
import Collatz.Community.Ledger.ThrDIdentFeed

/-! [lean-c] Stage 34 draft for lean-18a4a177c455: cases (i)/(ii)
specialized to the identified e1 = (z+9/4)/2^D, e2 = (9/4)/2^D
(stage 31 bounds, D >= 3), feeding thr_D directly via stage 32.
Identification of z with z*(D) and of AN with a case root is a
later stage, NOT claimed here. -/

namespace CollatzConjecture.ThrDCase12Ident

open CollatzConjecture.ThrDCase12Thr
open CollatzConjecture.ThrDNormalizedIdent
open CollatzConjecture.ThrDIdentFeed

theorem case_i_lt_normalized_ident {AN A0 eps z : ℝ} {D : ℕ}
    (hAN : AN ≤ A0 / (1 - eps)) (hA0 : 0 ≤ A0)
    (hA : A0 ≤ (1 / 2) * (9 / 32)) (heps : eps ≤ 17 / 1024)
    (hz1 : 2 < z) (hz2 : z ≤ 3) (hD : 3 ≤ D) :
    AN < min ((2 * z + 1 / 2) / (8 * z - (z + 9 / 4) / 2 ^ D))
      ((5 / 2) / (4 * z - (9 / 4) / 2 ^ D)) := by
  obtain ⟨he1, hd1, he2, hd2⟩ := e1_e2_bounds hz1 hD
  exact case_i_lt_normalized_thr hAN hA0 hA heps hz1 hz2 he1 hd1 he2 hd2

theorem case_ii_lt_normalized_ident {AN A0 eps z : ℝ} {D : ℕ}
    (hAN : AN ≤ A0 / (1 - eps)) (hA0 : 0 ≤ A0)
    (hA : A0 ≤ 43 / 256) (heps : eps ≤ 17 / 512)
    (hz1 : 2 < z) (hz2 : z ≤ 3) (hD : 3 ≤ D) :
    AN < min ((2 * z + 1 / 2) / (8 * z - (z + 9 / 4) / 2 ^ D))
      ((5 / 2) / (4 * z - (9 / 4) / 2 ^ D)) := by
  obtain ⟨he1, hd1, he2, hd2⟩ := e1_e2_bounds hz1 hD
  exact case_ii_lt_normalized_thr hAN hA0 hA heps hz1 hz2 he1 hd1 he2 hd2

theorem min_le_thrD_of_case_i {cA cM AN A0 eps z W : ℝ} {D : ℕ}
    (hW : W = z * 2 ^ (D + 2)) (hcA : cA = AN / 2 ^ D)
    (hAN : AN ≤ A0 / (1 - eps)) (hA0 : 0 ≤ A0)
    (hA : A0 ≤ (1 / 2) * (9 / 32)) (heps : eps ≤ 17 / 1024)
    (hz1 : 2 < z) (hz2 : z ≤ 3) (hD : 3 ≤ D) :
    min cA cM
      ≤ min ((2 * z + 1 / 2) / (2 * W - z - 9 / 4))
          ((5 / 2) / (W - 9 / 4)) :=
  min_le_thrD_of_case_lt hW hcA
    (case_i_lt_normalized_ident hAN hA0 hA heps hz1 hz2 hD)

theorem min_le_thrD_of_case_ii {cA cM AN A0 eps z W : ℝ} {D : ℕ}
    (hW : W = z * 2 ^ (D + 2)) (hcA : cA = AN / 2 ^ D)
    (hAN : AN ≤ A0 / (1 - eps)) (hA0 : 0 ≤ A0)
    (hA : A0 ≤ 43 / 256) (heps : eps ≤ 17 / 512)
    (hz1 : 2 < z) (hz2 : z ≤ 3) (hD : 3 ≤ D) :
    min cA cM
      ≤ min ((2 * z + 1 / 2) / (2 * W - z - 9 / 4))
          ((5 / 2) / (W - 9 / 4)) :=
  min_le_thrD_of_case_lt hW hcA
    (case_ii_lt_normalized_ident hAN hA0 hA heps hz1 hz2 hD)

theorem cA_lt_thrD_of_case_i {cA AN A0 eps z W : ℝ} {D : ℕ}
    (hW : W = z * 2 ^ (D + 2)) (hcA : cA = AN / 2 ^ D)
    (hAN : AN ≤ A0 / (1 - eps)) (hA0 : 0 ≤ A0)
    (hA : A0 ≤ (1 / 2) * (9 / 32)) (heps : eps ≤ 17 / 1024)
    (hz1 : 2 < z) (hz2 : z ≤ 3) (hD : 3 ≤ D) :
    cA < min ((2 * z + 1 / 2) / (2 * W - z - 9 / 4))
          ((5 / 2) / (W - 9 / 4)) := by
  rw [thrD_eq_normalized_div z W D hW, hcA]
  gcongr
  exact case_i_lt_normalized_ident hAN hA0 hA heps hz1 hz2 hD

theorem cA_lt_thrD_of_case_ii {cA AN A0 eps z W : ℝ} {D : ℕ}
    (hW : W = z * 2 ^ (D + 2)) (hcA : cA = AN / 2 ^ D)
    (hAN : AN ≤ A0 / (1 - eps)) (hA0 : 0 ≤ A0)
    (hA : A0 ≤ 43 / 256) (heps : eps ≤ 17 / 512)
    (hz1 : 2 < z) (hz2 : z ≤ 3) (hD : 3 ≤ D) :
    cA < min ((2 * z + 1 / 2) / (2 * W - z - 9 / 4))
          ((5 / 2) / (W - 9 / 4)) := by
  rw [thrD_eq_normalized_div z W D hW, hcA]
  gcongr
  exact case_ii_lt_normalized_ident hAN hA0 hA heps hz1 hz2 hD

end CollatzConjecture.ThrDCase12Ident
