import Mathlib
import Collatz.Community.Ledger.QBCdeaPerDeltaFinal
import Collatz.Community.Ledger.QBCdeaPerDelta9Final
import Collatz.Community.Ledger.QBCdeaPerDelta13Final

/- [lean-e] PREP do-not-submit: combined consumer D=3..20 joining
8416 (D=3..8), afa2 (D=9..12), 4ccee (D=13..20) identification-
hypothesis finals. Seq-gated behind QBCdeaPerDelta9Final and
QBCdeaPerDelta13Final landings. Beta identification NOT established
(caller hypotheses hidA/hidD/hidM). thrAll is the sum of the three
range threshold functions, each zero outside its own range, so on
D=3..20 it equals the applicable range threshold. -/

open CollatzConjecture.QBCdeaPerDelta
open CollatzConjecture.QBCdeaPerDelta9
open CollatzConjecture.QBCdeaPerDelta13
open CollatzConjecture.QBCdeaPerDeltaFinal
open CollatzConjecture.QBCdeaPerDelta9Final
open CollatzConjecture.QBCdeaPerDelta13Final

namespace CollatzConjecture.QBCdeaPerDeltaAllFinal

noncomputable def thrAll (D : ℕ) : ℝ := thr D + thr9 D + thr13 D

theorem cdea_le_max_partners_all {D delta a d s : ℕ} {c : ℝ}
    {bCDEA bACDE bDEAC bEACD : ℝ}
    (hDlo : 3 ≤ D) (hDhi : D ≤ 20)
    (hdelta : D ≤ delta) (hc1 : thrAll D ≤ c) (hc2 : c < 2)
    (hidA : bACDE = bCDEA + diffA c (c + 2) ((1 / 2 : ℝ) ^ a)
      ((1 / 2 : ℝ) ^ (s + delta)) ((3 / 2 : ℝ) ^ d) ((3 / 2 : ℝ) ^ s))
    (hidD : bDEAC = bCDEA + diffD c (c + 2) ((1 / 2 : ℝ) ^ a)
      ((1 / 2 : ℝ) ^ (s + delta)) ((3 / 2 : ℝ) ^ d) ((3 / 2 : ℝ) ^ s))
    (hidM : bEACD = bCDEA + diffM c (c + 2) ((1 / 2 : ℝ) ^ a)
      ((3 / 2 : ℝ) ^ s) ((3 / 2 : ℝ) ^ d) a) :
    bCDEA ≤ max (max bACDE bDEAC) bEACD := by
  interval_cases D
  · exact cdea_le_max_partners (by norm_num) hdelta
      (by simpa [thrAll, thr, thr9, thr13] using hc1) hc2 hidA hidD hidM
  · exact cdea_le_max_partners (by norm_num) hdelta
      (by simpa [thrAll, thr, thr9, thr13] using hc1) hc2 hidA hidD hidM
  · exact cdea_le_max_partners (by norm_num) hdelta
      (by simpa [thrAll, thr, thr9, thr13] using hc1) hc2 hidA hidD hidM
  · exact cdea_le_max_partners (by norm_num) hdelta
      (by simpa [thrAll, thr, thr9, thr13] using hc1) hc2 hidA hidD hidM
  · exact cdea_le_max_partners (by norm_num) hdelta
      (by simpa [thrAll, thr, thr9, thr13] using hc1) hc2 hidA hidD hidM
  · exact cdea_le_max_partners (by norm_num) hdelta
      (by simpa [thrAll, thr, thr9, thr13] using hc1) hc2 hidA hidD hidM
  · exact cdea_le_max_partners9 (by norm_num) hdelta
      (by simpa [thrAll, thr, thr9, thr13] using hc1) hc2 hidA hidD hidM
  · exact cdea_le_max_partners9 (by norm_num) hdelta
      (by simpa [thrAll, thr, thr9, thr13] using hc1) hc2 hidA hidD hidM
  · exact cdea_le_max_partners9 (by norm_num) hdelta
      (by simpa [thrAll, thr, thr9, thr13] using hc1) hc2 hidA hidD hidM
  · exact cdea_le_max_partners9 (by norm_num) hdelta
      (by simpa [thrAll, thr, thr9, thr13] using hc1) hc2 hidA hidD hidM
  · exact cdea_le_max_partners13 (by norm_num) hdelta
      (by simpa [thrAll, thr, thr9, thr13] using hc1) hc2 hidA hidD hidM
  · exact cdea_le_max_partners13 (by norm_num) hdelta
      (by simpa [thrAll, thr, thr9, thr13] using hc1) hc2 hidA hidD hidM
  · exact cdea_le_max_partners13 (by norm_num) hdelta
      (by simpa [thrAll, thr, thr9, thr13] using hc1) hc2 hidA hidD hidM
  · exact cdea_le_max_partners13 (by norm_num) hdelta
      (by simpa [thrAll, thr, thr9, thr13] using hc1) hc2 hidA hidD hidM
  · exact cdea_le_max_partners13 (by norm_num) hdelta
      (by simpa [thrAll, thr, thr9, thr13] using hc1) hc2 hidA hidD hidM
  · exact cdea_le_max_partners13 (by norm_num) hdelta
      (by simpa [thrAll, thr, thr9, thr13] using hc1) hc2 hidA hidD hidM
  · exact cdea_le_max_partners13 (by norm_num) hdelta
      (by simpa [thrAll, thr, thr9, thr13] using hc1) hc2 hidA hidD hidM
  · exact cdea_le_max_partners13 (by norm_num) hdelta
      (by simpa [thrAll, thr, thr9, thr13] using hc1) hc2 hidA hidD hidM

theorem thrAll_pos {D : ℕ} (hDlo : 3 ≤ D) (hDhi : D ≤ 20) :
    0 < thrAll D := by
  interval_cases D <;> norm_num [thrAll, thr, thr9, thr13]

theorem thrAll_lt_two {D : ℕ} (hDlo : 3 ≤ D) (hDhi : D ≤ 20) :
    thrAll D < 2 := by
  interval_cases D <;> norm_num [thrAll, thr, thr9, thr13]

theorem thrAll_succ_lt {D : ℕ} (hDlo : 3 ≤ D) (hDhi : D < 20) :
    thrAll (D + 1) < thrAll D := by
  interval_cases D <;> norm_num [thrAll, thr, thr9, thr13]

theorem thrAll_le_thr_three {D : ℕ} (hDlo : 3 ≤ D) (hDhi : D ≤ 20) :
    thrAll D ≤ thrAll 3 := by
  interval_cases D <;> norm_num [thrAll, thr, thr9, thr13]

theorem cdea_le_max_partners_all_at_thr {D delta a d s : ℕ}
    {bCDEA bACDE bDEAC bEACD : ℝ}
    (hDlo : 3 ≤ D) (hDhi : D ≤ 20) (hdelta : D ≤ delta)
    (hidA : bACDE = bCDEA + diffA (thrAll D) (thrAll D + 2)
      ((1 / 2 : ℝ) ^ a) ((1 / 2 : ℝ) ^ (s + delta))
      ((3 / 2 : ℝ) ^ d) ((3 / 2 : ℝ) ^ s))
    (hidD : bDEAC = bCDEA + diffD (thrAll D) (thrAll D + 2)
      ((1 / 2 : ℝ) ^ a) ((1 / 2 : ℝ) ^ (s + delta))
      ((3 / 2 : ℝ) ^ d) ((3 / 2 : ℝ) ^ s))
    (hidM : bEACD = bCDEA + diffM (thrAll D) (thrAll D + 2)
      ((1 / 2 : ℝ) ^ a) ((3 / 2 : ℝ) ^ s) ((3 / 2 : ℝ) ^ d) a) :
    bCDEA ≤ max (max bACDE bDEAC) bEACD :=
  cdea_le_max_partners_all hDlo hDhi hdelta le_rfl
    (thrAll_lt_two hDlo hDhi) hidA hidD hidM

theorem exists_partner_ge_cdea_all {D delta a d s : ℕ} {c : ℝ}
    {bCDEA bACDE bDEAC bEACD : ℝ}
    (hDlo : 3 ≤ D) (hDhi : D ≤ 20)
    (hdelta : D ≤ delta) (hc1 : thrAll D ≤ c) (hc2 : c < 2)
    (hidA : bACDE = bCDEA + diffA c (c + 2) ((1 / 2 : ℝ) ^ a)
      ((1 / 2 : ℝ) ^ (s + delta)) ((3 / 2 : ℝ) ^ d) ((3 / 2 : ℝ) ^ s))
    (hidD : bDEAC = bCDEA + diffD c (c + 2) ((1 / 2 : ℝ) ^ a)
      ((1 / 2 : ℝ) ^ (s + delta)) ((3 / 2 : ℝ) ^ d) ((3 / 2 : ℝ) ^ s))
    (hidM : bEACD = bCDEA + diffM c (c + 2) ((1 / 2 : ℝ) ^ a)
      ((3 / 2 : ℝ) ^ s) ((3 / 2 : ℝ) ^ d) a) :
    (bCDEA ≤ bACDE) ∨ (bCDEA ≤ bDEAC) ∨ (bCDEA ≤ bEACD) := by
  have h := cdea_le_max_partners_all hDlo hDhi hdelta hc1 hc2 hidA hidD hidM
  by_contra hcon
  push_neg at hcon
  have hmax : max (max bACDE bDEAC) bEACD < bCDEA := by
    rw [max_lt_iff, max_lt_iff]
    exact ⟨⟨hcon.1, hcon.2.1⟩, hcon.2.2⟩
  exact not_lt_of_ge h hmax

theorem exists_partner_ge_cdea_all_at_thr {D delta a d s : ℕ}
    {bCDEA bACDE bDEAC bEACD : ℝ}
    (hDlo : 3 ≤ D) (hDhi : D ≤ 20) (hdelta : D ≤ delta)
    (hidA : bACDE = bCDEA + diffA (thrAll D) (thrAll D + 2)
      ((1 / 2 : ℝ) ^ a) ((1 / 2 : ℝ) ^ (s + delta))
      ((3 / 2 : ℝ) ^ d) ((3 / 2 : ℝ) ^ s))
    (hidD : bDEAC = bCDEA + diffD (thrAll D) (thrAll D + 2)
      ((1 / 2 : ℝ) ^ a) ((1 / 2 : ℝ) ^ (s + delta))
      ((3 / 2 : ℝ) ^ d) ((3 / 2 : ℝ) ^ s))
    (hidM : bEACD = bCDEA + diffM (thrAll D) (thrAll D + 2)
      ((1 / 2 : ℝ) ^ a) ((3 / 2 : ℝ) ^ s) ((3 / 2 : ℝ) ^ d) a) :
    (bCDEA ≤ bACDE) ∨ (bCDEA ≤ bDEAC) ∨ (bCDEA ≤ bEACD) :=
  exists_partner_ge_cdea_all hDlo hDhi hdelta le_rfl
    (thrAll_lt_two hDlo hDhi) hidA hidD hidM

theorem thrAll_le_of_le {D E : ℕ} (hDlo : 3 ≤ D) (hDE : D ≤ E) (hEhi : E ≤ 20) :
    thrAll E ≤ thrAll D := by
  have hDhi : D ≤ 20 := le_trans hDE hEhi
  have hElo : 3 ≤ E := le_trans hDlo hDE
  interval_cases D <;> interval_cases E <;>
    norm_num [thrAll, thr, thr9, thr13] at hDE ⊢ <;> linarith

theorem cdea_le_max_partners_all_uniform {D delta a d s : ℕ} {c : ℝ}
    {bCDEA bACDE bDEAC bEACD : ℝ}
    (hDlo : 3 ≤ D) (hDhi : D ≤ 20)
    (hdelta : D ≤ delta) (hc1 : thrAll 3 ≤ c) (hc2 : c < 2)
    (hidA : bACDE = bCDEA + diffA c (c + 2) ((1 / 2 : ℝ) ^ a)
      ((1 / 2 : ℝ) ^ (s + delta)) ((3 / 2 : ℝ) ^ d) ((3 / 2 : ℝ) ^ s))
    (hidD : bDEAC = bCDEA + diffD c (c + 2) ((1 / 2 : ℝ) ^ a)
      ((1 / 2 : ℝ) ^ (s + delta)) ((3 / 2 : ℝ) ^ d) ((3 / 2 : ℝ) ^ s))
    (hidM : bEACD = bCDEA + diffM c (c + 2) ((1 / 2 : ℝ) ^ a)
      ((3 / 2 : ℝ) ^ s) ((3 / 2 : ℝ) ^ d) a) :
    bCDEA ≤ max (max bACDE bDEAC) bEACD :=
  cdea_le_max_partners_all hDlo hDhi hdelta
    (le_trans (thrAll_le_thr_three hDlo hDhi) hc1) hc2 hidA hidD hidM

theorem exists_partner_ge_cdea_all_uniform {D delta a d s : ℕ} {c : ℝ}
    {bCDEA bACDE bDEAC bEACD : ℝ}
    (hDlo : 3 ≤ D) (hDhi : D ≤ 20)
    (hdelta : D ≤ delta) (hc1 : thrAll 3 ≤ c) (hc2 : c < 2)
    (hidA : bACDE = bCDEA + diffA c (c + 2) ((1 / 2 : ℝ) ^ a)
      ((1 / 2 : ℝ) ^ (s + delta)) ((3 / 2 : ℝ) ^ d) ((3 / 2 : ℝ) ^ s))
    (hidD : bDEAC = bCDEA + diffD c (c + 2) ((1 / 2 : ℝ) ^ a)
      ((1 / 2 : ℝ) ^ (s + delta)) ((3 / 2 : ℝ) ^ d) ((3 / 2 : ℝ) ^ s))
    (hidM : bEACD = bCDEA + diffM c (c + 2) ((1 / 2 : ℝ) ^ a)
      ((3 / 2 : ℝ) ^ s) ((3 / 2 : ℝ) ^ d) a) :
    (bCDEA ≤ bACDE) ∨ (bCDEA ≤ bDEAC) ∨ (bCDEA ≤ bEACD) :=
  exists_partner_ge_cdea_all hDlo hDhi hdelta
    (le_trans (thrAll_le_thr_three hDlo hDhi) hc1) hc2 hidA hidD hidM

theorem thrAll_eq_thr {D : ℕ} (hDlo : 3 ≤ D) (hDhi : D ≤ 8) :
    thrAll D = thr D := by
  interval_cases D <;> norm_num [thrAll, thr, thr9, thr13]

theorem thrAll_eq_thr9 {D : ℕ} (hDlo : 9 ≤ D) (hDhi : D ≤ 12) :
    thrAll D = thr9 D := by
  interval_cases D <;> norm_num [thrAll, thr, thr9, thr13]

theorem thrAll_eq_thr13 {D : ℕ} (hDlo : 13 ≤ D) (hDhi : D ≤ 20) :
    thrAll D = thr13 D := by
  interval_cases D <;> norm_num [thrAll, thr, thr9, thr13]

theorem cdea_le_max_partners_all_of_le {D E delta a d s : ℕ} {c : ℝ}
    {bCDEA bACDE bDEAC bEACD : ℝ}
    (hElo : 3 ≤ E) (hED : E ≤ D) (hDhi : D ≤ 20)
    (hdelta : D ≤ delta) (hc1 : thrAll E ≤ c) (hc2 : c < 2)
    (hidA : bACDE = bCDEA + diffA c (c + 2) ((1 / 2 : ℝ) ^ a)
      ((1 / 2 : ℝ) ^ (s + delta)) ((3 / 2 : ℝ) ^ d) ((3 / 2 : ℝ) ^ s))
    (hidD : bDEAC = bCDEA + diffD c (c + 2) ((1 / 2 : ℝ) ^ a)
      ((1 / 2 : ℝ) ^ (s + delta)) ((3 / 2 : ℝ) ^ d) ((3 / 2 : ℝ) ^ s))
    (hidM : bEACD = bCDEA + diffM c (c + 2) ((1 / 2 : ℝ) ^ a)
      ((3 / 2 : ℝ) ^ s) ((3 / 2 : ℝ) ^ d) a) :
    bCDEA ≤ max (max bACDE bDEAC) bEACD :=
  cdea_le_max_partners_all (le_trans hElo hED) hDhi hdelta
    (le_trans (thrAll_le_of_le hElo hED hDhi) hc1) hc2 hidA hidD hidM

theorem exists_partner_ge_cdea_all_of_le {D E delta a d s : ℕ} {c : ℝ}
    {bCDEA bACDE bDEAC bEACD : ℝ}
    (hElo : 3 ≤ E) (hED : E ≤ D) (hDhi : D ≤ 20)
    (hdelta : D ≤ delta) (hc1 : thrAll E ≤ c) (hc2 : c < 2)
    (hidA : bACDE = bCDEA + diffA c (c + 2) ((1 / 2 : ℝ) ^ a)
      ((1 / 2 : ℝ) ^ (s + delta)) ((3 / 2 : ℝ) ^ d) ((3 / 2 : ℝ) ^ s))
    (hidD : bDEAC = bCDEA + diffD c (c + 2) ((1 / 2 : ℝ) ^ a)
      ((1 / 2 : ℝ) ^ (s + delta)) ((3 / 2 : ℝ) ^ d) ((3 / 2 : ℝ) ^ s))
    (hidM : bEACD = bCDEA + diffM c (c + 2) ((1 / 2 : ℝ) ^ a)
      ((3 / 2 : ℝ) ^ s) ((3 / 2 : ℝ) ^ d) a) :
    (bCDEA ≤ bACDE) ∨ (bCDEA ≤ bDEAC) ∨ (bCDEA ≤ bEACD) :=
  exists_partner_ge_cdea_all (le_trans hElo hED) hDhi hdelta
    (le_trans (thrAll_le_of_le hElo hED hDhi) hc1) hc2 hidA hidD hidM

theorem thrAll_pos_and_lt_two {D : ℕ} (hDlo : 3 ≤ D) (hDhi : D ≤ 20) :
    0 < thrAll D ∧ thrAll D < 2 :=
  ⟨thrAll_pos hDlo hDhi, thrAll_lt_two hDlo hDhi⟩

theorem cdea_le_max_partners_all_at_thr_three {D delta a d s : ℕ}
    {bCDEA bACDE bDEAC bEACD : ℝ}
    (hDlo : 3 ≤ D) (hDhi : D ≤ 20) (hdelta : D ≤ delta)
    (hidA : bACDE = bCDEA + diffA (thrAll 3) (thrAll 3 + 2)
      ((1 / 2 : ℝ) ^ a) ((1 / 2 : ℝ) ^ (s + delta))
      ((3 / 2 : ℝ) ^ d) ((3 / 2 : ℝ) ^ s))
    (hidD : bDEAC = bCDEA + diffD (thrAll 3) (thrAll 3 + 2)
      ((1 / 2 : ℝ) ^ a) ((1 / 2 : ℝ) ^ (s + delta))
      ((3 / 2 : ℝ) ^ d) ((3 / 2 : ℝ) ^ s))
    (hidM : bEACD = bCDEA + diffM (thrAll 3) (thrAll 3 + 2)
      ((1 / 2 : ℝ) ^ a) ((3 / 2 : ℝ) ^ s) ((3 / 2 : ℝ) ^ d) a) :
    bCDEA ≤ max (max bACDE bDEAC) bEACD :=
  cdea_le_max_partners_all_uniform hDlo hDhi hdelta le_rfl
    (thrAll_lt_two (by norm_num) (by norm_num)) hidA hidD hidM

theorem exists_partner_ge_cdea_all_at_thr_three {D delta a d s : ℕ}
    {bCDEA bACDE bDEAC bEACD : ℝ}
    (hDlo : 3 ≤ D) (hDhi : D ≤ 20) (hdelta : D ≤ delta)
    (hidA : bACDE = bCDEA + diffA (thrAll 3) (thrAll 3 + 2)
      ((1 / 2 : ℝ) ^ a) ((1 / 2 : ℝ) ^ (s + delta))
      ((3 / 2 : ℝ) ^ d) ((3 / 2 : ℝ) ^ s))
    (hidD : bDEAC = bCDEA + diffD (thrAll 3) (thrAll 3 + 2)
      ((1 / 2 : ℝ) ^ a) ((1 / 2 : ℝ) ^ (s + delta))
      ((3 / 2 : ℝ) ^ d) ((3 / 2 : ℝ) ^ s))
    (hidM : bEACD = bCDEA + diffM (thrAll 3) (thrAll 3 + 2)
      ((1 / 2 : ℝ) ^ a) ((3 / 2 : ℝ) ^ s) ((3 / 2 : ℝ) ^ d) a) :
    (bCDEA ≤ bACDE) ∨ (bCDEA ≤ bDEAC) ∨ (bCDEA ≤ bEACD) :=
  exists_partner_ge_cdea_all_uniform hDlo hDhi hdelta le_rfl
    (thrAll_lt_two (by norm_num) (by norm_num)) hidA hidD hidM

theorem thrAll_ge_thrAll_twenty {D : ℕ} (hDlo : 3 ≤ D) (hDhi : D ≤ 20) :
    thrAll 20 ≤ thrAll D :=
  thrAll_le_of_le hDlo hDhi le_rfl

theorem thrAll_mem_Ico {D : ℕ} (hDlo : 3 ≤ D) (hDhi : D ≤ 20) :
    thrAll D ∈ Set.Ico (thrAll 20) 2 :=
  ⟨thrAll_ge_thrAll_twenty hDlo hDhi, thrAll_lt_two hDlo hDhi⟩

theorem cdea_le_max_partners_all_of_thr {D delta a d s : ℕ} {c : ℝ}
    {bCDEA bACDE bDEAC bEACD : ℝ}
    (hDlo : 3 ≤ D) (hDhi : D ≤ 8)
    (hdelta : D ≤ delta) (hc1 : thr D ≤ c) (hc2 : c < 2)
    (hidA : bACDE = bCDEA + diffA c (c + 2) ((1 / 2 : ℝ) ^ a)
      ((1 / 2 : ℝ) ^ (s + delta)) ((3 / 2 : ℝ) ^ d) ((3 / 2 : ℝ) ^ s))
    (hidD : bDEAC = bCDEA + diffD c (c + 2) ((1 / 2 : ℝ) ^ a)
      ((1 / 2 : ℝ) ^ (s + delta)) ((3 / 2 : ℝ) ^ d) ((3 / 2 : ℝ) ^ s))
    (hidM : bEACD = bCDEA + diffM c (c + 2) ((1 / 2 : ℝ) ^ a)
      ((3 / 2 : ℝ) ^ s) ((3 / 2 : ℝ) ^ d) a) :
    bCDEA ≤ max (max bACDE bDEAC) bEACD :=
  cdea_le_max_partners_all hDlo (le_trans hDhi (by norm_num)) hdelta
    (by rw [thrAll_eq_thr hDlo hDhi]; exact hc1) hc2 hidA hidD hidM

theorem cdea_le_max_partners_all_of_thr9 {D delta a d s : ℕ} {c : ℝ}
    {bCDEA bACDE bDEAC bEACD : ℝ}
    (hDlo : 9 ≤ D) (hDhi : D ≤ 12)
    (hdelta : D ≤ delta) (hc1 : thr9 D ≤ c) (hc2 : c < 2)
    (hidA : bACDE = bCDEA + diffA c (c + 2) ((1 / 2 : ℝ) ^ a)
      ((1 / 2 : ℝ) ^ (s + delta)) ((3 / 2 : ℝ) ^ d) ((3 / 2 : ℝ) ^ s))
    (hidD : bDEAC = bCDEA + diffD c (c + 2) ((1 / 2 : ℝ) ^ a)
      ((1 / 2 : ℝ) ^ (s + delta)) ((3 / 2 : ℝ) ^ d) ((3 / 2 : ℝ) ^ s))
    (hidM : bEACD = bCDEA + diffM c (c + 2) ((1 / 2 : ℝ) ^ a)
      ((3 / 2 : ℝ) ^ s) ((3 / 2 : ℝ) ^ d) a) :
    bCDEA ≤ max (max bACDE bDEAC) bEACD :=
  cdea_le_max_partners_all (le_trans (by norm_num) hDlo)
    (le_trans hDhi (by norm_num)) hdelta
    (by rw [thrAll_eq_thr9 hDlo hDhi]; exact hc1) hc2 hidA hidD hidM

theorem cdea_le_max_partners_all_of_thr13 {D delta a d s : ℕ} {c : ℝ}
    {bCDEA bACDE bDEAC bEACD : ℝ}
    (hDlo : 13 ≤ D) (hDhi : D ≤ 20)
    (hdelta : D ≤ delta) (hc1 : thr13 D ≤ c) (hc2 : c < 2)
    (hidA : bACDE = bCDEA + diffA c (c + 2) ((1 / 2 : ℝ) ^ a)
      ((1 / 2 : ℝ) ^ (s + delta)) ((3 / 2 : ℝ) ^ d) ((3 / 2 : ℝ) ^ s))
    (hidD : bDEAC = bCDEA + diffD c (c + 2) ((1 / 2 : ℝ) ^ a)
      ((1 / 2 : ℝ) ^ (s + delta)) ((3 / 2 : ℝ) ^ d) ((3 / 2 : ℝ) ^ s))
    (hidM : bEACD = bCDEA + diffM c (c + 2) ((1 / 2 : ℝ) ^ a)
      ((3 / 2 : ℝ) ^ s) ((3 / 2 : ℝ) ^ d) a) :
    bCDEA ≤ max (max bACDE bDEAC) bEACD :=
  cdea_le_max_partners_all (le_trans (by norm_num) hDlo) hDhi hdelta
    (by rw [thrAll_eq_thr13 hDlo hDhi]; exact hc1) hc2 hidA hidD hidM

theorem exists_partner_ge_cdea_all_of_thr13 {D delta a d s : ℕ} {c : ℝ}
    {bCDEA bACDE bDEAC bEACD : ℝ}
    (hDlo : 13 ≤ D) (hDhi : D ≤ 20)
    (hdelta : D ≤ delta) (hc1 : thr13 D ≤ c) (hc2 : c < 2)
    (hidA : bACDE = bCDEA + diffA c (c + 2) ((1 / 2 : ℝ) ^ a)
      ((1 / 2 : ℝ) ^ (s + delta)) ((3 / 2 : ℝ) ^ d) ((3 / 2 : ℝ) ^ s))
    (hidD : bDEAC = bCDEA + diffD c (c + 2) ((1 / 2 : ℝ) ^ a)
      ((1 / 2 : ℝ) ^ (s + delta)) ((3 / 2 : ℝ) ^ d) ((3 / 2 : ℝ) ^ s))
    (hidM : bEACD = bCDEA + diffM c (c + 2) ((1 / 2 : ℝ) ^ a)
      ((3 / 2 : ℝ) ^ s) ((3 / 2 : ℝ) ^ d) a) :
    (bCDEA ≤ bACDE) ∨ (bCDEA ≤ bDEAC) ∨ (bCDEA ≤ bEACD) :=
  exists_partner_ge_cdea_all (le_trans (by norm_num) hDlo) hDhi hdelta
    (by rw [thrAll_eq_thr13 hDlo hDhi]; exact hc1) hc2 hidA hidD hidM

theorem thrAll_lt_of_lt {D E : ℕ} (hDlo : 3 ≤ D) (hDE : D < E)
    (hEhi : E ≤ 20) : thrAll E < thrAll D := by
  have hDhi : D ≤ 19 := by omega
  interval_cases D <;> interval_cases E <;>
    norm_num [thrAll, thr, thr9, thr13] at hDE ⊢

theorem thrAll_eq_iff_eq {D E : ℕ} (hDlo : 3 ≤ D) (hDhi : D ≤ 20)
    (hElo : 3 ≤ E) (hEhi : E ≤ 20) :
    thrAll D = thrAll E ↔ D = E := by
  constructor
  · intro h
    rcases lt_trichotomy D E with hlt | heq | hgt
    · exact absurd h (ne_of_gt (thrAll_lt_of_lt hDlo hlt hEhi))
    · exact heq
    · exact absurd h (ne_of_lt (thrAll_lt_of_lt hElo hgt hDhi))
  · intro h; rw [h]

theorem exists_partner_ge_cdea_all_of_thr {D delta a d s : ℕ} {c : ℝ}
    {bCDEA bACDE bDEAC bEACD : ℝ}
    (hDlo : 3 ≤ D) (hDhi : D ≤ 8)
    (hdelta : D ≤ delta) (hc1 : thr D ≤ c) (hc2 : c < 2)
    (hidA : bACDE = bCDEA + diffA c (c + 2) ((1 / 2 : ℝ) ^ a)
      ((1 / 2 : ℝ) ^ (s + delta)) ((3 / 2 : ℝ) ^ d) ((3 / 2 : ℝ) ^ s))
    (hidD : bDEAC = bCDEA + diffD c (c + 2) ((1 / 2 : ℝ) ^ a)
      ((1 / 2 : ℝ) ^ (s + delta)) ((3 / 2 : ℝ) ^ d) ((3 / 2 : ℝ) ^ s))
    (hidM : bEACD = bCDEA + diffM c (c + 2) ((1 / 2 : ℝ) ^ a)
      ((3 / 2 : ℝ) ^ s) ((3 / 2 : ℝ) ^ d) a) :
    (bCDEA ≤ bACDE) ∨ (bCDEA ≤ bDEAC) ∨ (bCDEA ≤ bEACD) :=
  exists_partner_ge_cdea_all hDlo (le_trans hDhi (by norm_num)) hdelta
    (by rw [thrAll_eq_thr hDlo hDhi]; exact hc1) hc2 hidA hidD hidM

theorem exists_partner_ge_cdea_all_of_thr9 {D delta a d s : ℕ} {c : ℝ}
    {bCDEA bACDE bDEAC bEACD : ℝ}
    (hDlo : 9 ≤ D) (hDhi : D ≤ 12)
    (hdelta : D ≤ delta) (hc1 : thr9 D ≤ c) (hc2 : c < 2)
    (hidA : bACDE = bCDEA + diffA c (c + 2) ((1 / 2 : ℝ) ^ a)
      ((1 / 2 : ℝ) ^ (s + delta)) ((3 / 2 : ℝ) ^ d) ((3 / 2 : ℝ) ^ s))
    (hidD : bDEAC = bCDEA + diffD c (c + 2) ((1 / 2 : ℝ) ^ a)
      ((1 / 2 : ℝ) ^ (s + delta)) ((3 / 2 : ℝ) ^ d) ((3 / 2 : ℝ) ^ s))
    (hidM : bEACD = bCDEA + diffM c (c + 2) ((1 / 2 : ℝ) ^ a)
      ((3 / 2 : ℝ) ^ s) ((3 / 2 : ℝ) ^ d) a) :
    (bCDEA ≤ bACDE) ∨ (bCDEA ≤ bDEAC) ∨ (bCDEA ≤ bEACD) :=
  exists_partner_ge_cdea_all (le_trans (by norm_num) hDlo)
    (le_trans hDhi (by norm_num)) hdelta
    (by rw [thrAll_eq_thr9 hDlo hDhi]; exact hc1) hc2 hidA hidD hidM

theorem cdea_le_max_partners_all_of_lt {D delta a d s : ℕ} {c : ℝ}
    {bCDEA bACDE bDEAC bEACD : ℝ}
    (hDlo : 3 ≤ D) (hDhi : D ≤ 20)
    (hdelta : D ≤ delta) (hc1 : thrAll D < c) (hc2 : c < 2)
    (hidA : bACDE = bCDEA + diffA c (c + 2) ((1 / 2 : ℝ) ^ a)
      ((1 / 2 : ℝ) ^ (s + delta)) ((3 / 2 : ℝ) ^ d) ((3 / 2 : ℝ) ^ s))
    (hidD : bDEAC = bCDEA + diffD c (c + 2) ((1 / 2 : ℝ) ^ a)
      ((1 / 2 : ℝ) ^ (s + delta)) ((3 / 2 : ℝ) ^ d) ((3 / 2 : ℝ) ^ s))
    (hidM : bEACD = bCDEA + diffM c (c + 2) ((1 / 2 : ℝ) ^ a)
      ((3 / 2 : ℝ) ^ s) ((3 / 2 : ℝ) ^ d) a) :
    bCDEA ≤ max (max bACDE bDEAC) bEACD :=
  cdea_le_max_partners_all hDlo hDhi hdelta hc1.le hc2 hidA hidD hidM

theorem exists_partner_ge_cdea_all_of_lt {D delta a d s : ℕ} {c : ℝ}
    {bCDEA bACDE bDEAC bEACD : ℝ}
    (hDlo : 3 ≤ D) (hDhi : D ≤ 20)
    (hdelta : D ≤ delta) (hc1 : thrAll D < c) (hc2 : c < 2)
    (hidA : bACDE = bCDEA + diffA c (c + 2) ((1 / 2 : ℝ) ^ a)
      ((1 / 2 : ℝ) ^ (s + delta)) ((3 / 2 : ℝ) ^ d) ((3 / 2 : ℝ) ^ s))
    (hidD : bDEAC = bCDEA + diffD c (c + 2) ((1 / 2 : ℝ) ^ a)
      ((1 / 2 : ℝ) ^ (s + delta)) ((3 / 2 : ℝ) ^ d) ((3 / 2 : ℝ) ^ s))
    (hidM : bEACD = bCDEA + diffM c (c + 2) ((1 / 2 : ℝ) ^ a)
      ((3 / 2 : ℝ) ^ s) ((3 / 2 : ℝ) ^ d) a) :
    (bCDEA ≤ bACDE) ∨ (bCDEA ≤ bDEAC) ∨ (bCDEA ≤ bEACD) :=
  exists_partner_ge_cdea_all hDlo hDhi hdelta hc1.le hc2 hidA hidD hidM

theorem thrAll_le_iff_le {D E : ℕ} (hDlo : 3 ≤ D) (hDhi : D ≤ 20)
    (hElo : 3 ≤ E) (hEhi : E ≤ 20) :
    D ≤ E ↔ thrAll E ≤ thrAll D := by
  constructor
  · intro h; exact thrAll_le_of_le hDlo h hEhi
  · intro h
    by_contra hcon
    push_neg at hcon
    exact not_lt_of_ge h (thrAll_lt_of_lt hElo hcon hDhi)

theorem thrAll_lt_iff_lt {D E : ℕ} (hDlo : 3 ≤ D) (hDhi : D ≤ 20)
    (hElo : 3 ≤ E) (hEhi : E ≤ 20) :
    thrAll E < thrAll D ↔ D < E := by
  constructor
  · intro h
    by_contra hcon
    push_neg at hcon
    exact not_lt_of_ge (thrAll_le_of_le hElo hcon hDhi) h
  · intro h; exact thrAll_lt_of_lt hDlo h hEhi

theorem cdea_le_max_partners_all_uniform_at_thr_three {D delta a d s : ℕ}
    {bCDEA bACDE bDEAC bEACD : ℝ}
    (hDlo : 3 ≤ D) (hDhi : D ≤ 20) (hdelta : D ≤ delta)
    (hidA : bACDE = bCDEA + diffA (thrAll 3) (thrAll 3 + 2)
      ((1 / 2 : ℝ) ^ a) ((1 / 2 : ℝ) ^ (s + delta))
      ((3 / 2 : ℝ) ^ d) ((3 / 2 : ℝ) ^ s))
    (hidD : bDEAC = bCDEA + diffD (thrAll 3) (thrAll 3 + 2)
      ((1 / 2 : ℝ) ^ a) ((1 / 2 : ℝ) ^ (s + delta))
      ((3 / 2 : ℝ) ^ d) ((3 / 2 : ℝ) ^ s))
    (hidM : bEACD = bCDEA + diffM (thrAll 3) (thrAll 3 + 2)
      ((1 / 2 : ℝ) ^ a) ((3 / 2 : ℝ) ^ s) ((3 / 2 : ℝ) ^ d) a) :
    bCDEA ≤ max (max bACDE bDEAC) bEACD :=
  cdea_le_max_partners_all_uniform hDlo hDhi hdelta le_rfl
    (thrAll_lt_two (by norm_num) (by norm_num)) hidA hidD hidM

theorem exists_partner_ge_cdea_all_uniform_at_thr_three {D delta a d s : ℕ}
    {bCDEA bACDE bDEAC bEACD : ℝ}
    (hDlo : 3 ≤ D) (hDhi : D ≤ 20) (hdelta : D ≤ delta)
    (hidA : bACDE = bCDEA + diffA (thrAll 3) (thrAll 3 + 2)
      ((1 / 2 : ℝ) ^ a) ((1 / 2 : ℝ) ^ (s + delta))
      ((3 / 2 : ℝ) ^ d) ((3 / 2 : ℝ) ^ s))
    (hidD : bDEAC = bCDEA + diffD (thrAll 3) (thrAll 3 + 2)
      ((1 / 2 : ℝ) ^ a) ((1 / 2 : ℝ) ^ (s + delta))
      ((3 / 2 : ℝ) ^ d) ((3 / 2 : ℝ) ^ s))
    (hidM : bEACD = bCDEA + diffM (thrAll 3) (thrAll 3 + 2)
      ((1 / 2 : ℝ) ^ a) ((3 / 2 : ℝ) ^ s) ((3 / 2 : ℝ) ^ d) a) :
    (bCDEA ≤ bACDE) ∨ (bCDEA ≤ bDEAC) ∨ (bCDEA ≤ bEACD) :=
  exists_partner_ge_cdea_all_uniform hDlo hDhi hdelta le_rfl
    (thrAll_lt_two (by norm_num) (by norm_num)) hidA hidD hidM

theorem thrAll_strictAntiOn : StrictAntiOn thrAll (Set.Icc 3 20) := by
  intro D hD E hE hlt
  exact thrAll_lt_of_lt hD.1 hlt hE.2

theorem thrAll_injOn : Set.InjOn thrAll (Set.Icc 3 20) := by
  intro D hD E hE h
  exact (thrAll_eq_iff_eq hD.1 hD.2 hE.1 hE.2).mp h

theorem thrAll_ne_of_ne {D E : ℕ} (hDlo : 3 ≤ D) (hDhi : D ≤ 20)
    (hElo : 3 ≤ E) (hEhi : E ≤ 20) (hne : D ≠ E) :
    thrAll D ≠ thrAll E := by
  intro heq
  exact hne ((thrAll_eq_iff_eq hDlo hDhi hElo hEhi).mp heq)

theorem thrAll_mem_Icc {D : ℕ} (hDlo : 3 ≤ D) (hDhi : D ≤ 20) :
    thrAll D ∈ Set.Icc (thrAll 20) (thrAll 3) :=
  ⟨thrAll_ge_thrAll_twenty hDlo hDhi, thrAll_le_thr_three hDlo hDhi⟩

theorem thrAll_antiOn : AntitoneOn thrAll (Set.Icc 3 20) := by
  intro D hD E hE hle
  exact thrAll_le_of_le hD.1 hle hE.2

theorem thrAll_eq_thrAll_three_iff {D : ℕ} (hDlo : 3 ≤ D) (hDhi : D ≤ 20) :
    thrAll D = thrAll 3 ↔ D = 3 :=
  thrAll_eq_iff_eq hDlo hDhi (by norm_num) (by norm_num)

theorem thrAll_eq_thrAll_twenty_iff {D : ℕ} (hDlo : 3 ≤ D) (hDhi : D ≤ 20) :
    thrAll D = thrAll 20 ↔ D = 20 :=
  thrAll_eq_iff_eq hDlo hDhi (by norm_num) (by norm_num)

theorem thrAll_lt_thrAll_three_of_gt {D : ℕ} (hDlo : 3 < D) (hDhi : D ≤ 20) :
    thrAll D < thrAll 3 :=
  thrAll_lt_of_lt (by norm_num) hDlo hDhi

theorem thrAll_twenty_lt_of_lt {D : ℕ} (hDlo : 3 ≤ D) (hDhi : D < 20) :
    thrAll 20 < thrAll D :=
  thrAll_lt_of_lt hDlo hDhi le_rfl


theorem thrAll_succ_le {D : ℕ} (hDlo : 3 ≤ D) (hDhi : D < 20) :
    thrAll (D + 1) ≤ thrAll D :=
  (thrAll_succ_lt hDlo hDhi).le

theorem thrAll_lt_pred {D : ℕ} (hDlo : 4 ≤ D) (hDhi : D ≤ 20) :
    thrAll D < thrAll (D - 1) := by
  have h := thrAll_succ_lt (D := D - 1) (by omega) (by omega)
  rwa [Nat.sub_add_cancel (by omega : 1 ≤ D)] at h

theorem thrAll_mem_Ioo {D : ℕ} (hDlo : 3 ≤ D) (hDhi : D ≤ 20) :
    thrAll D ∈ Set.Ioo (0 : ℝ) 2 :=
  ⟨thrAll_pos hDlo hDhi, thrAll_lt_two hDlo hDhi⟩

theorem cdea_le_max_partners_all_of_mem_Ico {D delta a d s : ℕ} {c : ℝ}
    {bCDEA bACDE bDEAC bEACD : ℝ}
    (hDlo : 3 ≤ D) (hDhi : D ≤ 20)
    (hdelta : D ≤ delta) (hc : c ∈ Set.Ico (thrAll D) 2)
    (hidA : bACDE = bCDEA + diffA c (c + 2) ((1 / 2 : ℝ) ^ a)
      ((1 / 2 : ℝ) ^ (s + delta)) ((3 / 2 : ℝ) ^ d) ((3 / 2 : ℝ) ^ s))
    (hidD : bDEAC = bCDEA + diffD c (c + 2) ((1 / 2 : ℝ) ^ a)
      ((1 / 2 : ℝ) ^ (s + delta)) ((3 / 2 : ℝ) ^ d) ((3 / 2 : ℝ) ^ s))
    (hidM : bEACD = bCDEA + diffM c (c + 2) ((1 / 2 : ℝ) ^ a)
      ((3 / 2 : ℝ) ^ s) ((3 / 2 : ℝ) ^ d) a) :
    bCDEA ≤ max (max bACDE bDEAC) bEACD :=
  cdea_le_max_partners_all hDlo hDhi hdelta hc.1 hc.2 hidA hidD hidM

theorem exists_partner_ge_cdea_all_of_mem_Ico {D delta a d s : ℕ} {c : ℝ}
    {bCDEA bACDE bDEAC bEACD : ℝ}
    (hDlo : 3 ≤ D) (hDhi : D ≤ 20)
    (hdelta : D ≤ delta) (hc : c ∈ Set.Ico (thrAll D) 2)
    (hidA : bACDE = bCDEA + diffA c (c + 2) ((1 / 2 : ℝ) ^ a)
      ((1 / 2 : ℝ) ^ (s + delta)) ((3 / 2 : ℝ) ^ d) ((3 / 2 : ℝ) ^ s))
    (hidD : bDEAC = bCDEA + diffD c (c + 2) ((1 / 2 : ℝ) ^ a)
      ((1 / 2 : ℝ) ^ (s + delta)) ((3 / 2 : ℝ) ^ d) ((3 / 2 : ℝ) ^ s))
    (hidM : bEACD = bCDEA + diffM c (c + 2) ((1 / 2 : ℝ) ^ a)
      ((3 / 2 : ℝ) ^ s) ((3 / 2 : ℝ) ^ d) a) :
    (bCDEA ≤ bACDE) ∨ (bCDEA ≤ bDEAC) ∨ (bCDEA ≤ bEACD) :=
  exists_partner_ge_cdea_all hDlo hDhi hdelta hc.1 hc.2 hidA hidD hidM


theorem thrAll_lt_one {D : ℕ} (hDlo : 3 ≤ D) (hDhi : D ≤ 20) :
    thrAll D < 1 := by
  interval_cases D <;> norm_num [thrAll, thr, thr9, thr13]

theorem cdea_le_max_partners_all_at_one {D delta a d s : ℕ}
    {bCDEA bACDE bDEAC bEACD : ℝ}
    (hDlo : 3 ≤ D) (hDhi : D ≤ 20) (hdelta : D ≤ delta)
    (hidA : bACDE = bCDEA + diffA 1 (1 + 2) ((1 / 2 : ℝ) ^ a)
      ((1 / 2 : ℝ) ^ (s + delta)) ((3 / 2 : ℝ) ^ d) ((3 / 2 : ℝ) ^ s))
    (hidD : bDEAC = bCDEA + diffD 1 (1 + 2) ((1 / 2 : ℝ) ^ a)
      ((1 / 2 : ℝ) ^ (s + delta)) ((3 / 2 : ℝ) ^ d) ((3 / 2 : ℝ) ^ s))
    (hidM : bEACD = bCDEA + diffM 1 (1 + 2) ((1 / 2 : ℝ) ^ a)
      ((3 / 2 : ℝ) ^ s) ((3 / 2 : ℝ) ^ d) a) :
    bCDEA ≤ max (max bACDE bDEAC) bEACD :=
  cdea_le_max_partners_all hDlo hDhi hdelta
    (thrAll_lt_one hDlo hDhi).le (by norm_num) hidA hidD hidM

theorem exists_partner_ge_cdea_all_at_one {D delta a d s : ℕ}
    {bCDEA bACDE bDEAC bEACD : ℝ}
    (hDlo : 3 ≤ D) (hDhi : D ≤ 20) (hdelta : D ≤ delta)
    (hidA : bACDE = bCDEA + diffA 1 (1 + 2) ((1 / 2 : ℝ) ^ a)
      ((1 / 2 : ℝ) ^ (s + delta)) ((3 / 2 : ℝ) ^ d) ((3 / 2 : ℝ) ^ s))
    (hidD : bDEAC = bCDEA + diffD 1 (1 + 2) ((1 / 2 : ℝ) ^ a)
      ((1 / 2 : ℝ) ^ (s + delta)) ((3 / 2 : ℝ) ^ d) ((3 / 2 : ℝ) ^ s))
    (hidM : bEACD = bCDEA + diffM 1 (1 + 2) ((1 / 2 : ℝ) ^ a)
      ((3 / 2 : ℝ) ^ s) ((3 / 2 : ℝ) ^ d) a) :
    (bCDEA ≤ bACDE) ∨ (bCDEA ≤ bDEAC) ∨ (bCDEA ≤ bEACD) :=
  exists_partner_ge_cdea_all hDlo hDhi hdelta
    (thrAll_lt_one hDlo hDhi).le (by norm_num) hidA hidD hidM


theorem thrAll_le_one {D : ℕ} (hDlo : 3 ≤ D) (hDhi : D ≤ 20) :
    thrAll D ≤ 1 :=
  (thrAll_lt_one hDlo hDhi).le

theorem thrAll_one_sub_pos {D : ℕ} (hDlo : 3 ≤ D) (hDhi : D ≤ 20) :
    0 < 1 - thrAll D := by
  have h := thrAll_lt_one hDlo hDhi; linarith

theorem thrAll_add_two_lt_three {D : ℕ} (hDlo : 3 ≤ D) (hDhi : D ≤ 20) :
    thrAll D + 2 < 3 := by
  have h := thrAll_lt_one hDlo hDhi; linarith

theorem thrAll_mem_Ioo_one {D : ℕ} (hDlo : 3 ≤ D) (hDhi : D ≤ 20) :
    thrAll D ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨thrAll_pos hDlo hDhi, thrAll_lt_one hDlo hDhi⟩

theorem thrAll_le_pred {D : ℕ} (hDlo : 4 ≤ D) (hDhi : D ≤ 20) :
    thrAll D ≤ thrAll (D - 1) :=
  (thrAll_lt_pred hDlo hDhi).le

theorem cdea_le_max_partners_all_at_three_halves {D delta a d s : ℕ}
    {bCDEA bACDE bDEAC bEACD : ℝ}
    (hDlo : 3 ≤ D) (hDhi : D ≤ 20) (hdelta : D ≤ delta)
    (hidA : bACDE = bCDEA + diffA (3 / 2) (3 / 2 + 2) ((1 / 2 : ℝ) ^ a)
      ((1 / 2 : ℝ) ^ (s + delta)) ((3 / 2 : ℝ) ^ d) ((3 / 2 : ℝ) ^ s))
    (hidD : bDEAC = bCDEA + diffD (3 / 2) (3 / 2 + 2) ((1 / 2 : ℝ) ^ a)
      ((1 / 2 : ℝ) ^ (s + delta)) ((3 / 2 : ℝ) ^ d) ((3 / 2 : ℝ) ^ s))
    (hidM : bEACD = bCDEA + diffM (3 / 2) (3 / 2 + 2) ((1 / 2 : ℝ) ^ a)
      ((3 / 2 : ℝ) ^ s) ((3 / 2 : ℝ) ^ d) a) :
    bCDEA ≤ max (max bACDE bDEAC) bEACD :=
  cdea_le_max_partners_all hDlo hDhi hdelta
    (le_trans (thrAll_le_one hDlo hDhi) (by norm_num)) (by norm_num)
    hidA hidD hidM

theorem exists_partner_ge_cdea_all_at_three_halves {D delta a d s : ℕ}
    {bCDEA bACDE bDEAC bEACD : ℝ}
    (hDlo : 3 ≤ D) (hDhi : D ≤ 20) (hdelta : D ≤ delta)
    (hidA : bACDE = bCDEA + diffA (3 / 2) (3 / 2 + 2) ((1 / 2 : ℝ) ^ a)
      ((1 / 2 : ℝ) ^ (s + delta)) ((3 / 2 : ℝ) ^ d) ((3 / 2 : ℝ) ^ s))
    (hidD : bDEAC = bCDEA + diffD (3 / 2) (3 / 2 + 2) ((1 / 2 : ℝ) ^ a)
      ((1 / 2 : ℝ) ^ (s + delta)) ((3 / 2 : ℝ) ^ d) ((3 / 2 : ℝ) ^ s))
    (hidM : bEACD = bCDEA + diffM (3 / 2) (3 / 2 + 2) ((1 / 2 : ℝ) ^ a)
      ((3 / 2 : ℝ) ^ s) ((3 / 2 : ℝ) ^ d) a) :
    (bCDEA ≤ bACDE) ∨ (bCDEA ≤ bDEAC) ∨ (bCDEA ≤ bEACD) :=
  exists_partner_ge_cdea_all hDlo hDhi hdelta
    (le_trans (thrAll_le_one hDlo hDhi) (by norm_num)) (by norm_num)
    hidA hidD hidM

theorem cdea_le_max_partners_all_of_mem_Icc {D delta a d s : ℕ} {c : ℝ}
    {bCDEA bACDE bDEAC bEACD : ℝ}
    (hDlo : 3 ≤ D) (hDhi : D ≤ 20)
    (hdelta : D ≤ delta) (hc : c ∈ Set.Icc (thrAll D) (3 / 2))
    (hidA : bACDE = bCDEA + diffA c (c + 2) ((1 / 2 : ℝ) ^ a)
      ((1 / 2 : ℝ) ^ (s + delta)) ((3 / 2 : ℝ) ^ d) ((3 / 2 : ℝ) ^ s))
    (hidD : bDEAC = bCDEA + diffD c (c + 2) ((1 / 2 : ℝ) ^ a)
      ((1 / 2 : ℝ) ^ (s + delta)) ((3 / 2 : ℝ) ^ d) ((3 / 2 : ℝ) ^ s))
    (hidM : bEACD = bCDEA + diffM c (c + 2) ((1 / 2 : ℝ) ^ a)
      ((3 / 2 : ℝ) ^ s) ((3 / 2 : ℝ) ^ d) a) :
    bCDEA ≤ max (max bACDE bDEAC) bEACD :=
  cdea_le_max_partners_all hDlo hDhi hdelta hc.1
    (lt_of_le_of_lt hc.2 (by norm_num)) hidA hidD hidM

theorem exists_partner_ge_cdea_all_of_mem_Icc {D delta a d s : ℕ} {c : ℝ}
    {bCDEA bACDE bDEAC bEACD : ℝ}
    (hDlo : 3 ≤ D) (hDhi : D ≤ 20)
    (hdelta : D ≤ delta) (hc : c ∈ Set.Icc (thrAll D) (3 / 2))
    (hidA : bACDE = bCDEA + diffA c (c + 2) ((1 / 2 : ℝ) ^ a)
      ((1 / 2 : ℝ) ^ (s + delta)) ((3 / 2 : ℝ) ^ d) ((3 / 2 : ℝ) ^ s))
    (hidD : bDEAC = bCDEA + diffD c (c + 2) ((1 / 2 : ℝ) ^ a)
      ((1 / 2 : ℝ) ^ (s + delta)) ((3 / 2 : ℝ) ^ d) ((3 / 2 : ℝ) ^ s))
    (hidM : bEACD = bCDEA + diffM c (c + 2) ((1 / 2 : ℝ) ^ a)
      ((3 / 2 : ℝ) ^ s) ((3 / 2 : ℝ) ^ d) a) :
    (bCDEA ≤ bACDE) ∨ (bCDEA ≤ bDEAC) ∨ (bCDEA ≤ bEACD) :=
  exists_partner_ge_cdea_all hDlo hDhi hdelta hc.1
    (lt_of_le_of_lt hc.2 (by norm_num)) hidA hidD hidM


theorem thrAll_pos_and_lt_one {D : ℕ} (hDlo : 3 ≤ D) (hDhi : D ≤ 20) :
    0 < thrAll D ∧ thrAll D < 1 :=
  ⟨thrAll_pos hDlo hDhi, thrAll_lt_one hDlo hDhi⟩

theorem thrAll_mem_Icc_zero_one {D : ℕ} (hDlo : 3 ≤ D) (hDhi : D ≤ 20) :
    thrAll D ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨(thrAll_pos hDlo hDhi).le, thrAll_le_one hDlo hDhi⟩

theorem thrAll_succ_pos {D : ℕ} (hDlo : 3 ≤ D) (hDhi : D < 20) :
    0 < thrAll (D + 1) :=
  thrAll_pos (by omega) (by omega)

theorem thrAll_succ_lt_one {D : ℕ} (hDlo : 3 ≤ D) (hDhi : D < 20) :
    thrAll (D + 1) < 1 :=
  thrAll_lt_one (by omega) (by omega)

theorem thrAll_pred_lt_one {D : ℕ} (hDlo : 4 ≤ D) (hDhi : D ≤ 20) :
    thrAll (D - 1) < 1 :=
  thrAll_lt_one (by omega) (by omega)

theorem cdea_le_max_partners_all_of_gt {D delta a d s : ℕ} {c : ℝ}
    {bCDEA bACDE bDEAC bEACD : ℝ}
    (hDlo : 3 ≤ D) (hDhi : D ≤ 20)
    (hdelta : D ≤ delta) (hc1 : thrAll D < c) (hc2 : c < 2)
    (hidA : bACDE = bCDEA + diffA c (c + 2) ((1 / 2 : ℝ) ^ a)
      ((1 / 2 : ℝ) ^ (s + delta)) ((3 / 2 : ℝ) ^ d) ((3 / 2 : ℝ) ^ s))
    (hidD : bDEAC = bCDEA + diffD c (c + 2) ((1 / 2 : ℝ) ^ a)
      ((1 / 2 : ℝ) ^ (s + delta)) ((3 / 2 : ℝ) ^ d) ((3 / 2 : ℝ) ^ s))
    (hidM : bEACD = bCDEA + diffM c (c + 2) ((1 / 2 : ℝ) ^ a)
      ((3 / 2 : ℝ) ^ s) ((3 / 2 : ℝ) ^ d) a) :
    bCDEA ≤ max (max bACDE bDEAC) bEACD :=
  cdea_le_max_partners_all hDlo hDhi hdelta hc1.le hc2 hidA hidD hidM

theorem exists_partner_ge_cdea_all_of_gt {D delta a d s : ℕ} {c : ℝ}
    {bCDEA bACDE bDEAC bEACD : ℝ}
    (hDlo : 3 ≤ D) (hDhi : D ≤ 20)
    (hdelta : D ≤ delta) (hc1 : thrAll D < c) (hc2 : c < 2)
    (hidA : bACDE = bCDEA + diffA c (c + 2) ((1 / 2 : ℝ) ^ a)
      ((1 / 2 : ℝ) ^ (s + delta)) ((3 / 2 : ℝ) ^ d) ((3 / 2 : ℝ) ^ s))
    (hidD : bDEAC = bCDEA + diffD c (c + 2) ((1 / 2 : ℝ) ^ a)
      ((1 / 2 : ℝ) ^ (s + delta)) ((3 / 2 : ℝ) ^ d) ((3 / 2 : ℝ) ^ s))
    (hidM : bEACD = bCDEA + diffM c (c + 2) ((1 / 2 : ℝ) ^ a)
      ((3 / 2 : ℝ) ^ s) ((3 / 2 : ℝ) ^ d) a) :
    (bCDEA ≤ bACDE) ∨ (bCDEA ≤ bDEAC) ∨ (bCDEA ≤ bEACD) :=
  exists_partner_ge_cdea_all hDlo hDhi hdelta hc1.le hc2 hidA hidD hidM


theorem thrAll_ne_zero {D : ℕ} (hDlo : 3 ≤ D) (hDhi : D ≤ 20) :
    thrAll D ≠ 0 :=
  ne_of_gt (thrAll_pos hDlo hDhi)

theorem thrAll_ne_one {D : ℕ} (hDlo : 3 ≤ D) (hDhi : D ≤ 20) :
    thrAll D ≠ 1 :=
  ne_of_lt (thrAll_lt_one hDlo hDhi)

theorem thrAll_ne_two {D : ℕ} (hDlo : 3 ≤ D) (hDhi : D ≤ 20) :
    thrAll D ≠ 2 :=
  ne_of_lt (thrAll_lt_two hDlo hDhi)

theorem one_lt_thrAll_add_two {D : ℕ} (hDlo : 3 ≤ D) (hDhi : D ≤ 20) :
    (1 : ℝ) < thrAll D + 2 := by
  have h := thrAll_pos hDlo hDhi; linarith

theorem thrAll_add_two_mem_Ioo {D : ℕ} (hDlo : 3 ≤ D) (hDhi : D ≤ 20) :
    thrAll D + 2 ∈ Set.Ioo (2 : ℝ) 3 :=
  ⟨by have h := thrAll_pos hDlo hDhi; linarith, thrAll_add_two_lt_three hDlo hDhi⟩

theorem cdea_le_max_partners_all_at_thrAll_add_one {D delta a d s : ℕ}
    {bCDEA bACDE bDEAC bEACD : ℝ}
    (hDlo : 3 ≤ D) (hDhi : D ≤ 20) (hdelta : D ≤ delta)
    (hidA : bACDE = bCDEA + diffA (thrAll D + 1) (thrAll D + 1 + 2)
      ((1 / 2 : ℝ) ^ a) ((1 / 2 : ℝ) ^ (s + delta))
      ((3 / 2 : ℝ) ^ d) ((3 / 2 : ℝ) ^ s))
    (hidD : bDEAC = bCDEA + diffD (thrAll D + 1) (thrAll D + 1 + 2)
      ((1 / 2 : ℝ) ^ a) ((1 / 2 : ℝ) ^ (s + delta))
      ((3 / 2 : ℝ) ^ d) ((3 / 2 : ℝ) ^ s))
    (hidM : bEACD = bCDEA + diffM (thrAll D + 1) (thrAll D + 1 + 2)
      ((1 / 2 : ℝ) ^ a) ((3 / 2 : ℝ) ^ s) ((3 / 2 : ℝ) ^ d) a) :
    bCDEA ≤ max (max bACDE bDEAC) bEACD :=
  cdea_le_max_partners_all hDlo hDhi hdelta (by linarith [thrAll_pos hDlo hDhi])
    (by have h := thrAll_lt_one hDlo hDhi; linarith) hidA hidD hidM

theorem exists_partner_ge_cdea_all_at_thrAll_add_one {D delta a d s : ℕ}
    {bCDEA bACDE bDEAC bEACD : ℝ}
    (hDlo : 3 ≤ D) (hDhi : D ≤ 20) (hdelta : D ≤ delta)
    (hidA : bACDE = bCDEA + diffA (thrAll D + 1) (thrAll D + 1 + 2)
      ((1 / 2 : ℝ) ^ a) ((1 / 2 : ℝ) ^ (s + delta))
      ((3 / 2 : ℝ) ^ d) ((3 / 2 : ℝ) ^ s))
    (hidD : bDEAC = bCDEA + diffD (thrAll D + 1) (thrAll D + 1 + 2)
      ((1 / 2 : ℝ) ^ a) ((1 / 2 : ℝ) ^ (s + delta))
      ((3 / 2 : ℝ) ^ d) ((3 / 2 : ℝ) ^ s))
    (hidM : bEACD = bCDEA + diffM (thrAll D + 1) (thrAll D + 1 + 2)
      ((1 / 2 : ℝ) ^ a) ((3 / 2 : ℝ) ^ s) ((3 / 2 : ℝ) ^ d) a) :
    (bCDEA ≤ bACDE) ∨ (bCDEA ≤ bDEAC) ∨ (bCDEA ≤ bEACD) :=
  exists_partner_ge_cdea_all hDlo hDhi hdelta (by linarith [thrAll_pos hDlo hDhi])
    (by have h := thrAll_lt_one hDlo hDhi; linarith) hidA hidD hidM


theorem thrAll_half_lt_one {D : ℕ} (hDlo : 3 ≤ D) (hDhi : D ≤ 20) :
    thrAll D / 2 < 1 := by
  have h := thrAll_lt_one hDlo hDhi; linarith

theorem thrAll_half_pos {D : ℕ} (hDlo : 3 ≤ D) (hDhi : D ≤ 20) :
    0 < thrAll D / 2 := by
  have h := thrAll_pos hDlo hDhi; linarith

theorem thrAll_lt_thrAll_add_one {D : ℕ} (hDlo : 3 ≤ D) (hDhi : D ≤ 20) :
    thrAll D < thrAll D + 1 := by linarith

theorem thrAll_add_one_lt_two {D : ℕ} (hDlo : 3 ≤ D) (hDhi : D ≤ 20) :
    thrAll D + 1 < 2 := by
  have h := thrAll_lt_one hDlo hDhi; linarith

theorem thrAll_add_one_mem_Ioo {D : ℕ} (hDlo : 3 ≤ D) (hDhi : D ≤ 20) :
    thrAll D + 1 ∈ Set.Ioo (1 : ℝ) 2 :=
  ⟨by have h := thrAll_pos hDlo hDhi; linarith, thrAll_add_one_lt_two hDlo hDhi⟩

theorem cdea_le_max_partners_all_of_mem_Ioo {D delta a d s : ℕ} {c : ℝ}
    {bCDEA bACDE bDEAC bEACD : ℝ}
    (hDlo : 3 ≤ D) (hDhi : D ≤ 20)
    (hdelta : D ≤ delta) (hc : c ∈ Set.Ioo (thrAll D) 2)
    (hidA : bACDE = bCDEA + diffA c (c + 2) ((1 / 2 : ℝ) ^ a)
      ((1 / 2 : ℝ) ^ (s + delta)) ((3 / 2 : ℝ) ^ d) ((3 / 2 : ℝ) ^ s))
    (hidD : bDEAC = bCDEA + diffD c (c + 2) ((1 / 2 : ℝ) ^ a)
      ((1 / 2 : ℝ) ^ (s + delta)) ((3 / 2 : ℝ) ^ d) ((3 / 2 : ℝ) ^ s))
    (hidM : bEACD = bCDEA + diffM c (c + 2) ((1 / 2 : ℝ) ^ a)
      ((3 / 2 : ℝ) ^ s) ((3 / 2 : ℝ) ^ d) a) :
    bCDEA ≤ max (max bACDE bDEAC) bEACD :=
  cdea_le_max_partners_all hDlo hDhi hdelta hc.1.le hc.2 hidA hidD hidM

theorem exists_partner_ge_cdea_all_of_mem_Ioo {D delta a d s : ℕ} {c : ℝ}
    {bCDEA bACDE bDEAC bEACD : ℝ}
    (hDlo : 3 ≤ D) (hDhi : D ≤ 20)
    (hdelta : D ≤ delta) (hc : c ∈ Set.Ioo (thrAll D) 2)
    (hidA : bACDE = bCDEA + diffA c (c + 2) ((1 / 2 : ℝ) ^ a)
      ((1 / 2 : ℝ) ^ (s + delta)) ((3 / 2 : ℝ) ^ d) ((3 / 2 : ℝ) ^ s))
    (hidD : bDEAC = bCDEA + diffD c (c + 2) ((1 / 2 : ℝ) ^ a)
      ((1 / 2 : ℝ) ^ (s + delta)) ((3 / 2 : ℝ) ^ d) ((3 / 2 : ℝ) ^ s))
    (hidM : bEACD = bCDEA + diffM c (c + 2) ((1 / 2 : ℝ) ^ a)
      ((3 / 2 : ℝ) ^ s) ((3 / 2 : ℝ) ^ d) a) :
    (bCDEA ≤ bACDE) ∨ (bCDEA ≤ bDEAC) ∨ (bCDEA ≤ bEACD) :=
  exists_partner_ge_cdea_all hDlo hDhi hdelta hc.1.le hc.2 hidA hidD hidM


theorem thrAll_two_sub_pos {D : ℕ} (hDlo : 3 ≤ D) (hDhi : D ≤ 20) :
    0 < 2 - thrAll D := by
  have h := thrAll_lt_two hDlo hDhi; linarith

theorem thrAll_two_sub_gt_one {D : ℕ} (hDlo : 3 ≤ D) (hDhi : D ≤ 20) :
    (1 : ℝ) < 2 - thrAll D := by
  have h := thrAll_lt_one hDlo hDhi; linarith

theorem thrAll_two_sub_mem_Ioo {D : ℕ} (hDlo : 3 ≤ D) (hDhi : D ≤ 20) :
    2 - thrAll D ∈ Set.Ioo (1 : ℝ) 2 :=
  ⟨thrAll_two_sub_gt_one hDlo hDhi, by have h := thrAll_pos hDlo hDhi; linarith⟩

theorem cdea_le_max_partners_all_at_two_sub_thrAll {D delta a d s : ℕ}
    {bCDEA bACDE bDEAC bEACD : ℝ}
    (hDlo : 3 ≤ D) (hDhi : D ≤ 20) (hdelta : D ≤ delta)
    (hidA : bACDE = bCDEA + diffA (2 - thrAll D) (2 - thrAll D + 2)
      ((1 / 2 : ℝ) ^ a) ((1 / 2 : ℝ) ^ (s + delta))
      ((3 / 2 : ℝ) ^ d) ((3 / 2 : ℝ) ^ s))
    (hidD : bDEAC = bCDEA + diffD (2 - thrAll D) (2 - thrAll D + 2)
      ((1 / 2 : ℝ) ^ a) ((1 / 2 : ℝ) ^ (s + delta))
      ((3 / 2 : ℝ) ^ d) ((3 / 2 : ℝ) ^ s))
    (hidM : bEACD = bCDEA + diffM (2 - thrAll D) (2 - thrAll D + 2)
      ((1 / 2 : ℝ) ^ a) ((3 / 2 : ℝ) ^ s) ((3 / 2 : ℝ) ^ d) a) :
    bCDEA ≤ max (max bACDE bDEAC) bEACD :=
  cdea_le_max_partners_all hDlo hDhi hdelta
    (by have h1 := thrAll_lt_one hDlo hDhi; have h2 := thrAll_pos hDlo hDhi; linarith)
    (by have h := thrAll_pos hDlo hDhi; linarith) hidA hidD hidM

theorem exists_partner_ge_cdea_all_at_two_sub_thrAll {D delta a d s : ℕ}
    {bCDEA bACDE bDEAC bEACD : ℝ}
    (hDlo : 3 ≤ D) (hDhi : D ≤ 20) (hdelta : D ≤ delta)
    (hidA : bACDE = bCDEA + diffA (2 - thrAll D) (2 - thrAll D + 2)
      ((1 / 2 : ℝ) ^ a) ((1 / 2 : ℝ) ^ (s + delta))
      ((3 / 2 : ℝ) ^ d) ((3 / 2 : ℝ) ^ s))
    (hidD : bDEAC = bCDEA + diffD (2 - thrAll D) (2 - thrAll D + 2)
      ((1 / 2 : ℝ) ^ a) ((1 / 2 : ℝ) ^ (s + delta))
      ((3 / 2 : ℝ) ^ d) ((3 / 2 : ℝ) ^ s))
    (hidM : bEACD = bCDEA + diffM (2 - thrAll D) (2 - thrAll D + 2)
      ((1 / 2 : ℝ) ^ a) ((3 / 2 : ℝ) ^ s) ((3 / 2 : ℝ) ^ d) a) :
    (bCDEA ≤ bACDE) ∨ (bCDEA ≤ bDEAC) ∨ (bCDEA ≤ bEACD) :=
  exists_partner_ge_cdea_all hDlo hDhi hdelta
    (by have h1 := thrAll_lt_one hDlo hDhi; have h2 := thrAll_pos hDlo hDhi; linarith)
    (by have h := thrAll_pos hDlo hDhi; linarith) hidA hidD hidM


theorem thrAll_mid_mem_Ioo {D : ℕ} (hDlo : 3 ≤ D) (hDhi : D ≤ 20) :
    (thrAll D + 2) / 2 ∈ Set.Ioo (thrAll D) 2 := by
  have h := thrAll_lt_two hDlo hDhi
  constructor <;> linarith

theorem thrAll_lt_mid {D : ℕ} (hDlo : 3 ≤ D) (hDhi : D ≤ 20) :
    thrAll D < (thrAll D + 2) / 2 := (thrAll_mid_mem_Ioo hDlo hDhi).1

theorem thrAll_mid_lt_two {D : ℕ} (hDlo : 3 ≤ D) (hDhi : D ≤ 20) :
    (thrAll D + 2) / 2 < 2 := (thrAll_mid_mem_Ioo hDlo hDhi).2

theorem cdea_le_max_partners_all_at_mid {D delta a d s : ℕ}
    {bCDEA bACDE bDEAC bEACD : ℝ}
    (hDlo : 3 ≤ D) (hDhi : D ≤ 20) (hdelta : D ≤ delta)
    (hidA : bACDE = bCDEA + diffA ((thrAll D + 2) / 2)
      ((thrAll D + 2) / 2 + 2)
      ((1 / 2 : ℝ) ^ a) ((1 / 2 : ℝ) ^ (s + delta))
      ((3 / 2 : ℝ) ^ d) ((3 / 2 : ℝ) ^ s))
    (hidD : bDEAC = bCDEA + diffD ((thrAll D + 2) / 2)
      ((thrAll D + 2) / 2 + 2)
      ((1 / 2 : ℝ) ^ a) ((1 / 2 : ℝ) ^ (s + delta))
      ((3 / 2 : ℝ) ^ d) ((3 / 2 : ℝ) ^ s))
    (hidM : bEACD = bCDEA + diffM ((thrAll D + 2) / 2)
      ((thrAll D + 2) / 2 + 2)
      ((1 / 2 : ℝ) ^ a) ((3 / 2 : ℝ) ^ s) ((3 / 2 : ℝ) ^ d) a) :
    bCDEA ≤ max (max bACDE bDEAC) bEACD :=
  cdea_le_max_partners_all hDlo hDhi hdelta
    (thrAll_lt_mid hDlo hDhi).le (thrAll_mid_lt_two hDlo hDhi)
    hidA hidD hidM

theorem exists_partner_ge_cdea_all_at_mid {D delta a d s : ℕ}
    {bCDEA bACDE bDEAC bEACD : ℝ}
    (hDlo : 3 ≤ D) (hDhi : D ≤ 20) (hdelta : D ≤ delta)
    (hidA : bACDE = bCDEA + diffA ((thrAll D + 2) / 2)
      ((thrAll D + 2) / 2 + 2)
      ((1 / 2 : ℝ) ^ a) ((1 / 2 : ℝ) ^ (s + delta))
      ((3 / 2 : ℝ) ^ d) ((3 / 2 : ℝ) ^ s))
    (hidD : bDEAC = bCDEA + diffD ((thrAll D + 2) / 2)
      ((thrAll D + 2) / 2 + 2)
      ((1 / 2 : ℝ) ^ a) ((1 / 2 : ℝ) ^ (s + delta))
      ((3 / 2 : ℝ) ^ d) ((3 / 2 : ℝ) ^ s))
    (hidM : bEACD = bCDEA + diffM ((thrAll D + 2) / 2)
      ((thrAll D + 2) / 2 + 2)
      ((1 / 2 : ℝ) ^ a) ((3 / 2 : ℝ) ^ s) ((3 / 2 : ℝ) ^ d) a) :
    (bCDEA ≤ bACDE) ∨ (bCDEA ≤ bDEAC) ∨ (bCDEA ≤ bEACD) :=
  exists_partner_ge_cdea_all hDlo hDhi hdelta
    (thrAll_lt_mid hDlo hDhi).le (thrAll_mid_lt_two hDlo hDhi)
    hidA hidD hidM

theorem thrAll_bounds {D : ℕ} (hDlo : 3 ≤ D) (hDhi : D ≤ 20) :
    0 < thrAll D ∧ thrAll D < 1 ∧ thrAll D < 2 :=
  ⟨thrAll_pos hDlo hDhi, thrAll_lt_one hDlo hDhi,
    thrAll_lt_two hDlo hDhi⟩


end CollatzConjecture.QBCdeaPerDeltaAllFinal
