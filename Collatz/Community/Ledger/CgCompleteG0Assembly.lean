import Mathlib
import Collatz.Community.Ledger.CgCompleteFast
import Collatz.Community.Ledger.CgCompleteFastG0Ra0to1
import Collatz.Community.Ledger.CgCompleteFastG0Ra2to3
import Collatz.Community.Ledger.CgCompleteFastG0Ra4to5
import Collatz.Community.Ledger.CgCompleteFastG0Ra6
import Collatz.Community.Ledger.CgCompleteFastG0Ra7
import Collatz.Community.Ledger.CgCompleteFastG0Ra8to9
import Collatz.Community.Ledger.CgCompleteFastG0Ra10to11
import Collatz.Community.Ledger.CgCompleteFastG0Ra12to13
import Collatz.Community.Ledger.CgCompleteFastG0Ra14to15
import Collatz.Community.Ledger.CgShardG0AtoD
import Collatz.Community.Ledger.CgShardG0EtoH
import Collatz.Community.Ledger.CgShardG0ItoJ

/-! c_g completeness assembly G0 (lean-5307cbdbf72e stage 3):
all ra<16 complete (fastCheckRa reps) + distinct data checked + consumer wrappers. cg numerator 378529 unchanged. -/

namespace CgCompleteG0Assembly

open CgCompleteCommon

def distinctData :
    List (List (ℕ × ℕ × ℕ) × List (ℕ × ℕ × ℕ) × List (Option ℤ)) :=
  CgShardG0A.data ++ CgShardG0B.data ++ CgShardG0C.data ++ CgShardG0D.data ++ CgShardG0E.data ++ CgShardG0F.data ++ CgShardG0G.data ++ CgShardG0H.data ++ CgShardG0I.data ++ CgShardG0J.data

theorem distinctData_length : distinctData.length = 552 := by
  simp [distinctData, List.length_append, CgShardG0A.data_length, CgShardG0B.data_length, CgShardG0C.data_length, CgShardG0D.data_length, CgShardG0E.data_length, CgShardG0F.data_length, CgShardG0G.data_length, CgShardG0H.data_length, CgShardG0I.data_length, CgShardG0J.data_length]

theorem distinctData_check :
    distinctData.all (CgShardCommon.checkTuple 378529) = true := by
  simp [distinctData, List.all_append, CgShardG0A.data_check, CgShardG0B.data_check, CgShardG0C.data_check, CgShardG0D.data_check, CgShardG0E.data_check, CgShardG0F.data_check, CgShardG0G.data_check, CgShardG0H.data_check, CgShardG0I.data_check, CgShardG0J.data_check]

theorem mem_or_empty_of_ra_lt {ra rh da dh sa sh d4a d4h : ℕ}
    {ends : List (Option ℤ)} (hra : ra < 16) (hrh : rh < 16)
    (hda : da ∈ [1, 3, 5, 7]) (hdh : dh ∈ [1, 3, 5, 7])
    (hregime : (sa, sh, ends) ∈
      [(2, 2, [some 2, some 3]), (2, 3, [some 2, some 3]),
       (3, 2, [some 3, none]), (3, 3, [some 3, none])])
    (hd4a : d4a ∈ [2, 3]) (hd4h : d4h ∈ [2, 3])
    (hgate : ¬ ((0 : ℤ) = 1 ∧ 2 < vOf ra rh)) :
    (canon (keyCntOf 0 (keyPaths 0 ra rh da dh) sa sh d4a d4h
        false)).isEmpty
      ∨ keyTupleOf 0 (keyPaths 0 ra rh da dh) sa sh d4a d4h ends
          ∈ distinctData := by
  have hra0 : 0 ≤ ra := Nat.zero_le ra
  interval_cases ra
  · exact CgCompleteFast.mem_or_empty_of_fastCheckRa CgCompleteFastG0Ra0to1.complete_ra0 hrh hda hdh hregime hd4a hd4h hgate
  · exact CgCompleteFast.mem_or_empty_of_fastCheckRa CgCompleteFastG0Ra0to1.complete_ra1 hrh hda hdh hregime hd4a hd4h hgate
  · exact CgCompleteFast.mem_or_empty_of_fastCheckRa CgCompleteFastG0Ra2to3.complete_ra2 hrh hda hdh hregime hd4a hd4h hgate
  · exact CgCompleteFast.mem_or_empty_of_fastCheckRa CgCompleteFastG0Ra2to3.complete_ra3 hrh hda hdh hregime hd4a hd4h hgate
  · exact CgCompleteFast.mem_or_empty_of_fastCheckRa CgCompleteFastG0Ra4to5.complete_ra4 hrh hda hdh hregime hd4a hd4h hgate
  · exact CgCompleteFast.mem_or_empty_of_fastCheckRa CgCompleteFastG0Ra4to5.complete_ra5 hrh hda hdh hregime hd4a hd4h hgate
  · exact CgCompleteFast.mem_or_empty_of_fastCheckRa CgCompleteFastG0Ra6.complete_ra6 hrh hda hdh hregime hd4a hd4h hgate
  · exact CgCompleteFast.mem_or_empty_of_fastCheckRa CgCompleteFastG0Ra7.complete_ra7 hrh hda hdh hregime hd4a hd4h hgate
  · exact CgCompleteFast.mem_or_empty_of_fastCheckRa CgCompleteFastG0Ra8to9.complete_ra8 hrh hda hdh hregime hd4a hd4h hgate
  · exact CgCompleteFast.mem_or_empty_of_fastCheckRa CgCompleteFastG0Ra8to9.complete_ra9 hrh hda hdh hregime hd4a hd4h hgate
  · exact CgCompleteFast.mem_or_empty_of_fastCheckRa CgCompleteFastG0Ra10to11.complete_ra10 hrh hda hdh hregime hd4a hd4h hgate
  · exact CgCompleteFast.mem_or_empty_of_fastCheckRa CgCompleteFastG0Ra10to11.complete_ra11 hrh hda hdh hregime hd4a hd4h hgate
  · exact CgCompleteFast.mem_or_empty_of_fastCheckRa CgCompleteFastG0Ra12to13.complete_ra12 hrh hda hdh hregime hd4a hd4h hgate
  · exact CgCompleteFast.mem_or_empty_of_fastCheckRa CgCompleteFastG0Ra12to13.complete_ra13 hrh hda hdh hregime hd4a hd4h hgate
  · exact CgCompleteFast.mem_or_empty_of_fastCheckRa CgCompleteFastG0Ra14to15.complete_ra14 hrh hda hdh hregime hd4a hd4h hgate
  · exact CgCompleteFast.mem_or_empty_of_fastCheckRa CgCompleteFastG0Ra14to15.complete_ra15 hrh hda hdh hregime hd4a hd4h hgate

theorem k_bounds_of_ra_lt {ra rh da dh : ℕ} (hra : ra < 16)
    (hrh : rh < 16) (hda : da ∈ [1, 3, 5, 7]) (hdh : dh ∈ [1, 3, 5, 7]) :
    ∀ r ∈ keyPaths 0 ra rh da dh, 0 ≤ r.2.2 ∧ r.2.2 ≤ 4 := by
  have hra0 : 0 ≤ ra := Nat.zero_le ra
  interval_cases ra
  · exact CgCompleteFast.k_bounds_of_fastCheckRa CgCompleteFastG0Ra0to1.complete_ra0 hrh hda hdh
  · exact CgCompleteFast.k_bounds_of_fastCheckRa CgCompleteFastG0Ra0to1.complete_ra1 hrh hda hdh
  · exact CgCompleteFast.k_bounds_of_fastCheckRa CgCompleteFastG0Ra2to3.complete_ra2 hrh hda hdh
  · exact CgCompleteFast.k_bounds_of_fastCheckRa CgCompleteFastG0Ra2to3.complete_ra3 hrh hda hdh
  · exact CgCompleteFast.k_bounds_of_fastCheckRa CgCompleteFastG0Ra4to5.complete_ra4 hrh hda hdh
  · exact CgCompleteFast.k_bounds_of_fastCheckRa CgCompleteFastG0Ra4to5.complete_ra5 hrh hda hdh
  · exact CgCompleteFast.k_bounds_of_fastCheckRa CgCompleteFastG0Ra6.complete_ra6 hrh hda hdh
  · exact CgCompleteFast.k_bounds_of_fastCheckRa CgCompleteFastG0Ra7.complete_ra7 hrh hda hdh
  · exact CgCompleteFast.k_bounds_of_fastCheckRa CgCompleteFastG0Ra8to9.complete_ra8 hrh hda hdh
  · exact CgCompleteFast.k_bounds_of_fastCheckRa CgCompleteFastG0Ra8to9.complete_ra9 hrh hda hdh
  · exact CgCompleteFast.k_bounds_of_fastCheckRa CgCompleteFastG0Ra10to11.complete_ra10 hrh hda hdh
  · exact CgCompleteFast.k_bounds_of_fastCheckRa CgCompleteFastG0Ra10to11.complete_ra11 hrh hda hdh
  · exact CgCompleteFast.k_bounds_of_fastCheckRa CgCompleteFastG0Ra12to13.complete_ra12 hrh hda hdh
  · exact CgCompleteFast.k_bounds_of_fastCheckRa CgCompleteFastG0Ra12to13.complete_ra13 hrh hda hdh
  · exact CgCompleteFast.k_bounds_of_fastCheckRa CgCompleteFastG0Ra14to15.complete_ra14 hrh hda hdh
  · exact CgCompleteFast.k_bounds_of_fastCheckRa CgCompleteFastG0Ra14to15.complete_ra15 hrh hda hdh

theorem cg_le_cond_of_key_compact {ra rh da dh sa sh d4a d4h : ℕ} {p m : ℝ}
    (hra : ra < 16)
    (hrh : rh < 16) (hda : da ∈ [1, 3, 5, 7]) (hdh : dh ∈ [1, 3, 5, 7])
    (hregime : (sa, sh, [some (2 : ℤ), some 3]) ∈
      [(2, 2, [some (2 : ℤ), some 3]), (2, 3, [some (2 : ℤ), some 3]),
       (3, 2, [some (3 : ℤ), none]), (3, 3, [some (3 : ℤ), none])])
    (hd4a : d4a ∈ [2, 3]) (hd4h : d4h ∈ [2, 3])
    (hgate : ¬ ((0 : ℤ) = 1 ∧ 2 < vOf ra rh))
    (hp0 : 0 < p) (hp1 : p < 1) (hp23 : p < 2 / 3)
    (hlo : (787975308 : ℝ) ≤ 1248911316 * p)
    (hhi : 1248911316 * p ≤ 787975308 + 1)
    (hcnt : ∃ k ≤ 4, ∃ oa ≤ 4,
      0 < keyCntOf 0 (keyPaths 0 ra rh da dh) sa sh d4a d4h false k oa)
    (hm1 : 2 + p ≤ m) (hm2 : m ≤ 3 + p) :
    CgCertificateBridge.cg 0 ≤ CgMobius.cond
      (CgEnumeration.mass
        (keyCntOf 0 (keyPaths 0 ra rh da dh) sa sh d4a d4h true) p)
      (CgEnumeration.moment
        (keyCntOf 0 (keyPaths 0 ra rh da dh) sa sh d4a d4h true) p)
      (CgEnumeration.mass
        (keyCntOf 0 (keyPaths 0 ra rh da dh) sa sh d4a d4h false) p)
      (CgEnumeration.moment
        (keyCntOf 0 (keyPaths 0 ra rh da dh) sa sh d4a d4h false) p)
      m := by
  have hra0 : 0 ≤ ra := Nat.zero_le ra
  interval_cases ra
  · exact CgCompleteFast.cg_le_cond_of_key_compact CgCompleteFastG0Ra0to1.complete_ra0 distinctData_check CgCertificateBridge.cg_zero hrh hda hdh hregime hd4a hd4h hgate hp0 hp1 hp23 hlo hhi hcnt hm1 hm2
  · exact CgCompleteFast.cg_le_cond_of_key_compact CgCompleteFastG0Ra0to1.complete_ra1 distinctData_check CgCertificateBridge.cg_zero hrh hda hdh hregime hd4a hd4h hgate hp0 hp1 hp23 hlo hhi hcnt hm1 hm2
  · exact CgCompleteFast.cg_le_cond_of_key_compact CgCompleteFastG0Ra2to3.complete_ra2 distinctData_check CgCertificateBridge.cg_zero hrh hda hdh hregime hd4a hd4h hgate hp0 hp1 hp23 hlo hhi hcnt hm1 hm2
  · exact CgCompleteFast.cg_le_cond_of_key_compact CgCompleteFastG0Ra2to3.complete_ra3 distinctData_check CgCertificateBridge.cg_zero hrh hda hdh hregime hd4a hd4h hgate hp0 hp1 hp23 hlo hhi hcnt hm1 hm2
  · exact CgCompleteFast.cg_le_cond_of_key_compact CgCompleteFastG0Ra4to5.complete_ra4 distinctData_check CgCertificateBridge.cg_zero hrh hda hdh hregime hd4a hd4h hgate hp0 hp1 hp23 hlo hhi hcnt hm1 hm2
  · exact CgCompleteFast.cg_le_cond_of_key_compact CgCompleteFastG0Ra4to5.complete_ra5 distinctData_check CgCertificateBridge.cg_zero hrh hda hdh hregime hd4a hd4h hgate hp0 hp1 hp23 hlo hhi hcnt hm1 hm2
  · exact CgCompleteFast.cg_le_cond_of_key_compact CgCompleteFastG0Ra6.complete_ra6 distinctData_check CgCertificateBridge.cg_zero hrh hda hdh hregime hd4a hd4h hgate hp0 hp1 hp23 hlo hhi hcnt hm1 hm2
  · exact CgCompleteFast.cg_le_cond_of_key_compact CgCompleteFastG0Ra7.complete_ra7 distinctData_check CgCertificateBridge.cg_zero hrh hda hdh hregime hd4a hd4h hgate hp0 hp1 hp23 hlo hhi hcnt hm1 hm2
  · exact CgCompleteFast.cg_le_cond_of_key_compact CgCompleteFastG0Ra8to9.complete_ra8 distinctData_check CgCertificateBridge.cg_zero hrh hda hdh hregime hd4a hd4h hgate hp0 hp1 hp23 hlo hhi hcnt hm1 hm2
  · exact CgCompleteFast.cg_le_cond_of_key_compact CgCompleteFastG0Ra8to9.complete_ra9 distinctData_check CgCertificateBridge.cg_zero hrh hda hdh hregime hd4a hd4h hgate hp0 hp1 hp23 hlo hhi hcnt hm1 hm2
  · exact CgCompleteFast.cg_le_cond_of_key_compact CgCompleteFastG0Ra10to11.complete_ra10 distinctData_check CgCertificateBridge.cg_zero hrh hda hdh hregime hd4a hd4h hgate hp0 hp1 hp23 hlo hhi hcnt hm1 hm2
  · exact CgCompleteFast.cg_le_cond_of_key_compact CgCompleteFastG0Ra10to11.complete_ra11 distinctData_check CgCertificateBridge.cg_zero hrh hda hdh hregime hd4a hd4h hgate hp0 hp1 hp23 hlo hhi hcnt hm1 hm2
  · exact CgCompleteFast.cg_le_cond_of_key_compact CgCompleteFastG0Ra12to13.complete_ra12 distinctData_check CgCertificateBridge.cg_zero hrh hda hdh hregime hd4a hd4h hgate hp0 hp1 hp23 hlo hhi hcnt hm1 hm2
  · exact CgCompleteFast.cg_le_cond_of_key_compact CgCompleteFastG0Ra12to13.complete_ra13 distinctData_check CgCertificateBridge.cg_zero hrh hda hdh hregime hd4a hd4h hgate hp0 hp1 hp23 hlo hhi hcnt hm1 hm2
  · exact CgCompleteFast.cg_le_cond_of_key_compact CgCompleteFastG0Ra14to15.complete_ra14 distinctData_check CgCertificateBridge.cg_zero hrh hda hdh hregime hd4a hd4h hgate hp0 hp1 hp23 hlo hhi hcnt hm1 hm2
  · exact CgCompleteFast.cg_le_cond_of_key_compact CgCompleteFastG0Ra14to15.complete_ra15 distinctData_check CgCertificateBridge.cg_zero hrh hda hdh hregime hd4a hd4h hgate hp0 hp1 hp23 hlo hhi hcnt hm1 hm2

theorem cg_le_cond_of_key_ray {ra rh da dh sa sh d4a d4h : ℕ} {p m : ℝ}
    (hra : ra < 16)
    (hrh : rh < 16) (hda : da ∈ [1, 3, 5, 7]) (hdh : dh ∈ [1, 3, 5, 7])
    (hregime : (sa, sh, [some (3 : ℤ), none]) ∈
      [(2, 2, [some (2 : ℤ), some 3]), (2, 3, [some (2 : ℤ), some 3]),
       (3, 2, [some (3 : ℤ), none]), (3, 3, [some (3 : ℤ), none])])
    (hd4a : d4a ∈ [2, 3]) (hd4h : d4h ∈ [2, 3])
    (hgate : ¬ ((0 : ℤ) = 1 ∧ 2 < vOf ra rh))
    (hp0 : 0 < p) (hp1 : p < 1) (hp23 : p < 2 / 3)
    (hlo : (787975308 : ℝ) ≤ 1248911316 * p)
    (hhi : 1248911316 * p ≤ 787975308 + 1)
    (hcnt : ∃ k ≤ 4, ∃ oa ≤ 4,
      0 < keyCntOf 0 (keyPaths 0 ra rh da dh) sa sh d4a d4h false k oa)
    (hm1 : 3 + p ≤ m) :
    CgCertificateBridge.cg 0 ≤ CgMobius.cond
      (CgEnumeration.mass
        (keyCntOf 0 (keyPaths 0 ra rh da dh) sa sh d4a d4h true) p)
      (CgEnumeration.moment
        (keyCntOf 0 (keyPaths 0 ra rh da dh) sa sh d4a d4h true) p)
      (CgEnumeration.mass
        (keyCntOf 0 (keyPaths 0 ra rh da dh) sa sh d4a d4h false) p)
      (CgEnumeration.moment
        (keyCntOf 0 (keyPaths 0 ra rh da dh) sa sh d4a d4h false) p)
      m := by
  have hra0 : 0 ≤ ra := Nat.zero_le ra
  interval_cases ra
  · exact CgCompleteFast.cg_le_cond_of_key_ray CgCompleteFastG0Ra0to1.complete_ra0 distinctData_check CgCertificateBridge.cg_zero hrh hda hdh hregime hd4a hd4h hgate hp0 hp1 hp23 hlo hhi hcnt hm1
  · exact CgCompleteFast.cg_le_cond_of_key_ray CgCompleteFastG0Ra0to1.complete_ra1 distinctData_check CgCertificateBridge.cg_zero hrh hda hdh hregime hd4a hd4h hgate hp0 hp1 hp23 hlo hhi hcnt hm1
  · exact CgCompleteFast.cg_le_cond_of_key_ray CgCompleteFastG0Ra2to3.complete_ra2 distinctData_check CgCertificateBridge.cg_zero hrh hda hdh hregime hd4a hd4h hgate hp0 hp1 hp23 hlo hhi hcnt hm1
  · exact CgCompleteFast.cg_le_cond_of_key_ray CgCompleteFastG0Ra2to3.complete_ra3 distinctData_check CgCertificateBridge.cg_zero hrh hda hdh hregime hd4a hd4h hgate hp0 hp1 hp23 hlo hhi hcnt hm1
  · exact CgCompleteFast.cg_le_cond_of_key_ray CgCompleteFastG0Ra4to5.complete_ra4 distinctData_check CgCertificateBridge.cg_zero hrh hda hdh hregime hd4a hd4h hgate hp0 hp1 hp23 hlo hhi hcnt hm1
  · exact CgCompleteFast.cg_le_cond_of_key_ray CgCompleteFastG0Ra4to5.complete_ra5 distinctData_check CgCertificateBridge.cg_zero hrh hda hdh hregime hd4a hd4h hgate hp0 hp1 hp23 hlo hhi hcnt hm1
  · exact CgCompleteFast.cg_le_cond_of_key_ray CgCompleteFastG0Ra6.complete_ra6 distinctData_check CgCertificateBridge.cg_zero hrh hda hdh hregime hd4a hd4h hgate hp0 hp1 hp23 hlo hhi hcnt hm1
  · exact CgCompleteFast.cg_le_cond_of_key_ray CgCompleteFastG0Ra7.complete_ra7 distinctData_check CgCertificateBridge.cg_zero hrh hda hdh hregime hd4a hd4h hgate hp0 hp1 hp23 hlo hhi hcnt hm1
  · exact CgCompleteFast.cg_le_cond_of_key_ray CgCompleteFastG0Ra8to9.complete_ra8 distinctData_check CgCertificateBridge.cg_zero hrh hda hdh hregime hd4a hd4h hgate hp0 hp1 hp23 hlo hhi hcnt hm1
  · exact CgCompleteFast.cg_le_cond_of_key_ray CgCompleteFastG0Ra8to9.complete_ra9 distinctData_check CgCertificateBridge.cg_zero hrh hda hdh hregime hd4a hd4h hgate hp0 hp1 hp23 hlo hhi hcnt hm1
  · exact CgCompleteFast.cg_le_cond_of_key_ray CgCompleteFastG0Ra10to11.complete_ra10 distinctData_check CgCertificateBridge.cg_zero hrh hda hdh hregime hd4a hd4h hgate hp0 hp1 hp23 hlo hhi hcnt hm1
  · exact CgCompleteFast.cg_le_cond_of_key_ray CgCompleteFastG0Ra10to11.complete_ra11 distinctData_check CgCertificateBridge.cg_zero hrh hda hdh hregime hd4a hd4h hgate hp0 hp1 hp23 hlo hhi hcnt hm1
  · exact CgCompleteFast.cg_le_cond_of_key_ray CgCompleteFastG0Ra12to13.complete_ra12 distinctData_check CgCertificateBridge.cg_zero hrh hda hdh hregime hd4a hd4h hgate hp0 hp1 hp23 hlo hhi hcnt hm1
  · exact CgCompleteFast.cg_le_cond_of_key_ray CgCompleteFastG0Ra12to13.complete_ra13 distinctData_check CgCertificateBridge.cg_zero hrh hda hdh hregime hd4a hd4h hgate hp0 hp1 hp23 hlo hhi hcnt hm1
  · exact CgCompleteFast.cg_le_cond_of_key_ray CgCompleteFastG0Ra14to15.complete_ra14 distinctData_check CgCertificateBridge.cg_zero hrh hda hdh hregime hd4a hd4h hgate hp0 hp1 hp23 hlo hhi hcnt hm1
  · exact CgCompleteFast.cg_le_cond_of_key_ray CgCompleteFastG0Ra14to15.complete_ra15 distinctData_check CgCertificateBridge.cg_zero hrh hda hdh hregime hd4a hd4h hgate hp0 hp1 hp23 hlo hhi hcnt hm1

end CgCompleteG0Assembly
