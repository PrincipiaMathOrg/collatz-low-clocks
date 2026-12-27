import Mathlib
import Collatz.Community.Ledger.CgCompleteFast
import Collatz.Community.Ledger.CgCompleteG1Ra0
import Collatz.Community.Ledger.CgCompleteFastG1Ra1to2
import Collatz.Community.Ledger.CgCompleteFastG1Ra3to4
import Collatz.Community.Ledger.CgCompleteFastG1Ra5to6
import Collatz.Community.Ledger.CgCompleteFastG1Ra7to8
import Collatz.Community.Ledger.CgCompleteFastG1Ra9to10
import Collatz.Community.Ledger.CgCompleteFastG1Ra11to12
import Collatz.Community.Ledger.CgCompleteFastG1Ra13to14
import Collatz.Community.Ledger.CgCompleteFastG1Ra15
import Collatz.Community.Ledger.CgShardG1A
import Collatz.Community.Ledger.CgShardG1B
import Collatz.Community.Ledger.CgShardG1CtoF
import Collatz.Community.Ledger.CgShardG1GtoH

/-! c_g completeness assembly G1 (lean-5307cbdbf72e stage 3):
all ra<16 complete (fastCheckRa reps; G1 ra0 original completeCheckRa) + distinct data checked + consumer wrappers. cg numerator 221688 unchanged. -/

namespace CgCompleteG1Assembly

open CgCompleteCommon

def distinctData :
    List (List (ℕ × ℕ × ℕ) × List (ℕ × ℕ × ℕ) × List (Option ℤ)) :=
  CgShardG1A.data ++ CgShardG1B.data ++ CgShardG1C.data ++ CgShardG1D.data ++ CgShardG1E.data ++ CgShardG1F.data ++ CgShardG1G.data ++ CgShardG1H.data

theorem distinctData_length : distinctData.length = 464 := by
  simp [distinctData, List.length_append, CgShardG1A.data_length, CgShardG1B.data_length, CgShardG1C.data_length, CgShardG1D.data_length, CgShardG1E.data_length, CgShardG1F.data_length, CgShardG1G.data_length, CgShardG1H.data_length]

theorem distinctData_check :
    distinctData.all (CgShardCommon.checkTuple 221688) = true := by
  simp [distinctData, List.all_append, CgShardG1A.data_check, CgShardG1B.data_check, CgShardG1C.data_check, CgShardG1D.data_check, CgShardG1E.data_check, CgShardG1F.data_check, CgShardG1G.data_check, CgShardG1H.data_check]

theorem mem_or_empty_of_ra_lt {ra rh da dh sa sh d4a d4h : ℕ}
    {ends : List (Option ℤ)} (hra : ra < 16) (hrh : rh < 16)
    (hda : da ∈ [1, 3, 5, 7]) (hdh : dh ∈ [1, 3, 5, 7])
    (hregime : (sa, sh, ends) ∈
      [(2, 2, [some 2, some 3]), (2, 3, [some 2, some 3]),
       (3, 2, [some 3, none]), (3, 3, [some 3, none])])
    (hd4a : d4a ∈ [2, 3]) (hd4h : d4h ∈ [2, 3])
    (hgate : ¬ ((1 : ℤ) = 1 ∧ 2 < vOf ra rh)) :
    (canon (keyCntOf 1 (keyPaths 1 ra rh da dh) sa sh d4a d4h
        false)).isEmpty
      ∨ keyTupleOf 1 (keyPaths 1 ra rh da dh) sa sh d4a d4h ends
          ∈ distinctData := by
  have hra0 : 0 ≤ ra := Nat.zero_le ra
  interval_cases ra
  · exact CgCompleteExtract.mem_or_empty_of_completeCheckRa CgCompleteG1Ra0.complete_ra0 hrh hda hdh hregime hd4a hd4h hgate
  · exact CgCompleteFast.mem_or_empty_of_fastCheckRa CgCompleteFastG1Ra1to2.complete_ra1 hrh hda hdh hregime hd4a hd4h hgate
  · exact CgCompleteFast.mem_or_empty_of_fastCheckRa CgCompleteFastG1Ra1to2.complete_ra2 hrh hda hdh hregime hd4a hd4h hgate
  · exact CgCompleteFast.mem_or_empty_of_fastCheckRa CgCompleteFastG1Ra3to4.complete_ra3 hrh hda hdh hregime hd4a hd4h hgate
  · exact CgCompleteFast.mem_or_empty_of_fastCheckRa CgCompleteFastG1Ra3to4.complete_ra4 hrh hda hdh hregime hd4a hd4h hgate
  · exact CgCompleteFast.mem_or_empty_of_fastCheckRa CgCompleteFastG1Ra5to6.complete_ra5 hrh hda hdh hregime hd4a hd4h hgate
  · exact CgCompleteFast.mem_or_empty_of_fastCheckRa CgCompleteFastG1Ra5to6.complete_ra6 hrh hda hdh hregime hd4a hd4h hgate
  · exact CgCompleteFast.mem_or_empty_of_fastCheckRa CgCompleteFastG1Ra7to8.complete_ra7 hrh hda hdh hregime hd4a hd4h hgate
  · exact CgCompleteFast.mem_or_empty_of_fastCheckRa CgCompleteFastG1Ra7to8.complete_ra8 hrh hda hdh hregime hd4a hd4h hgate
  · exact CgCompleteFast.mem_or_empty_of_fastCheckRa CgCompleteFastG1Ra9to10.complete_ra9 hrh hda hdh hregime hd4a hd4h hgate
  · exact CgCompleteFast.mem_or_empty_of_fastCheckRa CgCompleteFastG1Ra9to10.complete_ra10 hrh hda hdh hregime hd4a hd4h hgate
  · exact CgCompleteFast.mem_or_empty_of_fastCheckRa CgCompleteFastG1Ra11to12.complete_ra11 hrh hda hdh hregime hd4a hd4h hgate
  · exact CgCompleteFast.mem_or_empty_of_fastCheckRa CgCompleteFastG1Ra11to12.complete_ra12 hrh hda hdh hregime hd4a hd4h hgate
  · exact CgCompleteFast.mem_or_empty_of_fastCheckRa CgCompleteFastG1Ra13to14.complete_ra13 hrh hda hdh hregime hd4a hd4h hgate
  · exact CgCompleteFast.mem_or_empty_of_fastCheckRa CgCompleteFastG1Ra13to14.complete_ra14 hrh hda hdh hregime hd4a hd4h hgate
  · exact CgCompleteFast.mem_or_empty_of_fastCheckRa CgCompleteFastG1Ra15.complete_ra15 hrh hda hdh hregime hd4a hd4h hgate

theorem k_bounds_of_ra_lt {ra rh da dh : ℕ} (hra : ra < 16)
    (hrh : rh < 16) (hda : da ∈ [1, 3, 5, 7]) (hdh : dh ∈ [1, 3, 5, 7]) :
    ∀ r ∈ keyPaths 1 ra rh da dh, 0 ≤ r.2.2 ∧ r.2.2 ≤ 4 := by
  have hra0 : 0 ≤ ra := Nat.zero_le ra
  interval_cases ra
  · exact CgCompleteExtract.k_bounds_of_completeCheckRa CgCompleteG1Ra0.complete_ra0 hrh hda hdh
  · exact CgCompleteFast.k_bounds_of_fastCheckRa CgCompleteFastG1Ra1to2.complete_ra1 hrh hda hdh
  · exact CgCompleteFast.k_bounds_of_fastCheckRa CgCompleteFastG1Ra1to2.complete_ra2 hrh hda hdh
  · exact CgCompleteFast.k_bounds_of_fastCheckRa CgCompleteFastG1Ra3to4.complete_ra3 hrh hda hdh
  · exact CgCompleteFast.k_bounds_of_fastCheckRa CgCompleteFastG1Ra3to4.complete_ra4 hrh hda hdh
  · exact CgCompleteFast.k_bounds_of_fastCheckRa CgCompleteFastG1Ra5to6.complete_ra5 hrh hda hdh
  · exact CgCompleteFast.k_bounds_of_fastCheckRa CgCompleteFastG1Ra5to6.complete_ra6 hrh hda hdh
  · exact CgCompleteFast.k_bounds_of_fastCheckRa CgCompleteFastG1Ra7to8.complete_ra7 hrh hda hdh
  · exact CgCompleteFast.k_bounds_of_fastCheckRa CgCompleteFastG1Ra7to8.complete_ra8 hrh hda hdh
  · exact CgCompleteFast.k_bounds_of_fastCheckRa CgCompleteFastG1Ra9to10.complete_ra9 hrh hda hdh
  · exact CgCompleteFast.k_bounds_of_fastCheckRa CgCompleteFastG1Ra9to10.complete_ra10 hrh hda hdh
  · exact CgCompleteFast.k_bounds_of_fastCheckRa CgCompleteFastG1Ra11to12.complete_ra11 hrh hda hdh
  · exact CgCompleteFast.k_bounds_of_fastCheckRa CgCompleteFastG1Ra11to12.complete_ra12 hrh hda hdh
  · exact CgCompleteFast.k_bounds_of_fastCheckRa CgCompleteFastG1Ra13to14.complete_ra13 hrh hda hdh
  · exact CgCompleteFast.k_bounds_of_fastCheckRa CgCompleteFastG1Ra13to14.complete_ra14 hrh hda hdh
  · exact CgCompleteFast.k_bounds_of_fastCheckRa CgCompleteFastG1Ra15.complete_ra15 hrh hda hdh

theorem cg_le_cond_of_key_compact {ra rh da dh sa sh d4a d4h : ℕ} {p m : ℝ}
    (hra : ra < 16)
    (hrh : rh < 16) (hda : da ∈ [1, 3, 5, 7]) (hdh : dh ∈ [1, 3, 5, 7])
    (hregime : (sa, sh, [some (2 : ℤ), some 3]) ∈
      [(2, 2, [some (2 : ℤ), some 3]), (2, 3, [some (2 : ℤ), some 3]),
       (3, 2, [some (3 : ℤ), none]), (3, 3, [some (3 : ℤ), none])])
    (hd4a : d4a ∈ [2, 3]) (hd4h : d4h ∈ [2, 3])
    (hgate : ¬ ((1 : ℤ) = 1 ∧ 2 < vOf ra rh))
    (hp0 : 0 < p) (hp1 : p < 1) (hp23 : p < 2 / 3)
    (hlo : (787975308 : ℝ) ≤ 1248911316 * p)
    (hhi : 1248911316 * p ≤ 787975308 + 1)
    (hcnt : ∃ k ≤ 4, ∃ oa ≤ 4,
      0 < keyCntOf 1 (keyPaths 1 ra rh da dh) sa sh d4a d4h false k oa)
    (hm1 : 2 + p ≤ m) (hm2 : m ≤ 3 + p) :
    CgCertificateBridge.cg 1 ≤ CgMobius.cond
      (CgEnumeration.mass
        (keyCntOf 1 (keyPaths 1 ra rh da dh) sa sh d4a d4h true) p)
      (CgEnumeration.moment
        (keyCntOf 1 (keyPaths 1 ra rh da dh) sa sh d4a d4h true) p)
      (CgEnumeration.mass
        (keyCntOf 1 (keyPaths 1 ra rh da dh) sa sh d4a d4h false) p)
      (CgEnumeration.moment
        (keyCntOf 1 (keyPaths 1 ra rh da dh) sa sh d4a d4h false) p)
      m := by
  have hra0 : 0 ≤ ra := Nat.zero_le ra
  interval_cases ra
  · exact CgCompleteExtract.cg_le_cond_of_key_compact CgCompleteG1Ra0.complete_ra0 distinctData_check CgCertificateBridge.cg_one hrh hda hdh hregime hd4a hd4h hgate hp0 hp1 hp23 hlo hhi hcnt hm1 hm2
  · exact CgCompleteFast.cg_le_cond_of_key_compact CgCompleteFastG1Ra1to2.complete_ra1 distinctData_check CgCertificateBridge.cg_one hrh hda hdh hregime hd4a hd4h hgate hp0 hp1 hp23 hlo hhi hcnt hm1 hm2
  · exact CgCompleteFast.cg_le_cond_of_key_compact CgCompleteFastG1Ra1to2.complete_ra2 distinctData_check CgCertificateBridge.cg_one hrh hda hdh hregime hd4a hd4h hgate hp0 hp1 hp23 hlo hhi hcnt hm1 hm2
  · exact CgCompleteFast.cg_le_cond_of_key_compact CgCompleteFastG1Ra3to4.complete_ra3 distinctData_check CgCertificateBridge.cg_one hrh hda hdh hregime hd4a hd4h hgate hp0 hp1 hp23 hlo hhi hcnt hm1 hm2
  · exact CgCompleteFast.cg_le_cond_of_key_compact CgCompleteFastG1Ra3to4.complete_ra4 distinctData_check CgCertificateBridge.cg_one hrh hda hdh hregime hd4a hd4h hgate hp0 hp1 hp23 hlo hhi hcnt hm1 hm2
  · exact CgCompleteFast.cg_le_cond_of_key_compact CgCompleteFastG1Ra5to6.complete_ra5 distinctData_check CgCertificateBridge.cg_one hrh hda hdh hregime hd4a hd4h hgate hp0 hp1 hp23 hlo hhi hcnt hm1 hm2
  · exact CgCompleteFast.cg_le_cond_of_key_compact CgCompleteFastG1Ra5to6.complete_ra6 distinctData_check CgCertificateBridge.cg_one hrh hda hdh hregime hd4a hd4h hgate hp0 hp1 hp23 hlo hhi hcnt hm1 hm2
  · exact CgCompleteFast.cg_le_cond_of_key_compact CgCompleteFastG1Ra7to8.complete_ra7 distinctData_check CgCertificateBridge.cg_one hrh hda hdh hregime hd4a hd4h hgate hp0 hp1 hp23 hlo hhi hcnt hm1 hm2
  · exact CgCompleteFast.cg_le_cond_of_key_compact CgCompleteFastG1Ra7to8.complete_ra8 distinctData_check CgCertificateBridge.cg_one hrh hda hdh hregime hd4a hd4h hgate hp0 hp1 hp23 hlo hhi hcnt hm1 hm2
  · exact CgCompleteFast.cg_le_cond_of_key_compact CgCompleteFastG1Ra9to10.complete_ra9 distinctData_check CgCertificateBridge.cg_one hrh hda hdh hregime hd4a hd4h hgate hp0 hp1 hp23 hlo hhi hcnt hm1 hm2
  · exact CgCompleteFast.cg_le_cond_of_key_compact CgCompleteFastG1Ra9to10.complete_ra10 distinctData_check CgCertificateBridge.cg_one hrh hda hdh hregime hd4a hd4h hgate hp0 hp1 hp23 hlo hhi hcnt hm1 hm2
  · exact CgCompleteFast.cg_le_cond_of_key_compact CgCompleteFastG1Ra11to12.complete_ra11 distinctData_check CgCertificateBridge.cg_one hrh hda hdh hregime hd4a hd4h hgate hp0 hp1 hp23 hlo hhi hcnt hm1 hm2
  · exact CgCompleteFast.cg_le_cond_of_key_compact CgCompleteFastG1Ra11to12.complete_ra12 distinctData_check CgCertificateBridge.cg_one hrh hda hdh hregime hd4a hd4h hgate hp0 hp1 hp23 hlo hhi hcnt hm1 hm2
  · exact CgCompleteFast.cg_le_cond_of_key_compact CgCompleteFastG1Ra13to14.complete_ra13 distinctData_check CgCertificateBridge.cg_one hrh hda hdh hregime hd4a hd4h hgate hp0 hp1 hp23 hlo hhi hcnt hm1 hm2
  · exact CgCompleteFast.cg_le_cond_of_key_compact CgCompleteFastG1Ra13to14.complete_ra14 distinctData_check CgCertificateBridge.cg_one hrh hda hdh hregime hd4a hd4h hgate hp0 hp1 hp23 hlo hhi hcnt hm1 hm2
  · exact CgCompleteFast.cg_le_cond_of_key_compact CgCompleteFastG1Ra15.complete_ra15 distinctData_check CgCertificateBridge.cg_one hrh hda hdh hregime hd4a hd4h hgate hp0 hp1 hp23 hlo hhi hcnt hm1 hm2

theorem cg_le_cond_of_key_ray {ra rh da dh sa sh d4a d4h : ℕ} {p m : ℝ}
    (hra : ra < 16)
    (hrh : rh < 16) (hda : da ∈ [1, 3, 5, 7]) (hdh : dh ∈ [1, 3, 5, 7])
    (hregime : (sa, sh, [some (3 : ℤ), none]) ∈
      [(2, 2, [some (2 : ℤ), some 3]), (2, 3, [some (2 : ℤ), some 3]),
       (3, 2, [some (3 : ℤ), none]), (3, 3, [some (3 : ℤ), none])])
    (hd4a : d4a ∈ [2, 3]) (hd4h : d4h ∈ [2, 3])
    (hgate : ¬ ((1 : ℤ) = 1 ∧ 2 < vOf ra rh))
    (hp0 : 0 < p) (hp1 : p < 1) (hp23 : p < 2 / 3)
    (hlo : (787975308 : ℝ) ≤ 1248911316 * p)
    (hhi : 1248911316 * p ≤ 787975308 + 1)
    (hcnt : ∃ k ≤ 4, ∃ oa ≤ 4,
      0 < keyCntOf 1 (keyPaths 1 ra rh da dh) sa sh d4a d4h false k oa)
    (hm1 : 3 + p ≤ m) :
    CgCertificateBridge.cg 1 ≤ CgMobius.cond
      (CgEnumeration.mass
        (keyCntOf 1 (keyPaths 1 ra rh da dh) sa sh d4a d4h true) p)
      (CgEnumeration.moment
        (keyCntOf 1 (keyPaths 1 ra rh da dh) sa sh d4a d4h true) p)
      (CgEnumeration.mass
        (keyCntOf 1 (keyPaths 1 ra rh da dh) sa sh d4a d4h false) p)
      (CgEnumeration.moment
        (keyCntOf 1 (keyPaths 1 ra rh da dh) sa sh d4a d4h false) p)
      m := by
  have hra0 : 0 ≤ ra := Nat.zero_le ra
  interval_cases ra
  · exact CgCompleteExtract.cg_le_cond_of_key_ray CgCompleteG1Ra0.complete_ra0 distinctData_check CgCertificateBridge.cg_one hrh hda hdh hregime hd4a hd4h hgate hp0 hp1 hp23 hlo hhi hcnt hm1
  · exact CgCompleteFast.cg_le_cond_of_key_ray CgCompleteFastG1Ra1to2.complete_ra1 distinctData_check CgCertificateBridge.cg_one hrh hda hdh hregime hd4a hd4h hgate hp0 hp1 hp23 hlo hhi hcnt hm1
  · exact CgCompleteFast.cg_le_cond_of_key_ray CgCompleteFastG1Ra1to2.complete_ra2 distinctData_check CgCertificateBridge.cg_one hrh hda hdh hregime hd4a hd4h hgate hp0 hp1 hp23 hlo hhi hcnt hm1
  · exact CgCompleteFast.cg_le_cond_of_key_ray CgCompleteFastG1Ra3to4.complete_ra3 distinctData_check CgCertificateBridge.cg_one hrh hda hdh hregime hd4a hd4h hgate hp0 hp1 hp23 hlo hhi hcnt hm1
  · exact CgCompleteFast.cg_le_cond_of_key_ray CgCompleteFastG1Ra3to4.complete_ra4 distinctData_check CgCertificateBridge.cg_one hrh hda hdh hregime hd4a hd4h hgate hp0 hp1 hp23 hlo hhi hcnt hm1
  · exact CgCompleteFast.cg_le_cond_of_key_ray CgCompleteFastG1Ra5to6.complete_ra5 distinctData_check CgCertificateBridge.cg_one hrh hda hdh hregime hd4a hd4h hgate hp0 hp1 hp23 hlo hhi hcnt hm1
  · exact CgCompleteFast.cg_le_cond_of_key_ray CgCompleteFastG1Ra5to6.complete_ra6 distinctData_check CgCertificateBridge.cg_one hrh hda hdh hregime hd4a hd4h hgate hp0 hp1 hp23 hlo hhi hcnt hm1
  · exact CgCompleteFast.cg_le_cond_of_key_ray CgCompleteFastG1Ra7to8.complete_ra7 distinctData_check CgCertificateBridge.cg_one hrh hda hdh hregime hd4a hd4h hgate hp0 hp1 hp23 hlo hhi hcnt hm1
  · exact CgCompleteFast.cg_le_cond_of_key_ray CgCompleteFastG1Ra7to8.complete_ra8 distinctData_check CgCertificateBridge.cg_one hrh hda hdh hregime hd4a hd4h hgate hp0 hp1 hp23 hlo hhi hcnt hm1
  · exact CgCompleteFast.cg_le_cond_of_key_ray CgCompleteFastG1Ra9to10.complete_ra9 distinctData_check CgCertificateBridge.cg_one hrh hda hdh hregime hd4a hd4h hgate hp0 hp1 hp23 hlo hhi hcnt hm1
  · exact CgCompleteFast.cg_le_cond_of_key_ray CgCompleteFastG1Ra9to10.complete_ra10 distinctData_check CgCertificateBridge.cg_one hrh hda hdh hregime hd4a hd4h hgate hp0 hp1 hp23 hlo hhi hcnt hm1
  · exact CgCompleteFast.cg_le_cond_of_key_ray CgCompleteFastG1Ra11to12.complete_ra11 distinctData_check CgCertificateBridge.cg_one hrh hda hdh hregime hd4a hd4h hgate hp0 hp1 hp23 hlo hhi hcnt hm1
  · exact CgCompleteFast.cg_le_cond_of_key_ray CgCompleteFastG1Ra11to12.complete_ra12 distinctData_check CgCertificateBridge.cg_one hrh hda hdh hregime hd4a hd4h hgate hp0 hp1 hp23 hlo hhi hcnt hm1
  · exact CgCompleteFast.cg_le_cond_of_key_ray CgCompleteFastG1Ra13to14.complete_ra13 distinctData_check CgCertificateBridge.cg_one hrh hda hdh hregime hd4a hd4h hgate hp0 hp1 hp23 hlo hhi hcnt hm1
  · exact CgCompleteFast.cg_le_cond_of_key_ray CgCompleteFastG1Ra13to14.complete_ra14 distinctData_check CgCertificateBridge.cg_one hrh hda hdh hregime hd4a hd4h hgate hp0 hp1 hp23 hlo hhi hcnt hm1
  · exact CgCompleteFast.cg_le_cond_of_key_ray CgCompleteFastG1Ra15.complete_ra15 distinctData_check CgCertificateBridge.cg_one hrh hda hdh hregime hd4a hd4h hgate hp0 hp1 hp23 hlo hhi hcnt hm1

end CgCompleteG1Assembly
