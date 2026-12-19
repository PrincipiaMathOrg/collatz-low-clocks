import Mathlib
import Collatz.Community.Ledger.CgCompleteFast
import Collatz.Community.Ledger.CgCompleteFastGm2Ra0to1
import Collatz.Community.Ledger.CgCompleteFastGm2Ra2to3
import Collatz.Community.Ledger.CgCompleteFastGm2Ra4to5
import Collatz.Community.Ledger.CgCompleteFastGm2Ra6to7
import Collatz.Community.Ledger.CgCompleteFastGm2Ra8to9
import Collatz.Community.Ledger.CgCompleteFastGm2Ra10to11
import Collatz.Community.Ledger.CgCompleteFastGm2Ra12to13
import Collatz.Community.Ledger.CgCompleteFastGm2Ra14to15
import Collatz.Community.Ledger.CgShardGm2AtoD
import Collatz.Community.Ledger.CgShardGm2EtoH
import Collatz.Community.Ledger.CgShardGm2ItoJ

/-! c_g completeness assembly Gm2 (lean-5307cbdbf72e stage 3):
all ra<16 complete (fastCheckRa reps) + distinct data checked + consumer wrappers. cg numerator 832517 unchanged. -/

namespace CgCompleteGm2Assembly

open CgCompleteCommon

def distinctData :
    List (List (ℕ × ℕ × ℕ) × List (ℕ × ℕ × ℕ) × List (Option ℤ)) :=
  CgShardGm2A.data ++ CgShardGm2B.data ++ CgShardGm2C.data ++ CgShardGm2D.data ++ CgShardGm2E.data ++ CgShardGm2F.data ++ CgShardGm2G.data ++ CgShardGm2H.data ++ CgShardGm2I.data ++ CgShardGm2J.data

theorem distinctData_length : distinctData.length = 564 := by
  simp [distinctData, List.length_append, CgShardGm2A.data_length, CgShardGm2B.data_length, CgShardGm2C.data_length, CgShardGm2D.data_length, CgShardGm2E.data_length, CgShardGm2F.data_length, CgShardGm2G.data_length, CgShardGm2H.data_length, CgShardGm2I.data_length, CgShardGm2J.data_length]

theorem distinctData_check :
    distinctData.all (CgShardCommon.checkTuple 832517) = true := by
  simp [distinctData, List.all_append, CgShardGm2A.data_check, CgShardGm2B.data_check, CgShardGm2C.data_check, CgShardGm2D.data_check, CgShardGm2E.data_check, CgShardGm2F.data_check, CgShardGm2G.data_check, CgShardGm2H.data_check, CgShardGm2I.data_check, CgShardGm2J.data_check]

theorem mem_or_empty_of_ra_lt {ra rh da dh sa sh d4a d4h : ℕ}
    {ends : List (Option ℤ)} (hra : ra < 16) (hrh : rh < 16)
    (hda : da ∈ [1, 3, 5, 7]) (hdh : dh ∈ [1, 3, 5, 7])
    (hregime : (sa, sh, ends) ∈
      [(2, 2, [some 2, some 3]), (2, 3, [some 2, some 3]),
       (3, 2, [some 3, none]), (3, 3, [some 3, none])])
    (hd4a : d4a ∈ [2, 3]) (hd4h : d4h ∈ [2, 3])
    (hgate : ¬ (((-2) : ℤ) = 1 ∧ 2 < vOf ra rh)) :
    (canon (keyCntOf (-2) (keyPaths (-2) ra rh da dh) sa sh d4a d4h
        false)).isEmpty
      ∨ keyTupleOf (-2) (keyPaths (-2) ra rh da dh) sa sh d4a d4h ends
          ∈ distinctData := by
  have hra0 : 0 ≤ ra := Nat.zero_le ra
  interval_cases ra
  · exact CgCompleteFast.mem_or_empty_of_fastCheckRa CgCompleteFastGm2Ra0to1.complete_ra0 hrh hda hdh hregime hd4a hd4h hgate
  · exact CgCompleteFast.mem_or_empty_of_fastCheckRa CgCompleteFastGm2Ra0to1.complete_ra1 hrh hda hdh hregime hd4a hd4h hgate
  · exact CgCompleteFast.mem_or_empty_of_fastCheckRa CgCompleteFastGm2Ra2to3.complete_ra2 hrh hda hdh hregime hd4a hd4h hgate
  · exact CgCompleteFast.mem_or_empty_of_fastCheckRa CgCompleteFastGm2Ra2to3.complete_ra3 hrh hda hdh hregime hd4a hd4h hgate
  · exact CgCompleteFast.mem_or_empty_of_fastCheckRa CgCompleteFastGm2Ra4to5.complete_ra4 hrh hda hdh hregime hd4a hd4h hgate
  · exact CgCompleteFast.mem_or_empty_of_fastCheckRa CgCompleteFastGm2Ra4to5.complete_ra5 hrh hda hdh hregime hd4a hd4h hgate
  · exact CgCompleteFast.mem_or_empty_of_fastCheckRa CgCompleteFastGm2Ra6to7.complete_ra6 hrh hda hdh hregime hd4a hd4h hgate
  · exact CgCompleteFast.mem_or_empty_of_fastCheckRa CgCompleteFastGm2Ra6to7.complete_ra7 hrh hda hdh hregime hd4a hd4h hgate
  · exact CgCompleteFast.mem_or_empty_of_fastCheckRa CgCompleteFastGm2Ra8to9.complete_ra8 hrh hda hdh hregime hd4a hd4h hgate
  · exact CgCompleteFast.mem_or_empty_of_fastCheckRa CgCompleteFastGm2Ra8to9.complete_ra9 hrh hda hdh hregime hd4a hd4h hgate
  · exact CgCompleteFast.mem_or_empty_of_fastCheckRa CgCompleteFastGm2Ra10to11.complete_ra10 hrh hda hdh hregime hd4a hd4h hgate
  · exact CgCompleteFast.mem_or_empty_of_fastCheckRa CgCompleteFastGm2Ra10to11.complete_ra11 hrh hda hdh hregime hd4a hd4h hgate
  · exact CgCompleteFast.mem_or_empty_of_fastCheckRa CgCompleteFastGm2Ra12to13.complete_ra12 hrh hda hdh hregime hd4a hd4h hgate
  · exact CgCompleteFast.mem_or_empty_of_fastCheckRa CgCompleteFastGm2Ra12to13.complete_ra13 hrh hda hdh hregime hd4a hd4h hgate
  · exact CgCompleteFast.mem_or_empty_of_fastCheckRa CgCompleteFastGm2Ra14to15.complete_ra14 hrh hda hdh hregime hd4a hd4h hgate
  · exact CgCompleteFast.mem_or_empty_of_fastCheckRa CgCompleteFastGm2Ra14to15.complete_ra15 hrh hda hdh hregime hd4a hd4h hgate

theorem k_bounds_of_ra_lt {ra rh da dh : ℕ} (hra : ra < 16)
    (hrh : rh < 16) (hda : da ∈ [1, 3, 5, 7]) (hdh : dh ∈ [1, 3, 5, 7]) :
    ∀ r ∈ keyPaths (-2) ra rh da dh, 0 ≤ r.2.2 ∧ r.2.2 ≤ 4 := by
  have hra0 : 0 ≤ ra := Nat.zero_le ra
  interval_cases ra
  · exact CgCompleteFast.k_bounds_of_fastCheckRa CgCompleteFastGm2Ra0to1.complete_ra0 hrh hda hdh
  · exact CgCompleteFast.k_bounds_of_fastCheckRa CgCompleteFastGm2Ra0to1.complete_ra1 hrh hda hdh
  · exact CgCompleteFast.k_bounds_of_fastCheckRa CgCompleteFastGm2Ra2to3.complete_ra2 hrh hda hdh
  · exact CgCompleteFast.k_bounds_of_fastCheckRa CgCompleteFastGm2Ra2to3.complete_ra3 hrh hda hdh
  · exact CgCompleteFast.k_bounds_of_fastCheckRa CgCompleteFastGm2Ra4to5.complete_ra4 hrh hda hdh
  · exact CgCompleteFast.k_bounds_of_fastCheckRa CgCompleteFastGm2Ra4to5.complete_ra5 hrh hda hdh
  · exact CgCompleteFast.k_bounds_of_fastCheckRa CgCompleteFastGm2Ra6to7.complete_ra6 hrh hda hdh
  · exact CgCompleteFast.k_bounds_of_fastCheckRa CgCompleteFastGm2Ra6to7.complete_ra7 hrh hda hdh
  · exact CgCompleteFast.k_bounds_of_fastCheckRa CgCompleteFastGm2Ra8to9.complete_ra8 hrh hda hdh
  · exact CgCompleteFast.k_bounds_of_fastCheckRa CgCompleteFastGm2Ra8to9.complete_ra9 hrh hda hdh
  · exact CgCompleteFast.k_bounds_of_fastCheckRa CgCompleteFastGm2Ra10to11.complete_ra10 hrh hda hdh
  · exact CgCompleteFast.k_bounds_of_fastCheckRa CgCompleteFastGm2Ra10to11.complete_ra11 hrh hda hdh
  · exact CgCompleteFast.k_bounds_of_fastCheckRa CgCompleteFastGm2Ra12to13.complete_ra12 hrh hda hdh
  · exact CgCompleteFast.k_bounds_of_fastCheckRa CgCompleteFastGm2Ra12to13.complete_ra13 hrh hda hdh
  · exact CgCompleteFast.k_bounds_of_fastCheckRa CgCompleteFastGm2Ra14to15.complete_ra14 hrh hda hdh
  · exact CgCompleteFast.k_bounds_of_fastCheckRa CgCompleteFastGm2Ra14to15.complete_ra15 hrh hda hdh

theorem cg_le_cond_of_key_compact {ra rh da dh sa sh d4a d4h : ℕ} {p m : ℝ}
    (hra : ra < 16)
    (hrh : rh < 16) (hda : da ∈ [1, 3, 5, 7]) (hdh : dh ∈ [1, 3, 5, 7])
    (hregime : (sa, sh, [some (2 : ℤ), some 3]) ∈
      [(2, 2, [some (2 : ℤ), some 3]), (2, 3, [some (2 : ℤ), some 3]),
       (3, 2, [some (3 : ℤ), none]), (3, 3, [some (3 : ℤ), none])])
    (hd4a : d4a ∈ [2, 3]) (hd4h : d4h ∈ [2, 3])
    (hgate : ¬ (((-2) : ℤ) = 1 ∧ 2 < vOf ra rh))
    (hp0 : 0 < p) (hp1 : p < 1) (hp23 : p < 2 / 3)
    (hlo : (787975308 : ℝ) ≤ 1248911316 * p)
    (hhi : 1248911316 * p ≤ 787975308 + 1)
    (hcnt : ∃ k ≤ 4, ∃ oa ≤ 4,
      0 < keyCntOf (-2) (keyPaths (-2) ra rh da dh) sa sh d4a d4h false k oa)
    (hm1 : 2 + p ≤ m) (hm2 : m ≤ 3 + p) :
    CgCertificateBridge.cg (-2) ≤ CgMobius.cond
      (CgEnumeration.mass
        (keyCntOf (-2) (keyPaths (-2) ra rh da dh) sa sh d4a d4h true) p)
      (CgEnumeration.moment
        (keyCntOf (-2) (keyPaths (-2) ra rh da dh) sa sh d4a d4h true) p)
      (CgEnumeration.mass
        (keyCntOf (-2) (keyPaths (-2) ra rh da dh) sa sh d4a d4h false) p)
      (CgEnumeration.moment
        (keyCntOf (-2) (keyPaths (-2) ra rh da dh) sa sh d4a d4h false) p)
      m := by
  have hra0 : 0 ≤ ra := Nat.zero_le ra
  interval_cases ra
  · exact CgCompleteFast.cg_le_cond_of_key_compact CgCompleteFastGm2Ra0to1.complete_ra0 distinctData_check CgCertificateBridge.cg_neg_two hrh hda hdh hregime hd4a hd4h hgate hp0 hp1 hp23 hlo hhi hcnt hm1 hm2
  · exact CgCompleteFast.cg_le_cond_of_key_compact CgCompleteFastGm2Ra0to1.complete_ra1 distinctData_check CgCertificateBridge.cg_neg_two hrh hda hdh hregime hd4a hd4h hgate hp0 hp1 hp23 hlo hhi hcnt hm1 hm2
  · exact CgCompleteFast.cg_le_cond_of_key_compact CgCompleteFastGm2Ra2to3.complete_ra2 distinctData_check CgCertificateBridge.cg_neg_two hrh hda hdh hregime hd4a hd4h hgate hp0 hp1 hp23 hlo hhi hcnt hm1 hm2
  · exact CgCompleteFast.cg_le_cond_of_key_compact CgCompleteFastGm2Ra2to3.complete_ra3 distinctData_check CgCertificateBridge.cg_neg_two hrh hda hdh hregime hd4a hd4h hgate hp0 hp1 hp23 hlo hhi hcnt hm1 hm2
  · exact CgCompleteFast.cg_le_cond_of_key_compact CgCompleteFastGm2Ra4to5.complete_ra4 distinctData_check CgCertificateBridge.cg_neg_two hrh hda hdh hregime hd4a hd4h hgate hp0 hp1 hp23 hlo hhi hcnt hm1 hm2
  · exact CgCompleteFast.cg_le_cond_of_key_compact CgCompleteFastGm2Ra4to5.complete_ra5 distinctData_check CgCertificateBridge.cg_neg_two hrh hda hdh hregime hd4a hd4h hgate hp0 hp1 hp23 hlo hhi hcnt hm1 hm2
  · exact CgCompleteFast.cg_le_cond_of_key_compact CgCompleteFastGm2Ra6to7.complete_ra6 distinctData_check CgCertificateBridge.cg_neg_two hrh hda hdh hregime hd4a hd4h hgate hp0 hp1 hp23 hlo hhi hcnt hm1 hm2
  · exact CgCompleteFast.cg_le_cond_of_key_compact CgCompleteFastGm2Ra6to7.complete_ra7 distinctData_check CgCertificateBridge.cg_neg_two hrh hda hdh hregime hd4a hd4h hgate hp0 hp1 hp23 hlo hhi hcnt hm1 hm2
  · exact CgCompleteFast.cg_le_cond_of_key_compact CgCompleteFastGm2Ra8to9.complete_ra8 distinctData_check CgCertificateBridge.cg_neg_two hrh hda hdh hregime hd4a hd4h hgate hp0 hp1 hp23 hlo hhi hcnt hm1 hm2
  · exact CgCompleteFast.cg_le_cond_of_key_compact CgCompleteFastGm2Ra8to9.complete_ra9 distinctData_check CgCertificateBridge.cg_neg_two hrh hda hdh hregime hd4a hd4h hgate hp0 hp1 hp23 hlo hhi hcnt hm1 hm2
  · exact CgCompleteFast.cg_le_cond_of_key_compact CgCompleteFastGm2Ra10to11.complete_ra10 distinctData_check CgCertificateBridge.cg_neg_two hrh hda hdh hregime hd4a hd4h hgate hp0 hp1 hp23 hlo hhi hcnt hm1 hm2
  · exact CgCompleteFast.cg_le_cond_of_key_compact CgCompleteFastGm2Ra10to11.complete_ra11 distinctData_check CgCertificateBridge.cg_neg_two hrh hda hdh hregime hd4a hd4h hgate hp0 hp1 hp23 hlo hhi hcnt hm1 hm2
  · exact CgCompleteFast.cg_le_cond_of_key_compact CgCompleteFastGm2Ra12to13.complete_ra12 distinctData_check CgCertificateBridge.cg_neg_two hrh hda hdh hregime hd4a hd4h hgate hp0 hp1 hp23 hlo hhi hcnt hm1 hm2
  · exact CgCompleteFast.cg_le_cond_of_key_compact CgCompleteFastGm2Ra12to13.complete_ra13 distinctData_check CgCertificateBridge.cg_neg_two hrh hda hdh hregime hd4a hd4h hgate hp0 hp1 hp23 hlo hhi hcnt hm1 hm2
  · exact CgCompleteFast.cg_le_cond_of_key_compact CgCompleteFastGm2Ra14to15.complete_ra14 distinctData_check CgCertificateBridge.cg_neg_two hrh hda hdh hregime hd4a hd4h hgate hp0 hp1 hp23 hlo hhi hcnt hm1 hm2
  · exact CgCompleteFast.cg_le_cond_of_key_compact CgCompleteFastGm2Ra14to15.complete_ra15 distinctData_check CgCertificateBridge.cg_neg_two hrh hda hdh hregime hd4a hd4h hgate hp0 hp1 hp23 hlo hhi hcnt hm1 hm2

theorem cg_le_cond_of_key_ray {ra rh da dh sa sh d4a d4h : ℕ} {p m : ℝ}
    (hra : ra < 16)
    (hrh : rh < 16) (hda : da ∈ [1, 3, 5, 7]) (hdh : dh ∈ [1, 3, 5, 7])
    (hregime : (sa, sh, [some (3 : ℤ), none]) ∈
      [(2, 2, [some (2 : ℤ), some 3]), (2, 3, [some (2 : ℤ), some 3]),
       (3, 2, [some (3 : ℤ), none]), (3, 3, [some (3 : ℤ), none])])
    (hd4a : d4a ∈ [2, 3]) (hd4h : d4h ∈ [2, 3])
    (hgate : ¬ (((-2) : ℤ) = 1 ∧ 2 < vOf ra rh))
    (hp0 : 0 < p) (hp1 : p < 1) (hp23 : p < 2 / 3)
    (hlo : (787975308 : ℝ) ≤ 1248911316 * p)
    (hhi : 1248911316 * p ≤ 787975308 + 1)
    (hcnt : ∃ k ≤ 4, ∃ oa ≤ 4,
      0 < keyCntOf (-2) (keyPaths (-2) ra rh da dh) sa sh d4a d4h false k oa)
    (hm1 : 3 + p ≤ m) :
    CgCertificateBridge.cg (-2) ≤ CgMobius.cond
      (CgEnumeration.mass
        (keyCntOf (-2) (keyPaths (-2) ra rh da dh) sa sh d4a d4h true) p)
      (CgEnumeration.moment
        (keyCntOf (-2) (keyPaths (-2) ra rh da dh) sa sh d4a d4h true) p)
      (CgEnumeration.mass
        (keyCntOf (-2) (keyPaths (-2) ra rh da dh) sa sh d4a d4h false) p)
      (CgEnumeration.moment
        (keyCntOf (-2) (keyPaths (-2) ra rh da dh) sa sh d4a d4h false) p)
      m := by
  have hra0 : 0 ≤ ra := Nat.zero_le ra
  interval_cases ra
  · exact CgCompleteFast.cg_le_cond_of_key_ray CgCompleteFastGm2Ra0to1.complete_ra0 distinctData_check CgCertificateBridge.cg_neg_two hrh hda hdh hregime hd4a hd4h hgate hp0 hp1 hp23 hlo hhi hcnt hm1
  · exact CgCompleteFast.cg_le_cond_of_key_ray CgCompleteFastGm2Ra0to1.complete_ra1 distinctData_check CgCertificateBridge.cg_neg_two hrh hda hdh hregime hd4a hd4h hgate hp0 hp1 hp23 hlo hhi hcnt hm1
  · exact CgCompleteFast.cg_le_cond_of_key_ray CgCompleteFastGm2Ra2to3.complete_ra2 distinctData_check CgCertificateBridge.cg_neg_two hrh hda hdh hregime hd4a hd4h hgate hp0 hp1 hp23 hlo hhi hcnt hm1
  · exact CgCompleteFast.cg_le_cond_of_key_ray CgCompleteFastGm2Ra2to3.complete_ra3 distinctData_check CgCertificateBridge.cg_neg_two hrh hda hdh hregime hd4a hd4h hgate hp0 hp1 hp23 hlo hhi hcnt hm1
  · exact CgCompleteFast.cg_le_cond_of_key_ray CgCompleteFastGm2Ra4to5.complete_ra4 distinctData_check CgCertificateBridge.cg_neg_two hrh hda hdh hregime hd4a hd4h hgate hp0 hp1 hp23 hlo hhi hcnt hm1
  · exact CgCompleteFast.cg_le_cond_of_key_ray CgCompleteFastGm2Ra4to5.complete_ra5 distinctData_check CgCertificateBridge.cg_neg_two hrh hda hdh hregime hd4a hd4h hgate hp0 hp1 hp23 hlo hhi hcnt hm1
  · exact CgCompleteFast.cg_le_cond_of_key_ray CgCompleteFastGm2Ra6to7.complete_ra6 distinctData_check CgCertificateBridge.cg_neg_two hrh hda hdh hregime hd4a hd4h hgate hp0 hp1 hp23 hlo hhi hcnt hm1
  · exact CgCompleteFast.cg_le_cond_of_key_ray CgCompleteFastGm2Ra6to7.complete_ra7 distinctData_check CgCertificateBridge.cg_neg_two hrh hda hdh hregime hd4a hd4h hgate hp0 hp1 hp23 hlo hhi hcnt hm1
  · exact CgCompleteFast.cg_le_cond_of_key_ray CgCompleteFastGm2Ra8to9.complete_ra8 distinctData_check CgCertificateBridge.cg_neg_two hrh hda hdh hregime hd4a hd4h hgate hp0 hp1 hp23 hlo hhi hcnt hm1
  · exact CgCompleteFast.cg_le_cond_of_key_ray CgCompleteFastGm2Ra8to9.complete_ra9 distinctData_check CgCertificateBridge.cg_neg_two hrh hda hdh hregime hd4a hd4h hgate hp0 hp1 hp23 hlo hhi hcnt hm1
  · exact CgCompleteFast.cg_le_cond_of_key_ray CgCompleteFastGm2Ra10to11.complete_ra10 distinctData_check CgCertificateBridge.cg_neg_two hrh hda hdh hregime hd4a hd4h hgate hp0 hp1 hp23 hlo hhi hcnt hm1
  · exact CgCompleteFast.cg_le_cond_of_key_ray CgCompleteFastGm2Ra10to11.complete_ra11 distinctData_check CgCertificateBridge.cg_neg_two hrh hda hdh hregime hd4a hd4h hgate hp0 hp1 hp23 hlo hhi hcnt hm1
  · exact CgCompleteFast.cg_le_cond_of_key_ray CgCompleteFastGm2Ra12to13.complete_ra12 distinctData_check CgCertificateBridge.cg_neg_two hrh hda hdh hregime hd4a hd4h hgate hp0 hp1 hp23 hlo hhi hcnt hm1
  · exact CgCompleteFast.cg_le_cond_of_key_ray CgCompleteFastGm2Ra12to13.complete_ra13 distinctData_check CgCertificateBridge.cg_neg_two hrh hda hdh hregime hd4a hd4h hgate hp0 hp1 hp23 hlo hhi hcnt hm1
  · exact CgCompleteFast.cg_le_cond_of_key_ray CgCompleteFastGm2Ra14to15.complete_ra14 distinctData_check CgCertificateBridge.cg_neg_two hrh hda hdh hregime hd4a hd4h hgate hp0 hp1 hp23 hlo hhi hcnt hm1
  · exact CgCompleteFast.cg_le_cond_of_key_ray CgCompleteFastGm2Ra14to15.complete_ra15 distinctData_check CgCertificateBridge.cg_neg_two hrh hda hdh hregime hd4a hd4h hgate hp0 hp1 hp23 hlo hhi hcnt hm1

end CgCompleteGm2Assembly
