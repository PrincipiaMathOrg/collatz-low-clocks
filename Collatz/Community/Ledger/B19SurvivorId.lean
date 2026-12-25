import Mathlib
import Collatz.Community.Ledger.B19FounderBridge
import Collatz.Community.Ledger.B19OccurrenceEval

set_option maxRecDepth 100000
set_option maxHeartbeats 6400000

/-!
# Joint B19 survivor identification (stage 10c, draft)
Do not submit until B19FounderBridge (stage9) and
B19OccurrenceEval (stage10b) land.
Occurrence classification (11 cases) + founder bridge
(ten non-survivors excluded) leaves only survivor 2526:
t = 1011 + 19683 s, parameter = 8 s, h = 12783 + 248832 s.
Not proved: survivor clocks/margins, SparsePrior
contradiction, exclusion, MarkedRows i=18.
-/

namespace CollatzConjecture.B19SurvivorId

open CollatzConjecture.B19OccurrenceForms (nonSurvivorFounders)

theorem survivor_of_mark {extra : ℕ → Prop} {t : ℕ}
    (mark : CollatzConjecture.Row314NestedSiblingRule.Mark
      extra (53767954 + 301989888 * t)) :
    ∃ h s, CollatzConjecture.Row314CommonRank.Guard h ∧
      CollatzConjecture.Row314NestedSiblingRule.Base extra h ∧
      h % 8 = 7 ∧ h = 12783 + 248832 * s ∧
      t = 1011 + 19683 * s ∧
      ∃ z, CollatzConjecture.Row314CompFiveLocate.pick (h / 8)
          = some z ∧ z.index = 2526 ∧ z.parameter = 8 * s ∧
        CollatzConjecture.Row314CompFiveGraph.Used
          z.index z.parameter (53767954 + 301989888 * t) ∧
        CollatzConjecture.Row314CompFiveData.header z.index
          = some z.claim ∧
        CollatzConjecture.ThreeHeightSixGateCertificates.value
          z.claim.form z.parameter = 82 + 288 * h := by
  obtain ⟨h, gd, res, phase, hnon, z, pick, used, header, value⟩ :=
    CollatzConjecture.B19FounderBridge.founder_not_nonSurvivor_of_mark
      mark
  have hi : z.index < 4865 :=
    CollatzConjecture.Row314CompFiveData.header_bound header
  obtain ⟨b, n, hcase, heq⟩ :=
    CollatzConjecture.B19OccurrenceEval.occurrence_cases hi used
  simp only [List.mem_cons, List.not_mem_nil, or_false,
    Prod.mk.injEq] at hcase
  rcases hcase with (⟨hi_eq, rfl, rfl⟩|⟨hi_eq, rfl, rfl⟩|⟨hi_eq, rfl, rfl⟩|⟨hi_eq, rfl, rfl⟩|⟨hi_eq, rfl, rfl⟩|⟨hi_eq, rfl, rfl⟩|⟨hi_eq, rfl, rfl⟩|⟨hi_eq, rfl, rfl⟩|⟨hi_eq, rfl, rfl⟩|⟨hi_eq, rfl, rfl⟩|⟨hi_eq, rfl, rfl⟩)
  · -- node 4683
    have key : 2048 * t = 4782969 * z.parameter + 700420 := by omega
    obtain ⟨s, hu, ht⟩ : ∃ s, z.parameter = 1244 + 2048 * s ∧
        t = 2905622 + 4782969 * s := by
      clear hnon gd res phase pick used header value hi hi_eq heq
      have keyZ : (2048 : ℤ) * t = 4782969 * z.parameter + 700420 := by
        exact_mod_cast key
      set sZ : ℤ := 1737 * (t : ℤ) - 4056649 * (z.parameter : ℤ) - 594058 with hsZ
      have huZ : (z.parameter : ℤ) = 1244 + 2048 * sZ := by
        rw [hsZ]
        linear_combination -1737 * keyZ
      have hsnn : 0 ≤ sZ := by omega
      refine ⟨sZ.toNat, ?_, ?_⟩
      · have hcast : (z.parameter : ℤ) = 1244 + 2048 * (sZ.toNat : ℤ) := by
          rw [Int.toNat_of_nonneg hsnn]; exact huZ
        exact_mod_cast hcast
      · have htZ : (t : ℤ) = 2905622 + 4782969 * sZ := by
          have hmul : (2048 : ℤ) * t = 2048 * (2905622 + 4782969 * sZ) := by
            rw [keyZ, huZ]; ring
          exact mul_left_cancel₀ (by norm_num : (2048 : ℤ) ≠ 0) hmul
        have hcast : (t : ℤ) = 2905622 + 4782969 * (sZ.toNat : ℤ) := by
          rw [Int.toNat_of_nonneg hsnn]; exact htZ
        exact_mod_cast hcast
    have hform : z.claim.form = ⟨11812402, 80621568⟩ := by
      have hmap : (CollatzConjecture.Row314CompFiveData.header
          4683).map
          CollatzConjecture.Row314EnvelopePaths.Claim.form =
          some ⟨11812402, 80621568⟩ := by decide
      have header' := header
      rw [hi_eq] at header'
      rw [header'] at hmap
      exact Option.some.inj hmap
    have hfounder : 82 + 288 * h = 100305042994 + 165112971264 * s := by
      rw [← value, hform, hu]
      unfold CollatzConjecture.ThreeHeightSixGateCertificates.value
      ring
    exact absurd (by exact_mod_cast hfounder.symm :
        ((100305042994 : ℤ) + 165112971264 * (s : ℤ)) =
          ((82 + 288 * h : ℕ) : ℤ))
      (hnon (100305042994, 165112971264) (by decide) (s : ℤ))
  · -- node 4575
    have key : 131072 * t = 43046721 * z.parameter + 3961484 := by omega
    obtain ⟨s, hu, ht⟩ : ∃ s, z.parameter = 66676 + 131072 * s ∧
        t = 21897790 + 43046721 * s := by
      clear hnon gd res phase pick used header value hi hi_eq heq
      have keyZ : (131072 : ℤ) * t = 43046721 * z.parameter + 3961484 := by
        exact_mod_cast key
      set sZ : ℤ := 112833 * (t : ℤ) - 37056661 * (z.parameter : ℤ) - 3410234 with hsZ
      have huZ : (z.parameter : ℤ) = 66676 + 131072 * sZ := by
        rw [hsZ]
        linear_combination -112833 * keyZ
      have hsnn : 0 ≤ sZ := by omega
      refine ⟨sZ.toNat, ?_, ?_⟩
      · have hcast : (z.parameter : ℤ) = 66676 + 131072 * (sZ.toNat : ℤ) := by
          rw [Int.toNat_of_nonneg hsnn]; exact huZ
        exact_mod_cast hcast
      · have htZ : (t : ℤ) = 21897790 + 43046721 * sZ := by
          have hmul : (131072 : ℤ) * t = 131072 * (21897790 + 43046721 * sZ) := by
            rw [keyZ, huZ]; ring
          exact mul_left_cancel₀ (by norm_num : (131072 : ℤ) ≠ 0) hmul
        have hcast : (t : ℤ) = 21897790 + 43046721 * (sZ.toNat : ℤ) := by
          rw [Int.toNat_of_nonneg hsnn]; exact htZ
        exact_mod_cast hcast
    have hform : z.claim.form = ⟨829234, 8957952⟩ := by
      have hmap : (CollatzConjecture.Row314CompFiveData.header
          4575).map
          CollatzConjecture.Row314EnvelopePaths.Claim.form =
          some ⟨829234, 8957952⟩ := by decide
      have header' := header
      rw [hi_eq] at header'
      rw [header'] at hmap
      exact Option.some.inj hmap
    have hfounder : 82 + 288 * h = 597281236786 + 1174136684544 * s := by
      rw [← value, hform, hu]
      unfold CollatzConjecture.ThreeHeightSixGateCertificates.value
      ring
    exact absurd (by exact_mod_cast hfounder.symm :
        ((597281236786 : ℤ) + 1174136684544 * (s : ℤ)) =
          ((82 + 288 * h : ℕ) : ℤ))
      (hnon (597281236786, 1174136684544) (by decide) (s : ℤ))
  · -- node 4319
    have key : 1024 * t = 729 * z.parameter + 372 := by omega
    obtain ⟨s, hu, ht⟩ : ∃ s, z.parameter = 876 + 1024 * s ∧
        t = 624 + 729 * s := by
      clear hnon gd res phase pick used header value hi hi_eq heq
      have keyZ : (1024 : ℤ) * t = 729 * z.parameter + 372 := by
        exact_mod_cast key
      set sZ : ℤ := 361 * (t : ℤ) - 257 * (z.parameter : ℤ) - 132 with hsZ
      have huZ : (z.parameter : ℤ) = 876 + 1024 * sZ := by
        rw [hsZ]
        linear_combination -361 * keyZ
      have hsnn : 0 ≤ sZ := by omega
      refine ⟨sZ.toNat, ?_, ?_⟩
      · have hcast : (z.parameter : ℤ) = 876 + 1024 * (sZ.toNat : ℤ) := by
          rw [Int.toNat_of_nonneg hsnn]; exact huZ
        exact_mod_cast hcast
      · have htZ : (t : ℤ) = 624 + 729 * sZ := by
          have hmul : (1024 : ℤ) * t = 1024 * (624 + 729 * sZ) := by
            rw [keyZ, huZ]; ring
          exact mul_left_cancel₀ (by norm_num : (1024 : ℤ) ≠ 0) hmul
        have hcast : (t : ℤ) = 624 + 729 * (sZ.toNat : ℤ) := by
          rw [Int.toNat_of_nonneg hsnn]; exact htZ
        exact_mod_cast hcast
    have hform : z.claim.form = ⟨4540978, 5971968⟩ := by
      have hmap : (CollatzConjecture.Row314CompFiveData.header
          4319).map
          CollatzConjecture.Row314EnvelopePaths.Claim.form =
          some ⟨4540978, 5971968⟩ := by decide
      have header' := header
      rw [hi_eq] at header'
      rw [header'] at hmap
      exact Option.some.inj hmap
    have hfounder : 82 + 288 * h = 5235984946 + 6115295232 * s := by
      rw [← value, hform, hu]
      unfold CollatzConjecture.ThreeHeightSixGateCertificates.value
      ring
    exact absurd (by exact_mod_cast hfounder.symm :
        ((5235984946 : ℤ) + 6115295232 * (s : ℤ)) =
          ((82 + 288 * h : ℕ) : ℤ))
      (hnon (5235984946, 6115295232) (by decide) (s : ℤ))
  · -- node 4244
    have key : 2048 * t = 2187 * z.parameter + 1698 := by omega
    obtain ⟨s, hu, ht⟩ : ∃ s, z.parameter = 474 + 2048 * s ∧
        t = 507 + 2187 * s := by
      clear hnon gd res phase pick used header value hi hi_eq heq
      have keyZ : (2048 : ℤ) * t = 2187 * z.parameter + 1698 := by
        exact_mod_cast key
      set sZ : ℤ := 1827 * (t : ℤ) - 1951 * (z.parameter : ℤ) - 1515 with hsZ
      have huZ : (z.parameter : ℤ) = 474 + 2048 * sZ := by
        rw [hsZ]
        linear_combination -1827 * keyZ
      have hsnn : 0 ≤ sZ := by omega
      refine ⟨sZ.toNat, ?_, ?_⟩
      · have hcast : (z.parameter : ℤ) = 474 + 2048 * (sZ.toNat : ℤ) := by
          rw [Int.toNat_of_nonneg hsnn]; exact huZ
        exact_mod_cast hcast
      · have htZ : (t : ℤ) = 507 + 2187 * sZ := by
          have hmul : (2048 : ℤ) * t = 2048 * (507 + 2187 * sZ) := by
            rw [keyZ, huZ]; ring
          exact mul_left_cancel₀ (by norm_num : (2048 : ℤ) ≠ 0) hmul
        have hcast : (t : ℤ) = 507 + 2187 * (sZ.toNat : ℤ) := by
          rw [Int.toNat_of_nonneg hsnn]; exact htZ
        exact_mod_cast hcast
    have hform : z.claim.form = ⟨8448562, 8957952⟩ := by
      have hmap : (CollatzConjecture.Row314CompFiveData.header
          4244).map
          CollatzConjecture.Row314EnvelopePaths.Claim.form =
          some ⟨8448562, 8957952⟩ := by decide
      have header' := header
      rw [hi_eq] at header'
      rw [header'] at hmap
      exact Option.some.inj hmap
    have hfounder : 82 + 288 * h = 4254517810 + 18345885696 * s := by
      rw [← value, hform, hu]
      unfold CollatzConjecture.ThreeHeightSixGateCertificates.value
      ring
    exact absurd (by exact_mod_cast hfounder.symm :
        ((4254517810 : ℤ) + 18345885696 * (s : ℤ)) =
          ((82 + 288 * h : ℕ) : ℤ))
      (hnon (4254517810, 18345885696) (by decide) (s : ℤ))
  · -- node 4041
    have key : 131072 * t = 387420489 * z.parameter + 141427556 := by omega
    obtain ⟨s, hu, ht⟩ : ∃ s, z.parameter = 127932 + 131072 * s ∧
        t = 378140407 + 387420489 * s := by
      clear hnon gd res phase pick used header value hi hi_eq heq
      have keyZ : (131072 : ℤ) * t = 387420489 * z.parameter + 141427556 := by
        exact_mod_cast key
      set sZ : ℤ := 12537 * (t : ℤ) - 37056661 * (z.parameter : ℤ) - 13527507 with hsZ
      have huZ : (z.parameter : ℤ) = 127932 + 131072 * sZ := by
        rw [hsZ]
        linear_combination -12537 * keyZ
      have hsnn : 0 ≤ sZ := by omega
      refine ⟨sZ.toNat, ?_, ?_⟩
      · have hcast : (z.parameter : ℤ) = 127932 + 131072 * (sZ.toNat : ℤ) := by
          rw [Int.toNat_of_nonneg hsnn]; exact huZ
        exact_mod_cast hcast
      · have htZ : (t : ℤ) = 378140407 + 387420489 * sZ := by
          have hmul : (131072 : ℤ) * t = 131072 * (378140407 + 387420489 * sZ) := by
            rw [keyZ, huZ]; ring
          exact mul_left_cancel₀ (by norm_num : (131072 : ℤ) ≠ 0) hmul
        have hcast : (t : ℤ) = 378140407 + 387420489 * (sZ.toNat : ℤ) := by
          rw [Int.toNat_of_nonneg hsnn]; exact htZ
        exact_mod_cast hcast
    have hform : z.claim.form = ⟨29435698, 80621568⟩ := by
      have hmap : (CollatzConjecture.Row314CompFiveData.header
          4041).map
          CollatzConjecture.Row314EnvelopePaths.Claim.form =
          some ⟨29435698, 80621568⟩ := by decide
      have header' := header
      rw [hi_eq] at header'
      rw [header'] at hmap
      exact Option.some.inj hmap
    have hfounder : 82 + 288 * h = 10314107873074 + 10567230160896 * s := by
      rw [← value, hform, hu]
      unfold CollatzConjecture.ThreeHeightSixGateCertificates.value
      ring
    exact absurd (by exact_mod_cast hfounder.symm :
        ((10314107873074 : ℤ) + 10567230160896 * (s : ℤ)) =
          ((82 + 288 * h : ℕ) : ℤ))
      (hnon (10314107873074, 10567230160896) (by decide) (s : ℤ))
  · -- node 3207
    have key : 131072 * t + 14310 = 59049 * z.parameter := by omega
    obtain ⟨s, hu, ht⟩ : ∃ s, z.parameter = 30326 + 131072 * s ∧
        t = 13662 + 59049 * s := by
      clear hnon gd res phase pick used header value hi hi_eq heq
      have keyZ : (131072 : ℤ) * t = 59049 * z.parameter + (-14310) := by
        have h := key; omega
      set sZ : ℤ := 73113 * (t : ℤ) - 32938 * (z.parameter : ℤ) - (-7982) with hsZ
      have huZ : (z.parameter : ℤ) = 30326 + 131072 * sZ := by
        rw [hsZ]
        linear_combination -73113 * keyZ
      have hsnn : 0 ≤ sZ := by omega
      refine ⟨sZ.toNat, ?_, ?_⟩
      · have hcast : (z.parameter : ℤ) = 30326 + 131072 * (sZ.toNat : ℤ) := by
          rw [Int.toNat_of_nonneg hsnn]; exact huZ
        exact_mod_cast hcast
      · have htZ : (t : ℤ) = 13662 + 59049 * sZ := by
          have hmul : (131072 : ℤ) * t = 131072 * (13662 + 59049 * sZ) := by
            linear_combination keyZ + 59049 * huZ
          exact mul_left_cancel₀ (by norm_num : (131072 : ℤ) ≠ 0) hmul
        have hcast : (t : ℤ) = 13662 + 59049 * (sZ.toNat : ℤ) := by
          rw [Int.toNat_of_nonneg hsnn]; exact htZ
        exact_mod_cast hcast
    have hform : z.claim.form = ⟨24649138, 161243136⟩ := by
      have hmap : (CollatzConjecture.Row314CompFiveData.header
          3207).map
          CollatzConjecture.Row314EnvelopePaths.Claim.form =
          some ⟨24649138, 161243136⟩ := by decide
      have header' := header
      rw [hi_eq] at header'
      rw [header'] at hmap
      exact Option.some.inj hmap
    have hfounder : 82 + 288 * h = 4889883991474 + 21134460321792 * s := by
      rw [← value, hform, hu]
      unfold CollatzConjecture.ThreeHeightSixGateCertificates.value
      ring
    exact absurd (by exact_mod_cast hfounder.symm :
        ((4889883991474 : ℤ) + 21134460321792 * (s : ℤ)) =
          ((82 + 288 * h : ℕ) : ℤ))
      (hnon (4889883991474, 21134460321792) (by decide) (s : ℤ))
  · -- node 2526
    have key : 8 * t = 19683 * z.parameter + 8088 := by omega
    obtain ⟨s, hu, ht⟩ : ∃ s, z.parameter = 0 + 8 * s ∧
        t = 1011 + 19683 * s := by
      clear hnon gd res phase pick used header value hi hi_eq heq
      have keyZ : (8 : ℤ) * t = 19683 * z.parameter + 8088 := by
        exact_mod_cast key
      set sZ : ℤ := 3 * (t : ℤ) - 7381 * (z.parameter : ℤ) - 3033 with hsZ
      have huZ : (z.parameter : ℤ) = 0 + 8 * sZ := by
        rw [hsZ]
        linear_combination -3 * keyZ
      have hsnn : 0 ≤ sZ := by omega
      refine ⟨sZ.toNat, ?_, ?_⟩
      · have hcast : (z.parameter : ℤ) = 0 + 8 * (sZ.toNat : ℤ) := by
          rw [Int.toNat_of_nonneg hsnn]; exact huZ
        exact_mod_cast hcast
      · have htZ : (t : ℤ) = 1011 + 19683 * sZ := by
          have hmul : (8 : ℤ) * t = 8 * (1011 + 19683 * sZ) := by
            rw [keyZ, huZ]; ring
          exact mul_left_cancel₀ (by norm_num : (8 : ℤ) ≠ 0) hmul
        have hcast : (t : ℤ) = 1011 + 19683 * (sZ.toNat : ℤ) := by
          rw [Int.toNat_of_nonneg hsnn]; exact htZ
        exact_mod_cast hcast
    have hform : z.claim.form = ⟨3681586, 8957952⟩ := by
      have hmap : (CollatzConjecture.Row314CompFiveData.header
          2526).map
          CollatzConjecture.Row314EnvelopePaths.Claim.form =
          some ⟨3681586, 8957952⟩ := by decide
      have header' := header
      rw [hi_eq] at header'
      rw [header'] at hmap
      exact Option.some.inj hmap
    have hfounder : 82 + 288 * h = 3681586 + 71663616 * s := by
      rw [← value, hform, hu]
      unfold CollatzConjecture.ThreeHeightSixGateCertificates.value
      ring
    have hu' : z.parameter = 8 * s := by omega
    refine ⟨h, s, gd, res, phase, by omega, ht, z, pick, hi_eq,
      hu', used, header, value⟩
  · -- node 1495
    have key : 2048 * t = 6561 * z.parameter + 4605 := by omega
    obtain ⟨s, hu, ht⟩ : ∃ s, z.parameter = 1315 + 2048 * s ∧
        t = 4215 + 6561 * s := by
      clear hnon gd res phase pick used header value hi hi_eq heq
      have keyZ : (2048 : ℤ) * t = 6561 * z.parameter + 4605 := by
        exact_mod_cast key
      set sZ : ℤ := 609 * (t : ℤ) - 1951 * (z.parameter : ℤ) - 1370 with hsZ
      have huZ : (z.parameter : ℤ) = 1315 + 2048 * sZ := by
        rw [hsZ]
        linear_combination -609 * keyZ
      have hsnn : 0 ≤ sZ := by omega
      refine ⟨sZ.toNat, ?_, ?_⟩
      · have hcast : (z.parameter : ℤ) = 1315 + 2048 * (sZ.toNat : ℤ) := by
          rw [Int.toNat_of_nonneg hsnn]; exact huZ
        exact_mod_cast hcast
      · have htZ : (t : ℤ) = 4215 + 6561 * sZ := by
          have hmul : (2048 : ℤ) * t = 2048 * (4215 + 6561 * sZ) := by
            rw [keyZ, huZ]; ring
          exact mul_left_cancel₀ (by norm_num : (2048 : ℤ) ≠ 0) hmul
        have hcast : (t : ℤ) = 4215 + 6561 * (sZ.toNat : ℤ) := by
          rw [Int.toNat_of_nonneg hsnn]; exact htZ
        exact_mod_cast hcast
    have hform : z.claim.form = ⟨20355634, 26873856⟩ := by
      have hmap : (CollatzConjecture.Row314CompFiveData.header
          1495).map
          CollatzConjecture.Row314EnvelopePaths.Claim.form =
          some ⟨20355634, 26873856⟩ := by decide
      have header' := header
      rw [hi_eq] at header'
      rw [header'] at hmap
      exact Option.some.inj hmap
    have hfounder : 82 + 288 * h = 35359476274 + 55037657088 * s := by
      rw [← value, hform, hu]
      unfold CollatzConjecture.ThreeHeightSixGateCertificates.value
      ring
    exact absurd (by exact_mod_cast hfounder.symm :
        ((35359476274 : ℤ) + 55037657088 * (s : ℤ)) =
          ((82 + 288 * h : ℕ) : ℤ))
      (hnon (35359476274, 55037657088) (by decide) (s : ℤ))
  · -- node 1050
    have key : 16384 * t = 59049 * z.parameter + 11662 := by omega
    obtain ⟨s, hu, ht⟩ : ∃ s, z.parameter = 12322 + 16384 * s ∧
        t = 44410 + 59049 * s := by
      clear hnon gd res phase pick used header value hi hi_eq heq
      have keyZ : (16384 : ℤ) * t = 59049 * z.parameter + 11662 := by
        exact_mod_cast key
      set sZ : ℤ := 7577 * (t : ℤ) - 27308 * (z.parameter : ℤ) - 5394 with hsZ
      have huZ : (z.parameter : ℤ) = 12322 + 16384 * sZ := by
        rw [hsZ]
        linear_combination -7577 * keyZ
      have hsnn : 0 ≤ sZ := by omega
      refine ⟨sZ.toNat, ?_, ?_⟩
      · have hcast : (z.parameter : ℤ) = 12322 + 16384 * (sZ.toNat : ℤ) := by
          rw [Int.toNat_of_nonneg hsnn]; exact huZ
        exact_mod_cast hcast
      · have htZ : (t : ℤ) = 44410 + 59049 * sZ := by
          have hmul : (16384 : ℤ) * t = 16384 * (44410 + 59049 * sZ) := by
            rw [keyZ, huZ]; ring
          exact mul_left_cancel₀ (by norm_num : (16384 : ℤ) ≠ 0) hmul
        have hcast : (t : ℤ) = 44410 + 59049 * (sZ.toNat : ℤ) := by
          rw [Int.toNat_of_nonneg hsnn]; exact htZ
        exact_mod_cast hcast
    have hform : z.claim.form = ⟨3317554, 13436928⟩ := by
      have hmap : (CollatzConjecture.Row314CompFiveData.header
          1050).map
          CollatzConjecture.Row314EnvelopePaths.Claim.form =
          some ⟨3317554, 13436928⟩ := by decide
      have header' := header
      rw [hi_eq] at header'
      rw [header'] at hmap
      exact Option.some.inj hmap
    have hfounder : 82 + 288 * h = 165573144370 + 220150628352 * s := by
      rw [← value, hform, hu]
      unfold CollatzConjecture.ThreeHeightSixGateCertificates.value
      ring
    exact absurd (by exact_mod_cast hfounder.symm :
        ((165573144370 : ℤ) + 220150628352 * (s : ℤ)) =
          ((82 + 288 * h : ℕ) : ℤ))
      (hnon (165573144370, 220150628352) (by decide) (s : ℤ))
  · -- node 837
    have key : 32768 * t = 14348907 * z.parameter + 7603445 := by omega
    obtain ⟨s, hu, ht⟩ : ∃ s, z.parameter = 481 + 32768 * s ∧
        t = 210859 + 14348907 * s := by
      clear hnon gd res phase pick used header value hi hi_eq heq
      have keyZ : (32768 : ℤ) * t = 14348907 * z.parameter + 7603445 := by
        exact_mod_cast key
      set sZ : ℤ := 10819 * (t : ℤ) - 4737574 * (z.parameter : ℤ) - 2510427 with hsZ
      have huZ : (z.parameter : ℤ) = 481 + 32768 * sZ := by
        rw [hsZ]
        linear_combination -10819 * keyZ
      have hsnn : 0 ≤ sZ := by omega
      refine ⟨sZ.toNat, ?_, ?_⟩
      · have hcast : (z.parameter : ℤ) = 481 + 32768 * (sZ.toNat : ℤ) := by
          rw [Int.toNat_of_nonneg hsnn]; exact huZ
        exact_mod_cast hcast
      · have htZ : (t : ℤ) = 210859 + 14348907 * sZ := by
          have hmul : (32768 : ℤ) * t = 32768 * (210859 + 14348907 * sZ) := by
            rw [keyZ, huZ]; ring
          exact mul_left_cancel₀ (by norm_num : (32768 : ℤ) ≠ 0) hmul
        have hcast : (t : ℤ) = 210859 + 14348907 * (sZ.toNat : ℤ) := by
          rw [Int.toNat_of_nonneg hsnn]; exact htZ
        exact_mod_cast hcast
    have hform : z.claim.form = ⟨2375218, 4478976⟩ := by
      have hmap : (CollatzConjecture.Row314CompFiveData.header
          837).map
          CollatzConjecture.Row314EnvelopePaths.Claim.form =
          some ⟨2375218, 4478976⟩ := by decide
      have header' := header
      rw [hi_eq] at header'
      rw [header'] at hmap
      exact Option.some.inj hmap
    have hfounder : 82 + 288 * h = 2156762674 + 146767085568 * s := by
      rw [← value, hform, hu]
      unfold CollatzConjecture.ThreeHeightSixGateCertificates.value
      ring
    exact absurd (by exact_mod_cast hfounder.symm :
        ((2156762674 : ℤ) + 146767085568 * (s : ℤ)) =
          ((82 + 288 * h : ℕ) : ℤ))
      (hnon (2156762674, 146767085568) (by decide) (s : ℤ))
  · -- node 143
    have key : 4096 * t = 59049 * z.parameter + 57083 := by omega
    obtain ⟨s, hu, ht⟩ : ∃ s, z.parameter = 3325 + 4096 * s ∧
        t = 47948 + 59049 * s := by
      clear hnon gd res phase pick used header value hi hi_eq heq
      have keyZ : (4096 : ℤ) * t = 59049 * z.parameter + 57083 := by
        exact_mod_cast key
      set sZ : ℤ := 3481 * (t : ℤ) - 50183 * (z.parameter : ℤ) - 48513 with hsZ
      have huZ : (z.parameter : ℤ) = 3325 + 4096 * sZ := by
        rw [hsZ]
        linear_combination -3481 * keyZ
      have hsnn : 0 ≤ sZ := by omega
      refine ⟨sZ.toNat, ?_, ?_⟩
      · have hcast : (z.parameter : ℤ) = 3325 + 4096 * (sZ.toNat : ℤ) := by
          rw [Int.toNat_of_nonneg hsnn]; exact huZ
        exact_mod_cast hcast
      · have htZ : (t : ℤ) = 47948 + 59049 * sZ := by
          have hmul : (4096 : ℤ) * t = 4096 * (47948 + 59049 * sZ) := by
            rw [keyZ, huZ]; ring
          exact mul_left_cancel₀ (by norm_num : (4096 : ℤ) ≠ 0) hmul
        have hcast : (t : ℤ) = 47948 + 59049 * (sZ.toNat : ℤ) := by
          rw [Int.toNat_of_nonneg hsnn]; exact htZ
        exact_mod_cast hcast
    have hform : z.claim.form = ⟨548146, 559872⟩ := by
      have hmap : (CollatzConjecture.Row314CompFiveData.header
          143).map
          CollatzConjecture.Row314EnvelopePaths.Claim.form =
          some ⟨548146, 559872⟩ := by decide
      have header' := header
      rw [hi_eq] at header'
      rw [header'] at hmap
      exact Option.some.inj hmap
    have hfounder : 82 + 288 * h = 1862122546 + 2293235712 * s := by
      rw [← value, hform, hu]
      unfold CollatzConjecture.ThreeHeightSixGateCertificates.value
      ring
    exact absurd (by exact_mod_cast hfounder.symm :
        ((1862122546 : ℤ) + 2293235712 * (s : ℤ)) =
          ((82 + 288 * h : ℕ) : ℤ))
      (hnon (1862122546, 2293235712) (by decide) (s : ℤ))

#print axioms survivor_of_mark

end CollatzConjecture.B19SurvivorId
