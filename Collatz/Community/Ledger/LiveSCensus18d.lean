import Collatz.Community.Ledger.LiveSCensus18
import Collatz.Community.Ledger.LiveSCensus18b
import Collatz.Community.Ledger.LiveSCensus18c

/-! Chunk certificates for `LiveSCensus18` (see that file). -/

namespace CollatzConjecture.LiveSCensus18

open TrancheCount

set_option maxHeartbeats 0 in
theorem c14_196608 : countK 262144 liveB 14 196608 = 1996 := by decide +kernel

set_option maxHeartbeats 0 in
theorem c14_212992 : countK 262144 liveB 14 212992 = 2009 := by decide +kernel

set_option maxHeartbeats 0 in
theorem c14_229376 : countK 262144 liveB 14 229376 = 1959 := by decide +kernel

set_option maxHeartbeats 0 in
theorem c14_245760 : countK 262144 liveB 14 245760 = 1974 := by decide +kernel

theorem c15_0 : countK 262144 liveB 15 0 = 5921 := by
  rw [show (15:ℕ) = 14 + 1 from rfl, cs, show (0:ℕ) + 2 ^ 14 = 16384 from by norm_num, c14_0, c14_16384]

theorem c15_32768 : countK 262144 liveB 15 32768 = 5054 := by
  rw [show (15:ℕ) = 14 + 1 from rfl, cs, show (32768:ℕ) + 2 ^ 14 = 49152 from by norm_num, c14_32768, c14_49152]

theorem c15_65536 : countK 262144 liveB 15 65536 = 4728 := by
  rw [show (15:ℕ) = 14 + 1 from rfl, cs, show (65536:ℕ) + 2 ^ 14 = 81920 from by norm_num, c14_65536, c14_81920]

theorem c15_98304 : countK 262144 liveB 15 98304 = 4362 := by
  rw [show (15:ℕ) = 14 + 1 from rfl, cs, show (98304:ℕ) + 2 ^ 14 = 114688 from by norm_num, c14_98304, c14_114688]

theorem c15_131072 : countK 262144 liveB 15 131072 = 3996 := by
  rw [show (15:ℕ) = 14 + 1 from rfl, cs, show (131072:ℕ) + 2 ^ 14 = 147456 from by norm_num, c14_131072, c14_147456]

theorem c15_163840 : countK 262144 liveB 15 163840 = 3953 := by
  rw [show (15:ℕ) = 14 + 1 from rfl, cs, show (163840:ℕ) + 2 ^ 14 = 180224 from by norm_num, c14_163840, c14_180224]

theorem c15_196608 : countK 262144 liveB 15 196608 = 4005 := by
  rw [show (15:ℕ) = 14 + 1 from rfl, cs, show (196608:ℕ) + 2 ^ 14 = 212992 from by norm_num, c14_196608, c14_212992]

theorem c15_229376 : countK 262144 liveB 15 229376 = 3933 := by
  rw [show (15:ℕ) = 14 + 1 from rfl, cs, show (229376:ℕ) + 2 ^ 14 = 245760 from by norm_num, c14_229376, c14_245760]

theorem c16_0 : countK 262144 liveB 16 0 = 10975 := by
  rw [show (16:ℕ) = 15 + 1 from rfl, cs, show (0:ℕ) + 2 ^ 15 = 32768 from by norm_num, c15_0, c15_32768]

theorem c16_65536 : countK 262144 liveB 16 65536 = 9090 := by
  rw [show (16:ℕ) = 15 + 1 from rfl, cs, show (65536:ℕ) + 2 ^ 15 = 98304 from by norm_num, c15_65536, c15_98304]

theorem c16_131072 : countK 262144 liveB 16 131072 = 7949 := by
  rw [show (16:ℕ) = 15 + 1 from rfl, cs, show (131072:ℕ) + 2 ^ 15 = 163840 from by norm_num, c15_131072, c15_163840]

theorem c16_196608 : countK 262144 liveB 16 196608 = 7938 := by
  rw [show (16:ℕ) = 15 + 1 from rfl, cs, show (196608:ℕ) + 2 ^ 15 = 229376 from by norm_num, c15_196608, c15_229376]

theorem c17_0 : countK 262144 liveB 17 0 = 20065 := by
  rw [show (17:ℕ) = 16 + 1 from rfl, cs, show (0:ℕ) + 2 ^ 16 = 65536 from by norm_num, c16_0, c16_65536]

theorem c17_131072 : countK 262144 liveB 17 131072 = 15887 := by
  rw [show (17:ℕ) = 16 + 1 from rfl, cs, show (131072:ℕ) + 2 ^ 16 = 196608 from by norm_num, c16_131072, c16_196608]

theorem c18_0 : countK 262144 liveB 18 0 = 35952 := by
  rw [show (18:ℕ) = 17 + 1 from rfl, cs, show (0:ℕ) + 2 ^ 17 = 131072 from by norm_num, c17_0, c17_131072]

theorem census_liveB : ((List.range 262144).filter liveB).length = 35952 := by
  have h := countK_eq_filter_range 262144 liveB 18 0
  simp only [Nat.zero_add] at h
  rw [c18_0, filter_range_guard _ (by norm_num : 262144 ≤ 2 ^ 18)] at h
  exact h.symm

/-- The census: `#{a < 262144 | LiveS a} = 35952`. -/
theorem census : ((List.range 262144).filter (fun a => decide (LiveS a))).length = 35952 := by
  have e : (List.range 262144).filter (fun a => decide (LiveS a))
      = (List.range 262144).filter liveB :=
    List.filter_congr (fun a _ =>
      Bool.eq_iff_iff.mpr (by rw [decide_eq_true_eq]; exact (liveB_iff a).symm))
  rw [e]
  exact census_liveB


end CollatzConjecture.LiveSCensus18
