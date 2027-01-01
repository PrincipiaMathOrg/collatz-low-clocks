import Mathlib
import Collatz.Community.Ledger.LookaheadShardCheck
import Collatz.Community.Ledger.LookaheadShard0
import Collatz.Community.Ledger.LookaheadShard1
import Collatz.Community.Ledger.LookaheadShard2
import Collatz.Community.Ledger.LookaheadShard3
import Collatz.Community.Ledger.LookaheadShard4
import Collatz.Community.Ledger.LookaheadShard5
import Collatz.Community.Ledger.LookaheadShard6
import Collatz.Community.Ledger.LookaheadShard7
import Collatz.Community.Ledger.LookaheadShard8
import Collatz.Community.Ledger.LookaheadShard9
import Collatz.Community.Ledger.LookaheadShard10
import Collatz.Community.Ledger.LookaheadShard11
import Collatz.Community.Ledger.LookaheadShard12
import Collatz.Community.Ledger.LookaheadShard13
import Collatz.Community.Ledger.LookaheadShard14
import Collatz.Community.Ledger.LookaheadShard15
import Collatz.Community.Ledger.LookaheadShard16
import Collatz.Community.Ledger.LookaheadShard17
import Collatz.Community.Ledger.LookaheadShard18
import Collatz.Community.Ledger.LookaheadShard19
import Collatz.Community.Ledger.LookaheadShard20
import Collatz.Community.Ledger.LookaheadShard21
import Collatz.Community.Ledger.LookaheadShard22
import Collatz.Community.Ledger.LookaheadShard23
import Collatz.Community.Ledger.LookaheadShard24
import Collatz.Community.Ledger.LookaheadShard25
import Collatz.Community.Ledger.LookaheadShard26
import Collatz.Community.Ledger.LookaheadShard27
import Collatz.Community.Ledger.LookaheadShard28
import Collatz.Community.Ledger.LookaheadShard29
import Collatz.Community.Ledger.LookaheadShard30
import Collatz.Community.Ledger.LookaheadShard31
import Collatz.Community.Ledger.LookaheadShard32
import Collatz.Community.Ledger.LookaheadShard33
import Collatz.Community.Ledger.LookaheadShard34
import Collatz.Community.Ledger.LookaheadShard35
import Collatz.Community.Ledger.LookaheadShard36
import Collatz.Community.Ledger.LookaheadShard37
import Collatz.Community.Ledger.LookaheadShard38
import Collatz.Community.Ledger.LookaheadShard39
import Collatz.Community.Ledger.LookaheadShard40
import Collatz.Community.Ledger.LookaheadShard41
import Collatz.Community.Ledger.LookaheadShard42
import Collatz.Community.Ledger.LookaheadShard43
import Collatz.Community.Ledger.LookaheadShard44
import Collatz.Community.Ledger.LookaheadShard45
import Collatz.Community.Ledger.LookaheadShard46
import Collatz.Community.Ledger.LookaheadShard47
import Collatz.Community.Ledger.LookaheadShard48
import Collatz.Community.Ledger.LookaheadShard49
import Collatz.Community.Ledger.LookaheadShard50
import Collatz.Community.Ledger.LookaheadShard51
import Collatz.Community.Ledger.LookaheadShard52
import Collatz.Community.Ledger.LookaheadShard53
import Collatz.Community.Ledger.LookaheadShard54
import Collatz.Community.Ledger.LookaheadShard55
import Collatz.Community.Ledger.LookaheadShard56
import Collatz.Community.Ledger.LookaheadShard57
import Collatz.Community.Ledger.LookaheadShard58
import Collatz.Community.Ledger.LookaheadShard59
import Collatz.Community.Ledger.LookaheadShard60
import Collatz.Community.Ledger.LookaheadShard61
import Collatz.Community.Ledger.LookaheadShard62
import Collatz.Community.Ledger.LookaheadShard63

/-! Stage2 assembly (lean-7be648d7972e): 64 shards of 8192
residues cover i < 524288; block19 for every odd m. -/

namespace CollatzConjecture.LookaheadBlock19

open CollatzConjecture.LookaheadShardCheck
open CollatzConjecture.LookaheadBlockBridge

theorem exists_mask_all (i : ℕ) (hi : i < 524288) :
    ∃ mask : ℕ, checkOne i mask = true := by
  have hcases : (0 ≤ i ∧ i < 8192) ∨ (8192 ≤ i ∧ i < 16384) ∨ (16384 ≤ i ∧ i < 24576) ∨ (24576 ≤ i ∧ i < 32768) ∨ (32768 ≤ i ∧ i < 40960) ∨ (40960 ≤ i ∧ i < 49152) ∨ (49152 ≤ i ∧ i < 57344) ∨ (57344 ≤ i ∧ i < 65536) ∨ (65536 ≤ i ∧ i < 73728) ∨ (73728 ≤ i ∧ i < 81920) ∨ (81920 ≤ i ∧ i < 90112) ∨ (90112 ≤ i ∧ i < 98304) ∨ (98304 ≤ i ∧ i < 106496) ∨ (106496 ≤ i ∧ i < 114688) ∨ (114688 ≤ i ∧ i < 122880) ∨ (122880 ≤ i ∧ i < 131072) ∨ (131072 ≤ i ∧ i < 139264) ∨ (139264 ≤ i ∧ i < 147456) ∨ (147456 ≤ i ∧ i < 155648) ∨ (155648 ≤ i ∧ i < 163840) ∨ (163840 ≤ i ∧ i < 172032) ∨ (172032 ≤ i ∧ i < 180224) ∨ (180224 ≤ i ∧ i < 188416) ∨ (188416 ≤ i ∧ i < 196608) ∨ (196608 ≤ i ∧ i < 204800) ∨ (204800 ≤ i ∧ i < 212992) ∨ (212992 ≤ i ∧ i < 221184) ∨ (221184 ≤ i ∧ i < 229376) ∨ (229376 ≤ i ∧ i < 237568) ∨ (237568 ≤ i ∧ i < 245760) ∨ (245760 ≤ i ∧ i < 253952) ∨ (253952 ≤ i ∧ i < 262144) ∨ (262144 ≤ i ∧ i < 270336) ∨ (270336 ≤ i ∧ i < 278528) ∨ (278528 ≤ i ∧ i < 286720) ∨ (286720 ≤ i ∧ i < 294912) ∨ (294912 ≤ i ∧ i < 303104) ∨ (303104 ≤ i ∧ i < 311296) ∨ (311296 ≤ i ∧ i < 319488) ∨ (319488 ≤ i ∧ i < 327680) ∨ (327680 ≤ i ∧ i < 335872) ∨ (335872 ≤ i ∧ i < 344064) ∨ (344064 ≤ i ∧ i < 352256) ∨ (352256 ≤ i ∧ i < 360448) ∨ (360448 ≤ i ∧ i < 368640) ∨ (368640 ≤ i ∧ i < 376832) ∨ (376832 ≤ i ∧ i < 385024) ∨ (385024 ≤ i ∧ i < 393216) ∨ (393216 ≤ i ∧ i < 401408) ∨ (401408 ≤ i ∧ i < 409600) ∨ (409600 ≤ i ∧ i < 417792) ∨ (417792 ≤ i ∧ i < 425984) ∨ (425984 ≤ i ∧ i < 434176) ∨ (434176 ≤ i ∧ i < 442368) ∨ (442368 ≤ i ∧ i < 450560) ∨ (450560 ≤ i ∧ i < 458752) ∨ (458752 ≤ i ∧ i < 466944) ∨ (466944 ≤ i ∧ i < 475136) ∨ (475136 ≤ i ∧ i < 483328) ∨ (483328 ≤ i ∧ i < 491520) ∨ (491520 ≤ i ∧ i < 499712) ∨ (499712 ≤ i ∧ i < 507904) ∨ (507904 ≤ i ∧ i < 516096) ∨ (516096 ≤ i ∧ i < 524288) := by omega
  rcases hcases with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩
  · exact exists_mask_of_checkRange LookaheadShard0.shard_check (by omega) (by rw [LookaheadShard0.masks_length]; omega)
  · exact exists_mask_of_checkRange LookaheadShard1.shard_check (by omega) (by rw [LookaheadShard1.masks_length]; omega)
  · exact exists_mask_of_checkRange LookaheadShard2.shard_check (by omega) (by rw [LookaheadShard2.masks_length]; omega)
  · exact exists_mask_of_checkRange LookaheadShard3.shard_check (by omega) (by rw [LookaheadShard3.masks_length]; omega)
  · exact exists_mask_of_checkRange LookaheadShard4.shard_check (by omega) (by rw [LookaheadShard4.masks_length]; omega)
  · exact exists_mask_of_checkRange LookaheadShard5.shard_check (by omega) (by rw [LookaheadShard5.masks_length]; omega)
  · exact exists_mask_of_checkRange LookaheadShard6.shard_check (by omega) (by rw [LookaheadShard6.masks_length]; omega)
  · exact exists_mask_of_checkRange LookaheadShard7.shard_check (by omega) (by rw [LookaheadShard7.masks_length]; omega)
  · exact exists_mask_of_checkRange LookaheadShard8.shard_check (by omega) (by rw [LookaheadShard8.masks_length]; omega)
  · exact exists_mask_of_checkRange LookaheadShard9.shard_check (by omega) (by rw [LookaheadShard9.masks_length]; omega)
  · exact exists_mask_of_checkRange LookaheadShard10.shard_check (by omega) (by rw [LookaheadShard10.masks_length]; omega)
  · exact exists_mask_of_checkRange LookaheadShard11.shard_check (by omega) (by rw [LookaheadShard11.masks_length]; omega)
  · exact exists_mask_of_checkRange LookaheadShard12.shard_check (by omega) (by rw [LookaheadShard12.masks_length]; omega)
  · exact exists_mask_of_checkRange LookaheadShard13.shard_check (by omega) (by rw [LookaheadShard13.masks_length]; omega)
  · exact exists_mask_of_checkRange LookaheadShard14.shard_check (by omega) (by rw [LookaheadShard14.masks_length]; omega)
  · exact exists_mask_of_checkRange LookaheadShard15.shard_check (by omega) (by rw [LookaheadShard15.masks_length]; omega)
  · exact exists_mask_of_checkRange LookaheadShard16.shard_check (by omega) (by rw [LookaheadShard16.masks_length]; omega)
  · exact exists_mask_of_checkRange LookaheadShard17.shard_check (by omega) (by rw [LookaheadShard17.masks_length]; omega)
  · exact exists_mask_of_checkRange LookaheadShard18.shard_check (by omega) (by rw [LookaheadShard18.masks_length]; omega)
  · exact exists_mask_of_checkRange LookaheadShard19.shard_check (by omega) (by rw [LookaheadShard19.masks_length]; omega)
  · exact exists_mask_of_checkRange LookaheadShard20.shard_check (by omega) (by rw [LookaheadShard20.masks_length]; omega)
  · exact exists_mask_of_checkRange LookaheadShard21.shard_check (by omega) (by rw [LookaheadShard21.masks_length]; omega)
  · exact exists_mask_of_checkRange LookaheadShard22.shard_check (by omega) (by rw [LookaheadShard22.masks_length]; omega)
  · exact exists_mask_of_checkRange LookaheadShard23.shard_check (by omega) (by rw [LookaheadShard23.masks_length]; omega)
  · exact exists_mask_of_checkRange LookaheadShard24.shard_check (by omega) (by rw [LookaheadShard24.masks_length]; omega)
  · exact exists_mask_of_checkRange LookaheadShard25.shard_check (by omega) (by rw [LookaheadShard25.masks_length]; omega)
  · exact exists_mask_of_checkRange LookaheadShard26.shard_check (by omega) (by rw [LookaheadShard26.masks_length]; omega)
  · exact exists_mask_of_checkRange LookaheadShard27.shard_check (by omega) (by rw [LookaheadShard27.masks_length]; omega)
  · exact exists_mask_of_checkRange LookaheadShard28.shard_check (by omega) (by rw [LookaheadShard28.masks_length]; omega)
  · exact exists_mask_of_checkRange LookaheadShard29.shard_check (by omega) (by rw [LookaheadShard29.masks_length]; omega)
  · exact exists_mask_of_checkRange LookaheadShard30.shard_check (by omega) (by rw [LookaheadShard30.masks_length]; omega)
  · exact exists_mask_of_checkRange LookaheadShard31.shard_check (by omega) (by rw [LookaheadShard31.masks_length]; omega)
  · exact exists_mask_of_checkRange LookaheadShard32.shard_check (by omega) (by rw [LookaheadShard32.masks_length]; omega)
  · exact exists_mask_of_checkRange LookaheadShard33.shard_check (by omega) (by rw [LookaheadShard33.masks_length]; omega)
  · exact exists_mask_of_checkRange LookaheadShard34.shard_check (by omega) (by rw [LookaheadShard34.masks_length]; omega)
  · exact exists_mask_of_checkRange LookaheadShard35.shard_check (by omega) (by rw [LookaheadShard35.masks_length]; omega)
  · exact exists_mask_of_checkRange LookaheadShard36.shard_check (by omega) (by rw [LookaheadShard36.masks_length]; omega)
  · exact exists_mask_of_checkRange LookaheadShard37.shard_check (by omega) (by rw [LookaheadShard37.masks_length]; omega)
  · exact exists_mask_of_checkRange LookaheadShard38.shard_check (by omega) (by rw [LookaheadShard38.masks_length]; omega)
  · exact exists_mask_of_checkRange LookaheadShard39.shard_check (by omega) (by rw [LookaheadShard39.masks_length]; omega)
  · exact exists_mask_of_checkRange LookaheadShard40.shard_check (by omega) (by rw [LookaheadShard40.masks_length]; omega)
  · exact exists_mask_of_checkRange LookaheadShard41.shard_check (by omega) (by rw [LookaheadShard41.masks_length]; omega)
  · exact exists_mask_of_checkRange LookaheadShard42.shard_check (by omega) (by rw [LookaheadShard42.masks_length]; omega)
  · exact exists_mask_of_checkRange LookaheadShard43.shard_check (by omega) (by rw [LookaheadShard43.masks_length]; omega)
  · exact exists_mask_of_checkRange LookaheadShard44.shard_check (by omega) (by rw [LookaheadShard44.masks_length]; omega)
  · exact exists_mask_of_checkRange LookaheadShard45.shard_check (by omega) (by rw [LookaheadShard45.masks_length]; omega)
  · exact exists_mask_of_checkRange LookaheadShard46.shard_check (by omega) (by rw [LookaheadShard46.masks_length]; omega)
  · exact exists_mask_of_checkRange LookaheadShard47.shard_check (by omega) (by rw [LookaheadShard47.masks_length]; omega)
  · exact exists_mask_of_checkRange LookaheadShard48.shard_check (by omega) (by rw [LookaheadShard48.masks_length]; omega)
  · exact exists_mask_of_checkRange LookaheadShard49.shard_check (by omega) (by rw [LookaheadShard49.masks_length]; omega)
  · exact exists_mask_of_checkRange LookaheadShard50.shard_check (by omega) (by rw [LookaheadShard50.masks_length]; omega)
  · exact exists_mask_of_checkRange LookaheadShard51.shard_check (by omega) (by rw [LookaheadShard51.masks_length]; omega)
  · exact exists_mask_of_checkRange LookaheadShard52.shard_check (by omega) (by rw [LookaheadShard52.masks_length]; omega)
  · exact exists_mask_of_checkRange LookaheadShard53.shard_check (by omega) (by rw [LookaheadShard53.masks_length]; omega)
  · exact exists_mask_of_checkRange LookaheadShard54.shard_check (by omega) (by rw [LookaheadShard54.masks_length]; omega)
  · exact exists_mask_of_checkRange LookaheadShard55.shard_check (by omega) (by rw [LookaheadShard55.masks_length]; omega)
  · exact exists_mask_of_checkRange LookaheadShard56.shard_check (by omega) (by rw [LookaheadShard56.masks_length]; omega)
  · exact exists_mask_of_checkRange LookaheadShard57.shard_check (by omega) (by rw [LookaheadShard57.masks_length]; omega)
  · exact exists_mask_of_checkRange LookaheadShard58.shard_check (by omega) (by rw [LookaheadShard58.masks_length]; omega)
  · exact exists_mask_of_checkRange LookaheadShard59.shard_check (by omega) (by rw [LookaheadShard59.masks_length]; omega)
  · exact exists_mask_of_checkRange LookaheadShard60.shard_check (by omega) (by rw [LookaheadShard60.masks_length]; omega)
  · exact exists_mask_of_checkRange LookaheadShard61.shard_check (by omega) (by rw [LookaheadShard61.masks_length]; omega)
  · exact exists_mask_of_checkRange LookaheadShard62.shard_check (by omega) (by rw [LookaheadShard62.masks_length]; omega)
  · exact exists_mask_of_checkRange LookaheadShard63.shard_check (by omega) (by rw [LookaheadShard63.masks_length]; omega)

theorem block19 (m : ℤ) (hm : Odd m) :
    ∃ w : List Bool, ∃ m' : ℤ, w.length = 19
      ∧ runWord w (2, m) = (2, m') ∧ Odd m'
      ∧ tripSum w (2, m) ≤ 5
      ∧ ∃ c : ℤ, 2 ^ 19 * m' = 3 ^ tripSum w (2, m) * m + c :=
  block19_of_masks exists_mask_all m hm

#print axioms exists_mask_all
#print axioms block19

end CollatzConjecture.LookaheadBlock19
