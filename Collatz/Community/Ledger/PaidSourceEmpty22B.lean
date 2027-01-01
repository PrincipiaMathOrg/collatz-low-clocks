import Mathlib
import Collatz.Community.Ledger.PaidSourceEmpty21
import Collatz.Community.Ledger.QBDirectMeeting22A
import Collatz.Community.Ledger.QBDirectMeeting22B
import Collatz.Community.Ledger.QBDirectMeeting22C
import Collatz.Community.Ledger.QBDirectMeeting22D
import Collatz.Community.Ledger.QBDirectMeeting22E
import Collatz.Community.Ledger.QBDirectMeeting22F
import Collatz.Community.Ledger.QBDirectMeeting22G
import Collatz.Community.Ledger.QBDirectMeeting22H
import Collatz.Community.Ledger.QBDirectMeeting22I
import Collatz.Community.Ledger.QBDirectMeeting22J
import Collatz.Community.Ledger.QBDirectMeeting22K
import Collatz.Community.Ledger.QBDirectMeeting22L
import Collatz.Community.Ledger.QBDirectMeeting22M
import Collatz.Community.Ledger.QBDirectMeeting22N
import Collatz.Community.Ledger.QBDirectMeeting22O
import Collatz.Community.Ledger.QBDirectMeeting22P
import Collatz.Community.Ledger.QBDirectMeeting22Q

/-!
# Paid / Source-empty t = 22 assembly part B: 277 h-classes

lean-e, 2026-12-16. Part B of PaidSourceEmpty22 (1383 h-classes
2u mod131072, u merged-by-22 mod65536; certificate n-fd309b2d65,
completeness script-only). Consumer: PaidSourceEmpty22 final.
-/

namespace CollatzConjecture.PaidSourceEmpty22B

open CollatzConjecture.PaidSourceEmpty

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
theorem merged22b_of_mod {h : ℕ}
    (hh : h % 131072 = 25266 ∨
      h % 131072 = 25410 ∨
      h % 131072 = 25414 ∨
      h % 131072 = 25436 ∨
      h % 131072 = 25464 ∨
      h % 131072 = 25490 ∨
      h % 131072 = 25500 ∨
      h % 131072 = 25734 ∨
      h % 131072 = 25910 ∨
      h % 131072 = 26104 ∨
      h % 131072 = 26178 ∨
      h % 131072 = 26182 ∨
      h % 131072 = 26394 ∨
      h % 131072 = 26578 ∨
      h % 131072 = 26694 ∨
      h % 131072 = 26802 ∨
      h % 131072 = 26844 ∨
      h % 131072 = 27026 ∨
      h % 131072 = 27186 ∨
      h % 131072 = 27512 ∨
      h % 131072 = 27570 ∨
      h % 131072 = 27830 ∨
      h % 131072 = 27932 ∨
      h % 131072 = 28128 ∨
      h % 131072 = 28178 ∨
      h % 131072 = 28236 ∨
      h % 131072 = 28338 ∨
      h % 131072 = 28536 ∨
      h % 131072 = 28572 ∨
      h % 131072 = 28726 ∨
      h % 131072 = 28742 ∨
      h % 131072 = 28828 ∨
      h % 131072 = 28850 ∨
      h % 131072 = 28860 ∨
      h % 131072 = 28948 ∨
      h % 131072 = 29254 ∨
      h % 131072 = 29304 ∨
      h % 131072 = 29362 ∨
      h % 131072 = 29378 ∨
      h % 131072 = 29446 ∨
      h % 131072 = 29532 ∨
      h % 131072 = 29596 ∨
      h % 131072 = 29618 ∨
      h % 131072 = 29714 ∨
      h % 131072 = 29884 ∨
      h % 131072 = 29906 ∨
      h % 131072 = 30236 ∨
      h % 131072 = 30274 ∨
      h % 131072 = 30354 ∨
      h % 131072 = 30674 ∨
      h % 131072 = 30790 ∨
      h % 131072 = 30898 ∨
      h % 131072 = 30904 ∨
      h % 131072 = 30996 ∨
      h % 131072 = 31006 ∨
      h % 131072 = 31014 ∨
      h % 131072 = 31122 ∨
      h % 131072 = 31170 ∨
      h % 131072 = 31174 ∨
      h % 131072 = 31224 ∨
      h % 131072 = 31250 ∨
      h % 131072 = 31282 ∨
      h % 131072 = 31324 ∨
      h % 131072 = 31558 ∨
      h % 131072 = 31580 ∨
      h % 131072 = 31644 ∨
      h % 131072 = 31666 ∨
      h % 131072 = 31670 ∨
      h % 131072 = 31684 ∨
      h % 131072 = 32120 ∨
      h % 131072 = 32146 ∨
      h % 131072 = 32178 ∨
      h % 131072 = 32194 ∨
      h % 131072 = 32248 ∨
      h % 131072 = 32274 ∨
      h % 131072 = 32326 ∨
      h % 131072 = 32632 ∨
      h % 131072 = 32668 ∨
      h % 131072 = 32694 ∨
      h % 131072 = 32722 ∨
      h % 131072 = 32838 ∨
      h % 131072 = 32946 ∨
      h % 131072 = 33218 ∨
      h % 131072 = 33298 ∨
      h % 131072 = 33330 ∨
      h % 131072 = 33350 ∨
      h % 131072 = 33436 ∨
      h % 131072 = 33458 ∨
      h % 131072 = 33606 ∨
      h % 131072 = 33810 ∨
      h % 131072 = 33926 ∨
      h % 131072 = 33946 ∨
      h % 131072 = 33974 ∨
      h % 131072 = 33980 ∨
      h % 131072 = 34174 ∨
      h % 131072 = 34482 ∨
      h % 131072 = 34614 ∨
      h % 131072 = 34630 ∨
      h % 131072 = 34748 ∨
      h % 131072 = 34886 ∨
      h % 131072 = 34930 ∨
      h % 131072 = 34994 ∨
      h % 131072 = 35420 ∨
      h % 131072 = 35698 ∨
      h % 131072 = 35704 ∨
      h % 131072 = 35966 ∨
      h % 131072 = 36038 ∨
      h % 131072 = 36252 ∨
      h % 131072 = 36344 ∨
      h % 131072 = 36370 ∨
      h % 131072 = 36380 ∨
      h % 131072 = 36530 ∨
      h % 131072 = 36684 ∨
      h % 131072 = 36728 ∨
      h % 131072 = 36746 ∨
      h % 131072 = 36764 ∨
      h % 131072 = 36850 ∨
      h % 131072 = 36890 ∨
      h % 131072 = 36934 ∨
      h % 131072 = 36990 ∨
      h % 131072 = 36994 ∨
      h % 131072 = 37042 ∨
      h % 131072 = 37126 ∨
      h % 131072 = 37174 ∨
      h % 131072 = 37196 ∨
      h % 131072 = 37314 ∨
      h % 131072 = 37318 ∨
      h % 131072 = 37446 ∨
      h % 131072 = 37554 ∨
      h % 131072 = 37638 ∨
      h % 131072 = 37698 ∨
      h % 131072 = 37752 ∨
      h % 131072 = 37810 ∨
      h % 131072 = 38076 ∨
      h % 131072 = 38482 ∨
      h % 131072 = 38578 ∨
      h % 131072 = 38682 ∨
      h % 131072 = 38982 ∨
      h % 131072 = 39090 ∨
      h % 131072 = 39362 ∨
      h % 131072 = 39516 ∨
      h % 131072 = 39574 ∨
      h % 131072 = 39772 ∨
      h % 131072 = 39836 ∨
      h % 131072 = 39874 ∨
      h % 131072 = 39928 ∨
      h % 131072 = 40006 ∨
      h % 131072 = 40118 ∨
      h % 131072 = 40210 ∨
      h % 131072 = 40312 ∨
      h % 131072 = 40386 ∨
      h % 131072 = 40440 ∨
      h % 131072 = 40466 ∨
      h % 131072 = 40468 ∨
      h % 131072 = 40476 ∨
      h % 131072 = 40518 ∨
      h % 131072 = 40524 ∨
      h % 131072 = 40824 ∨
      h % 131072 = 40850 ∨
      h % 131072 = 40860 ∨
      h % 131072 = 40914 ∨
      h % 131072 = 40966 ∨
      h % 131072 = 41030 ∨
      h % 131072 = 41032 ∨
      h % 131072 = 41080 ∨
      h % 131072 = 41138 ∨
      h % 131072 = 41236 ∨
      h % 131072 = 41410 ∨
      h % 131072 = 41490 ∨
      h % 131072 = 41542 ∨
      h % 131072 = 41650 ∨
      h % 131072 = 41676 ∨
      h % 131072 = 41798 ∨
      h % 131072 = 41820 ∨
      h % 131072 = 41874 ∨
      h % 131072 = 41884 ∨
      h % 131072 = 41938 ∨
      h % 131072 = 42070 ∨
      h % 131072 = 42118 ∨
      h % 131072 = 42438 ∨
      h % 131072 = 42534 ∨
      h % 131072 = 42566 ∨
      h % 131072 = 42822 ∨
      h % 131072 = 43078 ∨
      h % 131072 = 43186 ∨
      h % 131072 = 43302 ∨
      h % 131072 = 43410 ∨
      h % 131072 = 43462 ∨
      h % 131072 = 43570 ∨
      h % 131072 = 43796 ∨
      h % 131072 = 43846 ∨
      h % 131072 = 43896 ∨
      h % 131072 = 43954 ∨
      h % 131072 = 44110 ∨
      h % 131072 = 44214 ∨
      h % 131072 = 44444 ∨
      h % 131072 = 44512 ∨
      h % 131072 = 44562 ∨
      h % 131072 = 44572 ∨
      h % 131072 = 44722 ∨
      h % 131072 = 44888 ∨
      h % 131072 = 44892 ∨
      h % 131072 = 44920 ∨
      h % 131072 = 44956 ∨
      h % 131072 = 45062 ∨
      h % 131072 = 45126 ∨
      h % 131072 = 45186 ∨
      h % 131072 = 45234 ∨
      h % 131072 = 45332 ∨
      h % 131072 = 45388 ∨
      h % 131072 = 45438 ∨
      h % 131072 = 45554 ∨
      h % 131072 = 45638 ∨
      h % 131072 = 45640 ∨
      h % 131072 = 45746 ∨
      h % 131072 = 45908 ∨
      h % 131072 = 46002 ∨
      h % 131072 = 46164 ∨
      h % 131072 = 46322 ∨
      h % 131072 = 46366 ∨
      h % 131072 = 46524 ∨
      h % 131072 = 46658 ∨
      h % 131072 = 46706 ∨
      h % 131072 = 47036 ∨
      h % 131072 = 47058 ∨
      h % 131072 = 47110 ∨
      h % 131072 = 47174 ∨
      h % 131072 = 47218 ∨
      h % 131072 = 47282 ∨
      h % 131072 = 47390 ∨
      h % 131072 = 47398 ∨
      h % 131072 = 47410 ∨
      h % 131072 = 47554 ∨
      h % 131072 = 47558 ∨
      h % 131072 = 47612 ∨
      h % 131072 = 47634 ∨
      h % 131072 = 47942 ∨
      h % 131072 = 47964 ∨
      h % 131072 = 48028 ∨
      h % 131072 = 48254 ∨
      h % 131072 = 48310 ∨
      h % 131072 = 48326 ∨
      h % 131072 = 48402 ∨
      h % 131072 = 48434 ∨
      h % 131072 = 48540 ∨
      h % 131072 = 48562 ∨
      h % 131072 = 48608 ∨
      h % 131072 = 48636 ∨
      h % 131072 = 48658 ∨
      h % 131072 = 48660 ∨
      h % 131072 = 48706 ∨
      h % 131072 = 48710 ∨
      h % 131072 = 49016 ∨
      h % 131072 = 49052 ∨
      h % 131072 = 49106 ∨
      h % 131072 = 49222 ∨
      h % 131072 = 49330 ∨
      h % 131072 = 49428 ∨
      h % 131072 = 49682 ∨
      h % 131072 = 49714 ∨
      h % 131072 = 49734 ∨
      h % 131072 = 49842 ∨
      h % 131072 = 49866 ∨
      h % 131072 = 49868 ∨
      h % 131072 = 49986 ∨
      h % 131072 = 49990 ∨
      h % 131072 = 50040 ∨
      h % 131072 = 50134 ∨
      h % 131072 = 50194 ∨
      h % 131072 = 50262 ∨
      h % 131072 = 50344 ∨
      h % 131072 = 50364 ∨
      h % 131072 = 50452 ∨
      h % 131072 = 50556 ∨
      h % 131072 = 50754 ∨
      h % 131072 = 50872 ∨
      h % 131072 = 50970) :
    OriginalPaidRayResidual.Merged (82 + 288 * h) := by
  have hpar : 82 + 288 * h = 82 + 576 * (h / 2) := by omega
  rcases hh with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1
  · have hu' : h / 2 = 345 + 2048 * (h / 2 / 2048) := by omega
    refine ⟨17, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting17.meet17_345 _).1.trans
      (QBDirectMeeting17.meet17_345 _).2.symm
  · have hu' : h / 2 = 12705 + 16384 * (h / 2 / 16384) := by omega
    refine ⟨20, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting20D.meet20_12705 _).1.trans
      (QBDirectMeeting20D.meet20_12705 _).2.symm
  · have hu' : h / 2 = 419 + 4096 * (h / 2 / 4096) := by omega
    refine ⟨18, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting18.meet18_419 _).1.trans
      (QBDirectMeeting18.meet18_419 _).2.symm
  · have hu' : h / 2 = 4526 + 8192 * (h / 2 / 8192) := by omega
    refine ⟨19, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting19A.meet19_4526 _).1.trans
      (QBDirectMeeting19A.meet19_4526 _).2.symm
  · have hu' : h / 2 = 12732 + 32768 * (h / 2 / 32768) := by omega
    refine ⟨21, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting21D.meet21_12732 _).1.trans
      (QBDirectMeeting21D.meet21_12732 _).2.symm
  · have hu' : h / 2 = 12745 + 32768 * (h / 2 / 32768) := by omega
    refine ⟨21, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting21D.meet21_12745 _).1.trans
      (QBDirectMeeting21D.meet21_12745 _).2.symm
  · have hu' : h / 2 = 4558 + 8192 * (h / 2 / 8192) := by omega
    refine ⟨19, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting19A.meet19_4558 _).1.trans
      (QBDirectMeeting19A.meet19_4558 _).2.symm
  · have hu' : h / 2 = 12867 + 32768 * (h / 2 / 32768) := by omega
    refine ⟨21, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting21D.meet21_12867 _).1.trans
      (QBDirectMeeting21D.meet21_12867 _).2.symm
  · have hu' : h / 2 = 12955 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22D.meet22_12955 _).1.trans
      (QBDirectMeeting22D.meet22_12955 _).2.symm
  · have hu' : h / 2 = 13052 + 32768 * (h / 2 / 32768) := by omega
    refine ⟨21, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting21D.meet21_13052 _).1.trans
      (QBDirectMeeting21D.meet21_13052 _).2.symm
  · have hu' : h / 2 = 13089 + 16384 * (h / 2 / 16384) := by omega
    refine ⟨20, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting20D.meet20_13089 _).1.trans
      (QBDirectMeeting20D.meet20_13089 _).2.symm
  · have hu' : h / 2 = 4899 + 8192 * (h / 2 / 8192) := by omega
    refine ⟨19, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting19B.meet19_4899 _).1.trans
      (QBDirectMeeting19B.meet19_4899 _).2.symm
  · have hu' : h / 2 = 13197 + 32768 * (h / 2 / 32768) := by omega
    refine ⟨21, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting21D.meet21_13197 _).1.trans
      (QBDirectMeeting21D.meet21_13197 _).2.symm
  · have hu' : h / 2 = 13289 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22D.meet22_13289 _).1.trans
      (QBDirectMeeting22D.meet22_13289 _).2.symm
  · have hu' : h / 2 = 1059 + 2048 * (h / 2 / 2048) := by omega
    refine ⟨17, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting17.meet17_1059 _).1.trans
      (QBDirectMeeting17.meet17_1059 _).2.symm
  · have hu' : h / 2 = 1113 + 2048 * (h / 2 / 2048) := by omega
    refine ⟨17, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting17.meet17_1113 _).1.trans
      (QBDirectMeeting17.meet17_1113 _).2.symm
  · have hu' : h / 2 = 13422 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22D.meet22_13422 _).1.trans
      (QBDirectMeeting22D.meet22_13422 _).2.symm
  · have hu' : h / 2 = 5321 + 8192 * (h / 2 / 8192) := by omega
    refine ⟨19, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting19B.meet19_5321 _).1.trans
      (QBDirectMeeting19B.meet19_5321 _).2.symm
  · have hu' : h / 2 = 5401 + 8192 * (h / 2 / 8192) := by omega
    refine ⟨19, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting19B.meet19_5401 _).1.trans
      (QBDirectMeeting19B.meet19_5401 _).2.symm
  · have hu' : h / 2 = 1468 + 4096 * (h / 2 / 4096) := by omega
    refine ⟨18, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting18.meet18_1468 _).1.trans
      (QBDirectMeeting18.meet18_1468 _).2.symm
  · have hu' : h / 2 = 5593 + 8192 * (h / 2 / 8192) := by omega
    refine ⟨19, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting19B.meet19_5593 _).1.trans
      (QBDirectMeeting19B.meet19_5593 _).2.symm
  · have hu' : h / 2 = 5723 + 8192 * (h / 2 / 8192) := by omega
    refine ⟨19, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting19B.meet19_5723 _).1.trans
      (QBDirectMeeting19B.meet19_5723 _).2.symm
  · have hu' : h / 2 = 13966 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22D.meet22_13966 _).1.trans
      (QBDirectMeeting22D.meet22_13966 _).2.symm
  · have hu' : h / 2 = 5872 + 8192 * (h / 2 / 8192) := by omega
    refine ⟨19, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting19B.meet19_5872 _).1.trans
      (QBDirectMeeting19B.meet19_5872 _).2.symm
  · have hu' : h / 2 = 1801 + 2048 * (h / 2 / 2048) := by omega
    refine ⟨17, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting17.meet17_1801 _).1.trans
      (QBDirectMeeting17.meet17_1801 _).2.symm
  · have hu' : h / 2 = 14118 + 16384 * (h / 2 / 16384) := by omega
    refine ⟨20, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting20D.meet20_14118 _).1.trans
      (QBDirectMeeting20D.meet20_14118 _).2.symm
  · have hu' : h / 2 = 1881 + 4096 * (h / 2 / 4096) := by omega
    refine ⟨18, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting18.meet18_1881 _).1.trans
      (QBDirectMeeting18.meet18_1881 _).2.symm
  · have hu' : h / 2 = 1980 + 2048 * (h / 2 / 2048) := by omega
    refine ⟨17, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting17.meet17_1980 _).1.trans
      (QBDirectMeeting17.meet17_1980 _).2.symm
  · have hu' : h / 2 = 1998 + 2048 * (h / 2 / 2048) := by omega
    refine ⟨17, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting17.meet17_1998 _).1.trans
      (QBDirectMeeting17.meet17_1998 _).2.symm
  · have hu' : h / 2 = 14363 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22E.meet22_14363 _).1.trans
      (QBDirectMeeting22E.meet22_14363 _).2.symm
  · have hu' : h / 2 = 35 + 2048 * (h / 2 / 2048) := by omega
    refine ⟨17, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting17.meet17_35 _).1.trans
      (QBDirectMeeting17.meet17_35 _).2.symm
  · have hu' : h / 2 = 14414 + 32768 * (h / 2 / 32768) := by omega
    refine ⟨21, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting21D.meet21_14414 _).1.trans
      (QBDirectMeeting21D.meet21_14414 _).2.symm
  · have hu' : h / 2 = 89 + 2048 * (h / 2 / 2048) := by omega
    refine ⟨17, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting17.meet17_89 _).1.trans
      (QBDirectMeeting17.meet17_89 _).2.symm
  · have hu' : h / 2 = 14430 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22E.meet22_14430 _).1.trans
      (QBDirectMeeting22E.meet22_14430 _).2.symm
  · have hu' : h / 2 = 6282 + 8192 * (h / 2 / 8192) := by omega
    refine ⟨19, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting19B.meet19_6282 _).1.trans
      (QBDirectMeeting19B.meet19_6282 _).2.symm
  · have hu' : h / 2 = 291 + 2048 * (h / 2 / 2048) := by omega
    refine ⟨17, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting17.meet17_291 _).1.trans
      (QBDirectMeeting17.meet17_291 _).2.symm
  · have hu' : h / 2 = 14652 + 16384 * (h / 2 / 16384) := by omega
    refine ⟨20, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting20D.meet20_14652 _).1.trans
      (QBDirectMeeting20D.meet20_14652 _).2.symm
  · have hu' : h / 2 = 345 + 2048 * (h / 2 / 2048) := by omega
    refine ⟨17, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting17.meet17_345 _).1.trans
      (QBDirectMeeting17.meet17_345 _).2.symm
  · have hu' : h / 2 = 14689 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22E.meet22_14689 _).1.trans
      (QBDirectMeeting22E.meet22_14689 _).2.symm
  · have hu' : h / 2 = 14723 + 16384 * (h / 2 / 16384) := by omega
    refine ⟨20, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting20D.meet20_14723 _).1.trans
      (QBDirectMeeting20D.meet20_14723 _).2.symm
  · have hu' : h / 2 = 14766 + 32768 * (h / 2 / 32768) := by omega
    refine ⟨21, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting21D.meet21_14766 _).1.trans
      (QBDirectMeeting21D.meet21_14766 _).2.symm
  · have hu' : h / 2 = 14798 + 32768 * (h / 2 / 32768) := by omega
    refine ⟨21, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting21D.meet21_14798 _).1.trans
      (QBDirectMeeting21D.meet21_14798 _).2.symm
  · have hu' : h / 2 = 2521 + 4096 * (h / 2 / 4096) := by omega
    refine ⟨18, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting18.meet18_2521 _).1.trans
      (QBDirectMeeting18.meet18_2521 _).2.symm
  · have hu' : h / 2 = 14857 + 16384 * (h / 2 / 16384) := by omega
    refine ⟨20, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting20D.meet20_14857 _).1.trans
      (QBDirectMeeting20D.meet20_14857 _).2.symm
  · have hu' : h / 2 = 14942 + 32768 * (h / 2 / 32768) := by omega
    refine ⟨21, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting21D.meet21_14942 _).1.trans
      (QBDirectMeeting21D.meet21_14942 _).2.symm
  · have hu' : h / 2 = 14953 + 32768 * (h / 2 / 32768) := by omega
    refine ⟨21, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting21D.meet21_14953 _).1.trans
      (QBDirectMeeting21D.meet21_14953 _).2.symm
  · have hu' : h / 2 = 15118 + 32768 * (h / 2 / 32768) := by omega
    refine ⟨21, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting21D.meet21_15118 _).1.trans
      (QBDirectMeeting21D.meet21_15118 _).2.symm
  · have hu' : h / 2 = 6945 + 8192 * (h / 2 / 8192) := by omega
    refine ⟨19, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting19B.meet19_6945 _).1.trans
      (QBDirectMeeting19B.meet19_6945 _).2.symm
  · have hu' : h / 2 = 15177 + 32768 * (h / 2 / 32768) := by omega
    refine ⟨21, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting21D.meet21_15177 _).1.trans
      (QBDirectMeeting21D.meet21_15177 _).2.symm
  · have hu' : h / 2 = 7145 + 8192 * (h / 2 / 8192) := by omega
    refine ⟨19, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting19B.meet19_7145 _).1.trans
      (QBDirectMeeting19B.meet19_7145 _).2.symm
  · have hu' : h / 2 = 1059 + 2048 * (h / 2 / 2048) := by omega
    refine ⟨17, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting17.meet17_1059 _).1.trans
      (QBDirectMeeting17.meet17_1059 _).2.symm
  · have hu' : h / 2 = 1113 + 2048 * (h / 2 / 2048) := by omega
    refine ⟨17, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting17.meet17_1113 _).1.trans
      (QBDirectMeeting17.meet17_1113 _).2.symm
  · have hu' : h / 2 = 15452 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22E.meet22_15452 _).1.trans
      (QBDirectMeeting22E.meet22_15452 _).2.symm
  · have hu' : h / 2 = 15498 + 32768 * (h / 2 / 32768) := by omega
    refine ⟨21, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting21E.meet21_15498 _).1.trans
      (QBDirectMeeting21E.meet21_15498 _).2.symm
  · have hu' : h / 2 = 15503 + 32768 * (h / 2 / 32768) := by omega
    refine ⟨21, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting21E.meet21_15503 _).1.trans
      (QBDirectMeeting21E.meet21_15503 _).2.symm
  · have hu' : h / 2 = 7315 + 8192 * (h / 2 / 8192) := by omega
    refine ⟨19, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting19B.meet19_7315 _).1.trans
      (QBDirectMeeting19B.meet19_7315 _).2.symm
  · have hu' : h / 2 = 15561 + 32768 * (h / 2 / 32768) := by omega
    refine ⟨21, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting21E.meet21_15561 _).1.trans
      (QBDirectMeeting21E.meet21_15561 _).2.symm
  · have hu' : h / 2 = 3297 + 4096 * (h / 2 / 4096) := by omega
    refine ⟨18, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting18.meet18_3297 _).1.trans
      (QBDirectMeeting18.meet18_3297 _).2.symm
  · have hu' : h / 2 = 7395 + 8192 * (h / 2 / 8192) := by omega
    refine ⟨19, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting19B.meet19_7395 _).1.trans
      (QBDirectMeeting19B.meet19_7395 _).2.symm
  · have hu' : h / 2 = 15612 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22E.meet22_15612 _).1.trans
      (QBDirectMeeting22E.meet22_15612 _).2.symm
  · have hu' : h / 2 = 7433 + 8192 * (h / 2 / 8192) := by omega
    refine ⟨19, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting19B.meet19_7433 _).1.trans
      (QBDirectMeeting19B.meet19_7433 _).2.symm
  · have hu' : h / 2 = 15641 + 16384 * (h / 2 / 16384) := by omega
    refine ⟨20, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting20D.meet20_15641 _).1.trans
      (QBDirectMeeting20D.meet20_15641 _).2.symm
  · have hu' : h / 2 = 15662 + 16384 * (h / 2 / 16384) := by omega
    refine ⟨20, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting20D.meet20_15662 _).1.trans
      (QBDirectMeeting20D.meet20_15662 _).2.symm
  · have hu' : h / 2 = 7587 + 8192 * (h / 2 / 8192) := by omega
    refine ⟨19, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting19B.meet19_7587 _).1.trans
      (QBDirectMeeting19B.meet19_7587 _).2.symm
  · have hu' : h / 2 = 3502 + 4096 * (h / 2 / 4096) := by omega
    refine ⟨18, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting18.meet18_3502 _).1.trans
      (QBDirectMeeting18.meet18_3502 _).2.symm
  · have hu' : h / 2 = 3534 + 4096 * (h / 2 / 4096) := by omega
    refine ⟨18, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting18.meet18_3534 _).1.trans
      (QBDirectMeeting18.meet18_3534 _).2.symm
  · have hu' : h / 2 = 15833 + 16384 * (h / 2 / 16384) := by omega
    refine ⟨20, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting20D.meet20_15833 _).1.trans
      (QBDirectMeeting20D.meet20_15833 _).2.symm
  · have hu' : h / 2 = 15835 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22E.meet22_15835 _).1.trans
      (QBDirectMeeting22E.meet22_15835 _).2.symm
  · have hu' : h / 2 = 15842 + 32768 * (h / 2 / 32768) := by omega
    refine ⟨21, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting21E.meet21_15842 _).1.trans
      (QBDirectMeeting21E.meet21_15842 _).2.symm
  · have hu' : h / 2 = 16060 + 32768 * (h / 2 / 32768) := by omega
    refine ⟨21, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting21E.meet21_16060 _).1.trans
      (QBDirectMeeting21E.meet21_16060 _).2.symm
  · have hu' : h / 2 = 16073 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22E.meet22_16073 _).1.trans
      (QBDirectMeeting22E.meet22_16073 _).2.symm
  · have hu' : h / 2 = 16089 + 32768 * (h / 2 / 32768) := by omega
    refine ⟨21, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting21E.meet21_16089 _).1.trans
      (QBDirectMeeting21E.meet21_16089 _).2.symm
  · have hu' : h / 2 = 16097 + 16384 * (h / 2 / 16384) := by omega
    refine ⟨20, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting20D.meet20_16097 _).1.trans
      (QBDirectMeeting20D.meet20_16097 _).2.symm
  · have hu' : h / 2 = 16124 + 32768 * (h / 2 / 32768) := by omega
    refine ⟨21, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting21E.meet21_16124 _).1.trans
      (QBDirectMeeting21E.meet21_16124 _).2.symm
  · have hu' : h / 2 = 1801 + 2048 * (h / 2 / 2048) := by omega
    refine ⟨17, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting17.meet17_1801 _).1.trans
      (QBDirectMeeting17.meet17_1801 _).2.symm
  · have hu' : h / 2 = 3875 + 4096 * (h / 2 / 4096) := by omega
    refine ⟨18, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting18.meet18_3875 _).1.trans
      (QBDirectMeeting18.meet18_3875 _).2.symm
  · have hu' : h / 2 = 1980 + 2048 * (h / 2 / 2048) := by omega
    refine ⟨17, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting17.meet17_1980 _).1.trans
      (QBDirectMeeting17.meet17_1980 _).2.symm
  · have hu' : h / 2 = 1998 + 2048 * (h / 2 / 2048) := by omega
    refine ⟨17, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting17.meet17_1998 _).1.trans
      (QBDirectMeeting17.meet17_1998 _).2.symm
  · have hu' : h / 2 = 16347 + 16384 * (h / 2 / 16384) := by omega
    refine ⟨20, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting20D.meet20_16347 _).1.trans
      (QBDirectMeeting20D.meet20_16347 _).2.symm
  · have hu' : h / 2 = 4073 + 4096 * (h / 2 / 4096) := by omega
    refine ⟨18, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting18.meet18_4073 _).1.trans
      (QBDirectMeeting18.meet18_4073 _).2.symm
  · have hu' : h / 2 = 35 + 2048 * (h / 2 / 2048) := by omega
    refine ⟨17, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting17.meet17_35 _).1.trans
      (QBDirectMeeting17.meet17_35 _).2.symm
  · have hu' : h / 2 = 89 + 2048 * (h / 2 / 2048) := by omega
    refine ⟨17, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting17.meet17_89 _).1.trans
      (QBDirectMeeting17.meet17_89 _).2.symm
  · have hu' : h / 2 = 16609 + 32768 * (h / 2 / 32768) := by omega
    refine ⟨21, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting21E.meet21_16609 _).1.trans
      (QBDirectMeeting21E.meet21_16609 _).2.symm
  · have hu' : h / 2 = 265 + 4096 * (h / 2 / 4096) := by omega
    refine ⟨18, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting18.meet18_265 _).1.trans
      (QBDirectMeeting18.meet18_265 _).2.symm
  · have hu' : h / 2 = 16665 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22E.meet22_16665 _).1.trans
      (QBDirectMeeting22E.meet22_16665 _).2.symm
  · have hu' : h / 2 = 291 + 2048 * (h / 2 / 2048) := by omega
    refine ⟨17, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting17.meet17_291 _).1.trans
      (QBDirectMeeting17.meet17_291 _).2.symm
  · have hu' : h / 2 = 334 + 16384 * (h / 2 / 16384) := by omega
    refine ⟨20, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting20A.meet20_334 _).1.trans
      (QBDirectMeeting20A.meet20_334 _).2.symm
  · have hu' : h / 2 = 345 + 2048 * (h / 2 / 2048) := by omega
    refine ⟨17, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting17.meet17_345 _).1.trans
      (QBDirectMeeting17.meet17_345 _).2.symm
  · have hu' : h / 2 = 419 + 4096 * (h / 2 / 4096) := by omega
    refine ⟨18, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting18.meet18_419 _).1.trans
      (QBDirectMeeting18.meet18_419 _).2.symm
  · have hu' : h / 2 = 521 + 8192 * (h / 2 / 8192) := by omega
    refine ⟨19, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting19A.meet19_521 _).1.trans
      (QBDirectMeeting19A.meet19_521 _).2.symm
  · have hu' : h / 2 = 579 + 16384 * (h / 2 / 16384) := by omega
    refine ⟨20, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting20A.meet20_579 _).1.trans
      (QBDirectMeeting20A.meet20_579 _).2.symm
  · have hu' : h / 2 = 16973 + 32768 * (h / 2 / 32768) := by omega
    refine ⟨21, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting21E.meet21_16973 _).1.trans
      (QBDirectMeeting21E.meet21_16973 _).2.symm
  · have hu' : h / 2 = 16987 + 32768 * (h / 2 / 32768) := by omega
    refine ⟨21, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting21E.meet21_16987 _).1.trans
      (QBDirectMeeting21E.meet21_16987 _).2.symm
  · have hu' : h / 2 = 606 + 8192 * (h / 2 / 8192) := by omega
    refine ⟨19, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting19A.meet19_606 _).1.trans
      (QBDirectMeeting19A.meet19_606 _).2.symm
  · have hu' : h / 2 = 17087 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22E.meet22_17087 _).1.trans
      (QBDirectMeeting22E.meet22_17087 _).2.symm
  · have hu' : h / 2 = 857 + 16384 * (h / 2 / 16384) := by omega
    refine ⟨20, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting20A.meet20_857 _).1.trans
      (QBDirectMeeting20A.meet20_857 _).2.symm
  · have hu' : h / 2 = 17307 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22E.meet22_17307 _).1.trans
      (QBDirectMeeting22E.meet22_17307 _).2.symm
  · have hu' : h / 2 = 17315 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22E.meet22_17315 _).1.trans
      (QBDirectMeeting22E.meet22_17315 _).2.symm
  · have hu' : h / 2 = 17374 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22E.meet22_17374 _).1.trans
      (QBDirectMeeting22E.meet22_17374 _).2.symm
  · have hu' : h / 2 = 1059 + 2048 * (h / 2 / 2048) := by omega
    refine ⟨17, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting17.meet17_1059 _).1.trans
      (QBDirectMeeting17.meet17_1059 _).2.symm
  · have hu' : h / 2 = 17465 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22E.meet22_17465 _).1.trans
      (QBDirectMeeting22E.meet22_17465 _).2.symm
  · have hu' : h / 2 = 1113 + 2048 * (h / 2 / 2048) := by omega
    refine ⟨17, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting17.meet17_1113 _).1.trans
      (QBDirectMeeting17.meet17_1113 _).2.symm
  · have hu' : h / 2 = 17710 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22E.meet22_17710 _).1.trans
      (QBDirectMeeting22E.meet22_17710 _).2.symm
  · have hu' : h / 2 = 1465 + 16384 * (h / 2 / 16384) := by omega
    refine ⟨20, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting20A.meet20_1465 _).1.trans
      (QBDirectMeeting20A.meet20_1465 _).2.symm
  · have hu' : h / 2 = 1468 + 4096 * (h / 2 / 4096) := by omega
    refine ⟨18, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting18.meet18_1468 _).1.trans
      (QBDirectMeeting18.meet18_1468 _).2.symm
  · have hu' : h / 2 = 1599 + 8192 * (h / 2 / 8192) := by omega
    refine ⟨19, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting19A.meet19_1599 _).1.trans
      (QBDirectMeeting19A.meet19_1599 _).2.symm
  · have hu' : h / 2 = 1635 + 16384 * (h / 2 / 16384) := by omega
    refine ⟨20, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting20A.meet20_1635 _).1.trans
      (QBDirectMeeting20A.meet20_1635 _).2.symm
  · have hu' : h / 2 = 18126 + 32768 * (h / 2 / 32768) := by omega
    refine ⟨21, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting21E.meet21_18126 _).1.trans
      (QBDirectMeeting21E.meet21_18126 _).2.symm
  · have hu' : h / 2 = 1788 + 8192 * (h / 2 / 8192) := by omega
    refine ⟨19, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting19A.meet19_1788 _).1.trans
      (QBDirectMeeting19A.meet19_1788 _).2.symm
  · have hu' : h / 2 = 1801 + 2048 * (h / 2 / 2048) := by omega
    refine ⟨17, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting17.meet17_1801 _).1.trans
      (QBDirectMeeting17.meet17_1801 _).2.symm
  · have hu' : h / 2 = 18190 + 32768 * (h / 2 / 32768) := by omega
    refine ⟨21, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting21E.meet21_18190 _).1.trans
      (QBDirectMeeting21E.meet21_18190 _).2.symm
  · have hu' : h / 2 = 1881 + 4096 * (h / 2 / 4096) := by omega
    refine ⟨18, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting18.meet18_1881 _).1.trans
      (QBDirectMeeting18.meet18_1881 _).2.symm
  · have hu' : h / 2 = 18342 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22E.meet22_18342 _).1.trans
      (QBDirectMeeting22E.meet22_18342 _).2.symm
  · have hu' : h / 2 = 1980 + 2048 * (h / 2 / 2048) := by omega
    refine ⟨17, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting17.meet17_1980 _).1.trans
      (QBDirectMeeting17.meet17_1980 _).2.symm
  · have hu' : h / 2 = 18373 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22F.meet22_18373 _).1.trans
      (QBDirectMeeting22F.meet22_18373 _).2.symm
  · have hu' : h / 2 = 1998 + 2048 * (h / 2 / 2048) := by omega
    refine ⟨17, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting17.meet17_1998 _).1.trans
      (QBDirectMeeting17.meet17_1998 _).2.symm
  · have hu' : h / 2 = 18425 + 32768 * (h / 2 / 32768) := by omega
    refine ⟨21, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting21E.meet21_18425 _).1.trans
      (QBDirectMeeting21E.meet21_18425 _).2.symm
  · have hu' : h / 2 = 2061 + 16384 * (h / 2 / 16384) := by omega
    refine ⟨20, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting20A.meet20_2061 _).1.trans
      (QBDirectMeeting20A.meet20_2061 _).2.symm
  · have hu' : h / 2 = 35 + 2048 * (h / 2 / 2048) := by omega
    refine ⟨17, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting17.meet17_35 _).1.trans
      (QBDirectMeeting17.meet17_35 _).2.symm
  · have hu' : h / 2 = 18495 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22F.meet22_18495 _).1.trans
      (QBDirectMeeting22F.meet22_18495 _).2.symm
  · have hu' : h / 2 = 18497 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22F.meet22_18497 _).1.trans
      (QBDirectMeeting22F.meet22_18497 _).2.symm
  · have hu' : h / 2 = 89 + 2048 * (h / 2 / 2048) := by omega
    refine ⟨17, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting17.meet17_89 _).1.trans
      (QBDirectMeeting17.meet17_89 _).2.symm
  · have hu' : h / 2 = 18563 + 32768 * (h / 2 / 32768) := by omega
    refine ⟨21, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting21E.meet21_18563 _).1.trans
      (QBDirectMeeting21E.meet21_18563 _).2.symm
  · have hu' : h / 2 = 2203 + 16384 * (h / 2 / 16384) := by omega
    refine ⟨20, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting20A.meet20_2203 _).1.trans
      (QBDirectMeeting20A.meet20_2203 _).2.symm
  · have hu' : h / 2 = 18598 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22F.meet22_18598 _).1.trans
      (QBDirectMeeting22F.meet22_18598 _).2.symm
  · have hu' : h / 2 = 2273 + 8192 * (h / 2 / 8192) := by omega
    refine ⟨19, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting19A.meet19_2273 _).1.trans
      (QBDirectMeeting19A.meet19_2273 _).2.symm
  · have hu' : h / 2 = 18659 + 32768 * (h / 2 / 32768) := by omega
    refine ⟨21, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting21E.meet21_18659 _).1.trans
      (QBDirectMeeting21E.meet21_18659 _).2.symm
  · have hu' : h / 2 = 291 + 2048 * (h / 2 / 2048) := by omega
    refine ⟨17, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting17.meet17_291 _).1.trans
      (QBDirectMeeting17.meet17_291 _).2.symm
  · have hu' : h / 2 = 345 + 2048 * (h / 2 / 2048) := by omega
    refine ⟨17, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting17.meet17_345 _).1.trans
      (QBDirectMeeting17.meet17_345 _).2.symm
  · have hu' : h / 2 = 18819 + 32768 * (h / 2 / 32768) := by omega
    refine ⟨21, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting21F.meet21_18819 _).1.trans
      (QBDirectMeeting21F.meet21_18819 _).2.symm
  · have hu' : h / 2 = 18849 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22F.meet22_18849 _).1.trans
      (QBDirectMeeting22F.meet22_18849 _).2.symm
  · have hu' : h / 2 = 2492 + 8192 * (h / 2 / 8192) := by omega
    refine ⟨19, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting19A.meet19_2492 _).1.trans
      (QBDirectMeeting19A.meet19_2492 _).2.symm
  · have hu' : h / 2 = 2521 + 4096 * (h / 2 / 4096) := by omega
    refine ⟨18, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting18.meet18_2521 _).1.trans
      (QBDirectMeeting18.meet18_2521 _).2.symm
  · have hu' : h / 2 = 2654 + 16384 * (h / 2 / 16384) := by omega
    refine ⟨20, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting20A.meet20_2654 _).1.trans
      (QBDirectMeeting20A.meet20_2654 _).2.symm
  · have hu' : h / 2 = 19241 + 32768 * (h / 2 / 32768) := by omega
    refine ⟨21, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting21F.meet21_19241 _).1.trans
      (QBDirectMeeting21F.meet21_19241 _).2.symm
  · have hu' : h / 2 = 2905 + 8192 * (h / 2 / 8192) := by omega
    refine ⟨19, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting19A.meet19_2905 _).1.trans
      (QBDirectMeeting19A.meet19_2905 _).2.symm
  · have hu' : h / 2 = 2957 + 8192 * (h / 2 / 8192) := by omega
    refine ⟨19, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting19A.meet19_2957 _).1.trans
      (QBDirectMeeting19A.meet19_2957 _).2.symm
  · have hu' : h / 2 = 1059 + 2048 * (h / 2 / 2048) := by omega
    refine ⟨17, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting17.meet17_1059 _).1.trans
      (QBDirectMeeting17.meet17_1059 _).2.symm
  · have hu' : h / 2 = 1113 + 2048 * (h / 2 / 2048) := by omega
    refine ⟨17, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting17.meet17_1113 _).1.trans
      (QBDirectMeeting17.meet17_1113 _).2.symm
  · have hu' : h / 2 = 3297 + 4096 * (h / 2 / 4096) := by omega
    refine ⟨18, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting18.meet18_3297 _).1.trans
      (QBDirectMeeting18.meet18_3297 _).2.symm
  · have hu' : h / 2 = 19758 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22F.meet22_19758 _).1.trans
      (QBDirectMeeting22F.meet22_19758 _).2.symm
  · have hu' : h / 2 = 19787 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22F.meet22_19787 _).1.trans
      (QBDirectMeeting22F.meet22_19787 _).2.symm
  · have hu' : h / 2 = 3502 + 4096 * (h / 2 / 4096) := by omega
    refine ⟨18, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting18.meet18_3502 _).1.trans
      (QBDirectMeeting18.meet18_3502 _).2.symm
  · have hu' : h / 2 = 3534 + 4096 * (h / 2 / 4096) := by omega
    refine ⟨18, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting18.meet18_3534 _).1.trans
      (QBDirectMeeting18.meet18_3534 _).2.symm
  · have hu' : h / 2 = 19937 + 32768 * (h / 2 / 32768) := by omega
    refine ⟨21, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting21F.meet21_19937 _).1.trans
      (QBDirectMeeting21F.meet21_19937 _).2.symm
  · have hu' : h / 2 = 19964 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22F.meet22_19964 _).1.trans
      (QBDirectMeeting22F.meet22_19964 _).2.symm
  · have hu' : h / 2 = 20003 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22F.meet22_20003 _).1.trans
      (QBDirectMeeting22F.meet22_20003 _).2.symm
  · have hu' : h / 2 = 20059 + 32768 * (h / 2 / 32768) := by omega
    refine ⟨21, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting21F.meet21_20059 _).1.trans
      (QBDirectMeeting21F.meet21_20059 _).2.symm
  · have hu' : h / 2 = 20105 + 32768 * (h / 2 / 32768) := by omega
    refine ⟨21, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting21F.meet21_20105 _).1.trans
      (QBDirectMeeting21F.meet21_20105 _).2.symm
  · have hu' : h / 2 = 3772 + 16384 * (h / 2 / 16384) := by omega
    refine ⟨20, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting20A.meet20_3772 _).1.trans
      (QBDirectMeeting20A.meet20_3772 _).2.symm
  · have hu' : h / 2 = 20193 + 32768 * (h / 2 / 32768) := by omega
    refine ⟨21, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting21F.meet21_20193 _).1.trans
      (QBDirectMeeting21F.meet21_20193 _).2.symm
  · have hu' : h / 2 = 3836 + 16384 * (h / 2 / 16384) := by omega
    refine ⟨20, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting20A.meet20_3836 _).1.trans
      (QBDirectMeeting20A.meet20_3836 _).2.symm
  · have hu' : h / 2 = 1801 + 2048 * (h / 2 / 2048) := by omega
    refine ⟨17, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting17.meet17_1801 _).1.trans
      (QBDirectMeeting17.meet17_1801 _).2.symm
  · have hu' : h / 2 = 3850 + 16384 * (h / 2 / 16384) := by omega
    refine ⟨20, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting20A.meet20_3850 _).1.trans
      (QBDirectMeeting20A.meet20_3850 _).2.symm
  · have hu' : h / 2 = 3854 + 8192 * (h / 2 / 8192) := by omega
    refine ⟨19, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting19A.meet19_3854 _).1.trans
      (QBDirectMeeting19A.meet19_3854 _).2.symm
  · have hu' : h / 2 = 3875 + 4096 * (h / 2 / 4096) := by omega
    refine ⟨18, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting18.meet18_3875 _).1.trans
      (QBDirectMeeting18.meet18_3875 _).2.symm
  · have hu' : h / 2 = 3878 + 8192 * (h / 2 / 8192) := by omega
    refine ⟨19, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting19A.meet19_3878 _).1.trans
      (QBDirectMeeting19A.meet19_3878 _).2.symm
  · have hu' : h / 2 = 1980 + 2048 * (h / 2 / 2048) := by omega
    refine ⟨17, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting17.meet17_1980 _).1.trans
      (QBDirectMeeting17.meet17_1980 _).2.symm
  · have hu' : h / 2 = 20425 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22F.meet22_20425 _).1.trans
      (QBDirectMeeting22F.meet22_20425 _).2.symm
  · have hu' : h / 2 = 1998 + 2048 * (h / 2 / 2048) := by omega
    refine ⟨17, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting17.meet17_1998 _).1.trans
      (QBDirectMeeting17.meet17_1998 _).2.symm
  · have hu' : h / 2 = 4073 + 4096 * (h / 2 / 4096) := by omega
    refine ⟨18, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting18.meet18_4073 _).1.trans
      (QBDirectMeeting18.meet18_4073 _).2.symm
  · have hu' : h / 2 = 4099 + 8192 * (h / 2 / 8192) := by omega
    refine ⟨19, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting19A.meet19_4099 _).1.trans
      (QBDirectMeeting19A.meet19_4099 _).2.symm
  · have hu' : h / 2 = 35 + 2048 * (h / 2 / 2048) := by omega
    refine ⟨17, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting17.meet17_35 _).1.trans
      (QBDirectMeeting17.meet17_35 _).2.symm
  · have hu' : h / 2 = 20516 + 32768 * (h / 2 / 32768) := by omega
    refine ⟨21, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting21F.meet21_20516 _).1.trans
      (QBDirectMeeting21F.meet21_20516 _).2.symm
  · have hu' : h / 2 = 20540 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22F.meet22_20540 _).1.trans
      (QBDirectMeeting22F.meet22_20540 _).2.symm
  · have hu' : h / 2 = 89 + 2048 * (h / 2 / 2048) := by omega
    refine ⟨17, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting17.meet17_89 _).1.trans
      (QBDirectMeeting17.meet17_89 _).2.symm
  · have hu' : h / 2 = 4234 + 16384 * (h / 2 / 16384) := by omega
    refine ⟨20, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting20A.meet20_4234 _).1.trans
      (QBDirectMeeting20A.meet20_4234 _).2.symm
  · have hu' : h / 2 = 4321 + 16384 * (h / 2 / 16384) := by omega
    refine ⟨20, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting20A.meet20_4321 _).1.trans
      (QBDirectMeeting20A.meet20_4321 _).2.symm
  · have hu' : h / 2 = 265 + 4096 * (h / 2 / 4096) := by omega
    refine ⟨18, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting18.meet18_265 _).1.trans
      (QBDirectMeeting18.meet18_265 _).2.symm
  · have hu' : h / 2 = 291 + 2048 * (h / 2 / 2048) := by omega
    refine ⟨17, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting17.meet17_291 _).1.trans
      (QBDirectMeeting17.meet17_291 _).2.symm
  · have hu' : h / 2 = 345 + 2048 * (h / 2 / 2048) := by omega
    refine ⟨17, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting17.meet17_345 _).1.trans
      (QBDirectMeeting17.meet17_345 _).2.symm
  · have hu' : h / 2 = 20838 + 32768 * (h / 2 / 32768) := by omega
    refine ⟨21, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting21F.meet21_20838 _).1.trans
      (QBDirectMeeting21F.meet21_20838 _).2.symm
  · have hu' : h / 2 = 419 + 4096 * (h / 2 / 4096) := by omega
    refine ⟨18, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting18.meet18_419 _).1.trans
      (QBDirectMeeting18.meet18_419 _).2.symm
  · have hu' : h / 2 = 4526 + 8192 * (h / 2 / 8192) := by omega
    refine ⟨19, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting19A.meet19_4526 _).1.trans
      (QBDirectMeeting19A.meet19_4526 _).2.symm
  · have hu' : h / 2 = 20937 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22F.meet22_20937 _).1.trans
      (QBDirectMeeting22F.meet22_20937 _).2.symm
  · have hu' : h / 2 = 4558 + 8192 * (h / 2 / 8192) := by omega
    refine ⟨19, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting19A.meet19_4558 _).1.trans
      (QBDirectMeeting19A.meet19_4558 _).2.symm
  · have hu' : h / 2 = 4585 + 16384 * (h / 2 / 16384) := by omega
    refine ⟨20, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting20A.meet20_4585 _).1.trans
      (QBDirectMeeting20A.meet20_4585 _).2.symm
  · have hu' : h / 2 = 21035 + 32768 * (h / 2 / 32768) := by omega
    refine ⟨21, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting21F.meet21_21035 _).1.trans
      (QBDirectMeeting21F.meet21_21035 _).2.symm
  · have hu' : h / 2 = 21059 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22F.meet22_21059 _).1.trans
      (QBDirectMeeting22F.meet22_21059 _).2.symm
  · have hu' : h / 2 = 21219 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22F.meet22_21219 _).1.trans
      (QBDirectMeeting22F.meet22_21219 _).2.symm
  · have hu' : h / 2 = 4883 + 16384 * (h / 2 / 16384) := by omega
    refine ⟨20, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting20A.meet20_4883 _).1.trans
      (QBDirectMeeting20A.meet20_4883 _).2.symm
  · have hu' : h / 2 = 4899 + 8192 * (h / 2 / 8192) := by omega
    refine ⟨19, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting19B.meet19_4899 _).1.trans
      (QBDirectMeeting19B.meet19_4899 _).2.symm
  · have hu' : h / 2 = 5027 + 16384 * (h / 2 / 16384) := by omega
    refine ⟨20, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting20B.meet20_5027 _).1.trans
      (QBDirectMeeting20B.meet20_5027 _).2.symm
  · have hu' : h / 2 = 1059 + 2048 * (h / 2 / 2048) := by omega
    refine ⟨17, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting17.meet17_1059 _).1.trans
      (QBDirectMeeting17.meet17_1059 _).2.symm
  · have hu' : h / 2 = 1113 + 2048 * (h / 2 / 2048) := by omega
    refine ⟨17, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting17.meet17_1113 _).1.trans
      (QBDirectMeeting17.meet17_1113 _).2.symm
  · have hu' : h / 2 = 5267 + 16384 * (h / 2 / 16384) := by omega
    refine ⟨20, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting20B.meet20_5267 _).1.trans
      (QBDirectMeeting20B.meet20_5267 _).2.symm
  · have hu' : h / 2 = 5321 + 8192 * (h / 2 / 8192) := by omega
    refine ⟨19, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting19B.meet19_5321 _).1.trans
      (QBDirectMeeting19B.meet19_5321 _).2.symm
  · have hu' : h / 2 = 21731 + 32768 * (h / 2 / 32768) := by omega
    refine ⟨21, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting21F.meet21_21731 _).1.trans
      (QBDirectMeeting21F.meet21_21731 _).2.symm
  · have hu' : h / 2 = 5401 + 8192 * (h / 2 / 8192) := by omega
    refine ⟨19, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting19B.meet19_5401 _).1.trans
      (QBDirectMeeting19B.meet19_5401 _).2.symm
  · have hu' : h / 2 = 21898 + 32768 * (h / 2 / 32768) := by omega
    refine ⟨21, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting21F.meet21_21898 _).1.trans
      (QBDirectMeeting21F.meet21_21898 _).2.symm
  · have hu' : h / 2 = 21923 + 32768 * (h / 2 / 32768) := by omega
    refine ⟨21, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting21F.meet21_21923 _).1.trans
      (QBDirectMeeting21F.meet21_21923 _).2.symm
  · have hu' : h / 2 = 1468 + 4096 * (h / 2 / 4096) := by omega
    refine ⟨18, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting18.meet18_1468 _).1.trans
      (QBDirectMeeting18.meet18_1468 _).2.symm
  · have hu' : h / 2 = 5593 + 8192 * (h / 2 / 8192) := by omega
    refine ⟨19, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting19B.meet19_5593 _).1.trans
      (QBDirectMeeting19B.meet19_5593 _).2.symm
  · have hu' : h / 2 = 5671 + 16384 * (h / 2 / 16384) := by omega
    refine ⟨20, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting20B.meet20_5671 _).1.trans
      (QBDirectMeeting20B.meet20_5671 _).2.symm
  · have hu' : h / 2 = 5723 + 8192 * (h / 2 / 8192) := by omega
    refine ⟨19, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting19B.meet19_5723 _).1.trans
      (QBDirectMeeting19B.meet19_5723 _).2.symm
  · have hu' : h / 2 = 5838 + 16384 * (h / 2 / 16384) := by omega
    refine ⟨20, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting20B.meet20_5838 _).1.trans
      (QBDirectMeeting20B.meet20_5838 _).2.symm
  · have hu' : h / 2 = 5872 + 8192 * (h / 2 / 8192) := by omega
    refine ⟨19, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting19B.meet19_5872 _).1.trans
      (QBDirectMeeting19B.meet19_5872 _).2.symm
  · have hu' : h / 2 = 1801 + 2048 * (h / 2 / 2048) := by omega
    refine ⟨17, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting17.meet17_1801 _).1.trans
      (QBDirectMeeting17.meet17_1801 _).2.symm
  · have hu' : h / 2 = 5902 + 16384 * (h / 2 / 16384) := by omega
    refine ⟨20, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting20B.meet20_5902 _).1.trans
      (QBDirectMeeting20B.meet20_5902 _).2.symm
  · have hu' : h / 2 = 1881 + 4096 * (h / 2 / 4096) := by omega
    refine ⟨18, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting18.meet18_1881 _).1.trans
      (QBDirectMeeting18.meet18_1881 _).2.symm
  · have hu' : h / 2 = 22444 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22F.meet22_22444 _).1.trans
      (QBDirectMeeting22F.meet22_22444 _).2.symm
  · have hu' : h / 2 = 22446 + 32768 * (h / 2 / 32768) := by omega
    refine ⟨21, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting21F.meet21_22446 _).1.trans
      (QBDirectMeeting21F.meet21_22446 _).2.symm
  · have hu' : h / 2 = 1980 + 2048 * (h / 2 / 2048) := by omega
    refine ⟨17, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting17.meet17_1980 _).1.trans
      (QBDirectMeeting17.meet17_1980 _).2.symm
  · have hu' : h / 2 = 1998 + 2048 * (h / 2 / 2048) := by omega
    refine ⟨17, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting17.meet17_1998 _).1.trans
      (QBDirectMeeting17.meet17_1998 _).2.symm
  · have hu' : h / 2 = 6147 + 16384 * (h / 2 / 16384) := by omega
    refine ⟨20, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting20B.meet20_6147 _).1.trans
      (QBDirectMeeting20B.meet20_6147 _).2.symm
  · have hu' : h / 2 = 35 + 2048 * (h / 2 / 2048) := by omega
    refine ⟨17, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting17.meet17_35 _).1.trans
      (QBDirectMeeting17.meet17_35 _).2.symm
  · have hu' : h / 2 = 6209 + 16384 * (h / 2 / 16384) := by omega
    refine ⟨20, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting20B.meet20_6209 _).1.trans
      (QBDirectMeeting20B.meet20_6209 _).2.symm
  · have hu' : h / 2 = 89 + 2048 * (h / 2 / 2048) := by omega
    refine ⟨17, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting17.meet17_89 _).1.trans
      (QBDirectMeeting17.meet17_89 _).2.symm
  · have hu' : h / 2 = 6282 + 8192 * (h / 2 / 8192) := by omega
    refine ⟨19, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting19B.meet19_6282 _).1.trans
      (QBDirectMeeting19B.meet19_6282 _).2.symm
  · have hu' : h / 2 = 6310 + 16384 * (h / 2 / 16384) := by omega
    refine ⟨20, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting20B.meet20_6310 _).1.trans
      (QBDirectMeeting20B.meet20_6310 _).2.symm
  · have hu' : h / 2 = 6335 + 16384 * (h / 2 / 16384) := by omega
    refine ⟨20, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting20B.meet20_6335 _).1.trans
      (QBDirectMeeting20B.meet20_6335 _).2.symm
  · have hu' : h / 2 = 22777 + 32768 * (h / 2 / 32768) := by omega
    refine ⟨21, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting21F.meet21_22777 _).1.trans
      (QBDirectMeeting21F.meet21_22777 _).2.symm
  · have hu' : h / 2 = 291 + 2048 * (h / 2 / 2048) := by omega
    refine ⟨17, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting17.meet17_291 _).1.trans
      (QBDirectMeeting17.meet17_291 _).2.symm
  · have hu' : h / 2 = 6436 + 16384 * (h / 2 / 16384) := by omega
    refine ⟨20, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting20B.meet20_6436 _).1.trans
      (QBDirectMeeting20B.meet20_6436 _).2.symm
  · have hu' : h / 2 = 345 + 2048 * (h / 2 / 2048) := by omega
    refine ⟨17, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting17.meet17_345 _).1.trans
      (QBDirectMeeting17.meet17_345 _).2.symm
  · have hu' : h / 2 = 22954 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22G.meet22_22954 _).1.trans
      (QBDirectMeeting22G.meet22_22954 _).2.symm
  · have hu' : h / 2 = 2521 + 4096 * (h / 2 / 4096) := by omega
    refine ⟨18, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting18.meet18_2521 _).1.trans
      (QBDirectMeeting18.meet18_2521 _).2.symm
  · have hu' : h / 2 = 23082 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22G.meet22_23082 _).1.trans
      (QBDirectMeeting22G.meet22_23082 _).2.symm
  · have hu' : h / 2 = 23161 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22G.meet22_23161 _).1.trans
      (QBDirectMeeting22G.meet22_23161 _).2.symm
  · have hu' : h / 2 = 23183 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22G.meet22_23183 _).1.trans
      (QBDirectMeeting22G.meet22_23183 _).2.symm
  · have hu' : h / 2 = 23262 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22G.meet22_23262 _).1.trans
      (QBDirectMeeting22G.meet22_23262 _).2.symm
  · have hu' : h / 2 = 6945 + 8192 * (h / 2 / 8192) := by omega
    refine ⟨19, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting19B.meet19_6945 _).1.trans
      (QBDirectMeeting19B.meet19_6945 _).2.symm
  · have hu' : h / 2 = 23353 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22G.meet22_23353 _).1.trans
      (QBDirectMeeting22G.meet22_23353 _).2.symm
  · have hu' : h / 2 = 23518 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22G.meet22_23518 _).1.trans
      (QBDirectMeeting22G.meet22_23518 _).2.symm
  · have hu' : h / 2 = 7145 + 8192 * (h / 2 / 8192) := by omega
    refine ⟨19, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting19B.meet19_7145 _).1.trans
      (QBDirectMeeting19B.meet19_7145 _).2.symm
  · have hu' : h / 2 = 23555 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22G.meet22_23555 _).1.trans
      (QBDirectMeeting22G.meet22_23555 _).2.symm
  · have hu' : h / 2 = 1059 + 2048 * (h / 2 / 2048) := by omega
    refine ⟨17, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting17.meet17_1059 _).1.trans
      (QBDirectMeeting17.meet17_1059 _).2.symm
  · have hu' : h / 2 = 23609 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22G.meet22_23609 _).1.trans
      (QBDirectMeeting22G.meet22_23609 _).2.symm
  · have hu' : h / 2 = 1113 + 2048 * (h / 2 / 2048) := by omega
    refine ⟨17, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting17.meet17_1113 _).1.trans
      (QBDirectMeeting17.meet17_1113 _).2.symm
  · have hu' : h / 2 = 23695 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22G.meet22_23695 _).1.trans
      (QBDirectMeeting22G.meet22_23695 _).2.symm
  · have hu' : h / 2 = 7315 + 8192 * (h / 2 / 8192) := by omega
    refine ⟨19, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting19B.meet19_7315 _).1.trans
      (QBDirectMeeting19B.meet19_7315 _).2.symm
  · have hu' : h / 2 = 23705 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22G.meet22_23705 _).1.trans
      (QBDirectMeeting22G.meet22_23705 _).2.symm
  · have hu' : h / 2 = 3297 + 4096 * (h / 2 / 4096) := by omega
    refine ⟨18, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting18.meet18_3297 _).1.trans
      (QBDirectMeeting18.meet18_3297 _).2.symm
  · have hu' : h / 2 = 7395 + 8192 * (h / 2 / 8192) := by omega
    refine ⟨19, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting19B.meet19_7395 _).1.trans
      (QBDirectMeeting19B.meet19_7395 _).2.symm
  · have hu' : h / 2 = 23806 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22G.meet22_23806 _).1.trans
      (QBDirectMeeting22G.meet22_23806 _).2.symm
  · have hu' : h / 2 = 7433 + 8192 * (h / 2 / 8192) := by omega
    refine ⟨19, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting19B.meet19_7433 _).1.trans
      (QBDirectMeeting19B.meet19_7433 _).2.symm
  · have hu' : h / 2 = 7587 + 8192 * (h / 2 / 8192) := by omega
    refine ⟨19, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting19B.meet19_7587 _).1.trans
      (QBDirectMeeting19B.meet19_7587 _).2.symm
  · have hu' : h / 2 = 3502 + 4096 * (h / 2 / 4096) := by omega
    refine ⟨18, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting18.meet18_3502 _).1.trans
      (QBDirectMeeting18.meet18_3502 _).2.symm
  · have hu' : h / 2 = 3534 + 4096 * (h / 2 / 4096) := by omega
    refine ⟨18, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting18.meet18_3534 _).1.trans
      (QBDirectMeeting18.meet18_3534 _).2.symm
  · have hu' : h / 2 = 24127 + 32768 * (h / 2 / 32768) := by omega
    refine ⟨21, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting21F.meet21_24127 _).1.trans
      (QBDirectMeeting21F.meet21_24127 _).2.symm
  · have hu' : h / 2 = 7771 + 16384 * (h / 2 / 16384) := by omega
    refine ⟨20, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting20B.meet20_7771 _).1.trans
      (QBDirectMeeting20B.meet20_7771 _).2.symm
  · have hu' : h / 2 = 24163 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22G.meet22_24163 _).1.trans
      (QBDirectMeeting22G.meet22_24163 _).2.symm
  · have hu' : h / 2 = 7817 + 16384 * (h / 2 / 16384) := by omega
    refine ⟨20, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting20B.meet20_7817 _).1.trans
      (QBDirectMeeting20B.meet20_7817 _).2.symm
  · have hu' : h / 2 = 7833 + 16384 * (h / 2 / 16384) := by omega
    refine ⟨20, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting20B.meet20_7833 _).1.trans
      (QBDirectMeeting20B.meet20_7833 _).2.symm
  · have hu' : h / 2 = 24270 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22G.meet22_24270 _).1.trans
      (QBDirectMeeting22G.meet22_24270 _).2.symm
  · have hu' : h / 2 = 24281 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22G.meet22_24281 _).1.trans
      (QBDirectMeeting22G.meet22_24281 _).2.symm
  · have hu' : h / 2 = 7920 + 16384 * (h / 2 / 16384) := by omega
    refine ⟨20, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting20B.meet20_7920 _).1.trans
      (QBDirectMeeting20B.meet20_7920 _).2.symm
  · have hu' : h / 2 = 7934 + 16384 * (h / 2 / 16384) := by omega
    refine ⟨20, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting20B.meet20_7934 _).1.trans
      (QBDirectMeeting20B.meet20_7934 _).2.symm
  · have hu' : h / 2 = 1801 + 2048 * (h / 2 / 2048) := by omega
    refine ⟨17, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting17.meet17_1801 _).1.trans
      (QBDirectMeeting17.meet17_1801 _).2.symm
  · have hu' : h / 2 = 24330 + 32768 * (h / 2 / 32768) := by omega
    refine ⟨21, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting21G.meet21_24330 _).1.trans
      (QBDirectMeeting21G.meet21_24330 _).2.symm
  · have hu' : h / 2 = 24353 + 32768 * (h / 2 / 32768) := by omega
    refine ⟨21, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting21G.meet21_24353 _).1.trans
      (QBDirectMeeting21G.meet21_24353 _).2.symm
  · have hu' : h / 2 = 3875 + 4096 * (h / 2 / 4096) := by omega
    refine ⟨18, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting18.meet18_3875 _).1.trans
      (QBDirectMeeting18.meet18_3875 _).2.symm
  · have hu' : h / 2 = 1980 + 2048 * (h / 2 / 2048) := by omega
    refine ⟨17, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting17.meet17_1980 _).1.trans
      (QBDirectMeeting17.meet17_1980 _).2.symm
  · have hu' : h / 2 = 1998 + 2048 * (h / 2 / 2048) := by omega
    refine ⟨17, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting17.meet17_1998 _).1.trans
      (QBDirectMeeting17.meet17_1998 _).2.symm
  · have hu' : h / 2 = 4073 + 4096 * (h / 2 / 4096) := by omega
    refine ⟨18, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting18.meet18_4073 _).1.trans
      (QBDirectMeeting18.meet18_4073 _).2.symm
  · have hu' : h / 2 = 35 + 2048 * (h / 2 / 2048) := by omega
    refine ⟨17, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting17.meet17_35 _).1.trans
      (QBDirectMeeting17.meet17_35 _).2.symm
  · have hu' : h / 2 = 89 + 2048 * (h / 2 / 2048) := by omega
    refine ⟨17, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting17.meet17_89 _).1.trans
      (QBDirectMeeting17.meet17_89 _).2.symm
  · have hu' : h / 2 = 24714 + 32768 * (h / 2 / 32768) := by omega
    refine ⟨21, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting21G.meet21_24714 _).1.trans
      (QBDirectMeeting21G.meet21_24714 _).2.symm
  · have hu' : h / 2 = 265 + 4096 * (h / 2 / 4096) := by omega
    refine ⟨18, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting18.meet18_265 _).1.trans
      (QBDirectMeeting18.meet18_265 _).2.symm
  · have hu' : h / 2 = 24857 + 32768 * (h / 2 / 32768) := by omega
    refine ⟨21, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting21G.meet21_24857 _).1.trans
      (QBDirectMeeting21G.meet21_24857 _).2.symm
  · have hu' : h / 2 = 291 + 2048 * (h / 2 / 2048) := by omega
    refine ⟨17, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting17.meet17_291 _).1.trans
      (QBDirectMeeting17.meet17_291 _).2.symm
  · have hu' : h / 2 = 345 + 2048 * (h / 2 / 2048) := by omega
    refine ⟨17, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting17.meet17_345 _).1.trans
      (QBDirectMeeting17.meet17_345 _).2.symm
  · have hu' : h / 2 = 24933 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22H.meet22_24933 _).1.trans
      (QBDirectMeeting22H.meet22_24933 _).2.symm
  · have hu' : h / 2 = 8550 + 16384 * (h / 2 / 16384) := by omega
    refine ⟨20, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting20C.meet20_8550 _).1.trans
      (QBDirectMeeting20C.meet20_8550 _).2.symm
  · have hu' : h / 2 = 24993 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22H.meet22_24993 _).1.trans
      (QBDirectMeeting22H.meet22_24993 _).2.symm
  · have hu' : h / 2 = 419 + 4096 * (h / 2 / 4096) := by omega
    refine ⟨18, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting18.meet18_419 _).1.trans
      (QBDirectMeeting18.meet18_419 _).2.symm
  · have hu' : h / 2 = 8636 + 16384 * (h / 2 / 16384) := by omega
    refine ⟨20, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting20C.meet20_8636 _).1.trans
      (QBDirectMeeting20C.meet20_8636 _).2.symm
  · have hu' : h / 2 = 25067 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22H.meet22_25067 _).1.trans
      (QBDirectMeeting22H.meet22_25067 _).2.symm
  · have hu' : h / 2 = 521 + 8192 * (h / 2 / 8192) := by omega
    refine ⟨19, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting19A.meet19_521 _).1.trans
      (QBDirectMeeting19A.meet19_521 _).2.symm
  · have hu' : h / 2 = 8747 + 16384 * (h / 2 / 16384) := by omega
    refine ⟨20, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting20C.meet20_8747 _).1.trans
      (QBDirectMeeting20C.meet20_8747 _).2.symm
  · have hu' : h / 2 = 25172 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22H.meet22_25172 _).1.trans
      (QBDirectMeeting22H.meet22_25172 _).2.symm
  · have hu' : h / 2 = 606 + 8192 * (h / 2 / 8192) := by omega
    refine ⟨19, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting19A.meet19_606 _).1.trans
      (QBDirectMeeting19A.meet19_606 _).2.symm
  · have hu' : h / 2 = 25226 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22H.meet22_25226 _).1.trans
      (QBDirectMeeting22H.meet22_25226 _).2.symm
  · have hu' : h / 2 = 25278 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22H.meet22_25278 _).1.trans
      (QBDirectMeeting22H.meet22_25278 _).2.symm
  · have hu' : h / 2 = 25377 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22H.meet22_25377 _).1.trans
      (QBDirectMeeting22H.meet22_25377 _).2.symm
  · have hu' : h / 2 = 25436 + 32768 * (h / 2 / 32768) := by omega
    refine ⟨21, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting21G.meet21_25436 _).1.trans
      (QBDirectMeeting21G.meet21_25436 _).2.symm
  · have hu' : h / 2 = 9101 + 16384 * (h / 2 / 16384) := by omega
    refine ⟨20, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting20C.meet20_9101 _).1.trans
      (QBDirectMeeting20C.meet20_9101 _).2.symm

end CollatzConjecture.PaidSourceEmpty22B
