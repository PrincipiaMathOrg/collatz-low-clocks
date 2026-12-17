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
# Paid / Source-empty t = 22 assembly part A: 277 h-classes

lean-e, 2026-12-16. Part A of PaidSourceEmpty22 (1383 h-classes
2u mod131072, u merged-by-22 mod65536; certificate n-fd309b2d65,
completeness script-only). Consumer: PaidSourceEmpty22 final.
-/

namespace CollatzConjecture.PaidSourceEmpty22A

open CollatzConjecture.PaidSourceEmpty

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
theorem merged22a_of_mod {h : ℕ}
    (hh : h % 131072 = 70 ∨
      h % 131072 = 178 ∨
      h % 131072 = 294 ∨
      h % 131072 = 530 ∨
      h % 131072 = 568 ∨
      h % 131072 = 582 ∨
      h % 131072 = 668 ∨
      h % 131072 = 690 ∨
      h % 131072 = 834 ∨
      h % 131072 = 838 ∨
      h % 131072 = 982 ∨
      h % 131072 = 988 ∨
      h % 131072 = 1042 ∨
      h % 131072 = 1050 ∨
      h % 131072 = 1158 ∨
      h % 131072 = 1212 ∨
      h % 131072 = 1240 ∨
      h % 131072 = 1490 ∨
      h % 131072 = 1504 ∨
      h % 131072 = 1574 ∨
      h % 131072 = 1602 ∨
      h % 131072 = 1714 ∨
      h % 131072 = 1720 ∨
      h % 131072 = 2118 ∨
      h % 131072 = 2150 ∨
      h % 131072 = 2226 ∨
      h % 131072 = 2342 ∨
      h % 131072 = 2626 ∨
      h % 131072 = 2686 ∨
      h % 131072 = 2750 ∨
      h % 131072 = 2930 ∨
      h % 131072 = 2936 ∨
      h % 131072 = 3078 ∨
      h % 131072 = 3150 ∨
      h % 131072 = 3198 ∨
      h % 131072 = 3270 ∨
      h % 131072 = 3576 ∨
      h % 131072 = 3602 ∨
      h % 131072 = 3762 ∨
      h % 131072 = 3960 ∨
      h % 131072 = 3988 ∨
      h % 131072 = 3996 ∨
      h % 131072 = 4102 ∨
      h % 131072 = 4122 ∨
      h % 131072 = 4166 ∨
      h % 131072 = 4274 ∨
      h % 131072 = 4406 ∨
      h % 131072 = 4478 ∨
      h % 131072 = 4546 ∨
      h % 131072 = 4678 ∨
      h % 131072 = 4680 ∨
      h % 131072 = 4786 ∨
      h % 131072 = 4984 ∨
      h % 131072 = 5042 ∨
      h % 131072 = 5138 ∨
      h % 131072 = 5308 ∨
      h % 131072 = 5810 ∨
      h % 131072 = 5914 ∨
      h % 131072 = 6050 ∨
      h % 131072 = 6162 ∨
      h % 131072 = 6214 ∨
      h % 131072 = 6230 ∨
      h % 131072 = 6296 ∨
      h % 131072 = 6322 ∨
      h % 131072 = 6424 ∨
      h % 131072 = 6594 ∨
      h % 131072 = 6962 ∨
      h % 131072 = 7004 ∨
      h % 131072 = 7068 ∨
      h % 131072 = 7164 ∨
      h % 131072 = 7474 ∨
      h % 131072 = 7544 ∨
      h % 131072 = 7606 ∨
      h % 131072 = 7648 ∨
      h % 131072 = 7672 ∨
      h % 131072 = 7676 ∨
      h % 131072 = 7698 ∨
      h % 131072 = 7700 ∨
      h % 131072 = 7708 ∨
      h % 131072 = 7750 ∨
      h % 131072 = 7756 ∨
      h % 131072 = 7962 ∨
      h % 131072 = 8056 ∨
      h % 131072 = 8092 ∨
      h % 131072 = 8118 ∨
      h % 131072 = 8146 ∨
      h % 131072 = 8198 ∨
      h % 131072 = 8262 ∨
      h % 131072 = 8370 ∨
      h % 131072 = 8434 ∨
      h % 131072 = 8468 ∨
      h % 131072 = 8642 ∨
      h % 131072 = 8722 ∨
      h % 131072 = 8774 ∨
      h % 131072 = 8860 ∨
      h % 131072 = 8882 ∨
      h % 131072 = 8966 ∨
      h % 131072 = 9030 ∨
      h % 131072 = 9046 ∨
      h % 131072 = 9052 ∨
      h % 131072 = 9116 ∨
      h % 131072 = 9170 ∨
      h % 131072 = 9586 ∨
      h % 131072 = 9718 ∨
      h % 131072 = 9766 ∨
      h % 131072 = 9798 ∨
      h % 131072 = 9906 ∨
      h % 131072 = 10054 ∨
      h % 131072 = 10194 ∨
      h % 131072 = 10310 ∨
      h % 131072 = 10418 ∨
      h % 131072 = 10534 ∨
      h % 131072 = 10556 ∨
      h % 131072 = 10642 ∨
      h % 131072 = 10770 ∨
      h % 131072 = 10778 ∨
      h % 131072 = 10802 ∨
      h % 131072 = 10932 ∨
      h % 131072 = 10950 ∨
      h % 131072 = 11122 ∨
      h % 131072 = 11128 ∨
      h % 131072 = 11186 ∨
      h % 131072 = 11330 ∨
      h % 131072 = 11342 ∨
      h % 131072 = 11446 ∨
      h % 131072 = 11462 ∨
      h % 131072 = 11676 ∨
      h % 131072 = 11714 ∨
      h % 131072 = 11744 ∨
      h % 131072 = 11794 ∨
      h % 131072 = 11804 ∨
      h % 131072 = 11954 ∨
      h % 131072 = 11970 ∨
      h % 131072 = 12152 ∨
      h % 131072 = 12188 ∨
      h % 131072 = 12294 ∨
      h % 131072 = 12314 ∨
      h % 131072 = 12354 ∨
      h % 131072 = 12358 ∨
      h % 131072 = 12418 ∨
      h % 131072 = 12466 ∨
      h % 131072 = 12564 ∨
      h % 131072 = 12598 ∨
      h % 131072 = 12620 ∨
      h % 131072 = 12670 ∨
      h % 131072 = 12690 ∨
      h % 131072 = 12870 ∨
      h % 131072 = 12872 ∨
      h % 131072 = 12978 ∨
      h % 131072 = 13094 ∨
      h % 131072 = 13204 ∨
      h % 131072 = 13212 ∨
      h % 131072 = 13234 ∨
      h % 131072 = 13522 ∨
      h % 131072 = 13566 ∨
      h % 131072 = 13818 ∨
      h % 131072 = 13852 ∨
      h % 131072 = 13890 ∨
      h % 131072 = 13900 ∨
      h % 131072 = 14290 ∨
      h % 131072 = 14406 ∨
      h % 131072 = 14514 ∨
      h % 131072 = 14520 ∨
      h % 131072 = 14630 ∨
      h % 131072 = 14786 ∨
      h % 131072 = 14790 ∨
      h % 131072 = 14866 ∨
      h % 131072 = 14934 ∨
      h % 131072 = 15174 ∨
      h % 131072 = 15196 ∨
      h % 131072 = 15260 ∨
      h % 131072 = 15300 ∨
      h % 131072 = 15542 ∨
      h % 131072 = 15634 ∨
      h % 131072 = 15666 ∨
      h % 131072 = 15840 ∨
      h % 131072 = 15868 ∨
      h % 131072 = 15870 ∨
      h % 131072 = 15890 ∨
      h % 131072 = 15942 ∨
      h % 131072 = 16248 ∨
      h % 131072 = 16284 ∨
      h % 131072 = 16338 ∨
      h % 131072 = 16454 ∨
      h % 131072 = 16562 ∨
      h % 131072 = 16678 ∨
      h % 131072 = 16850 ∨
      h % 131072 = 16914 ∨
      h % 131072 = 16966 ∨
      h % 131072 = 17074 ∨
      h % 131072 = 17100 ∨
      h % 131072 = 17222 ∨
      h % 131072 = 17272 ∨
      h % 131072 = 17362 ∨
      h % 131072 = 17372 ∨
      h % 131072 = 17426 ∨
      h % 131072 = 17494 ∨
      h % 131072 = 17510 ∨
      h % 131072 = 17590 ∨
      h % 131072 = 17596 ∨
      h % 131072 = 17958 ∨
      h % 131072 = 18202 ∨
      h % 131072 = 18386 ∨
      h % 131072 = 18502 ∨
      h % 131072 = 18610 ∨
      h % 131072 = 18726 ∨
      h % 131072 = 18886 ∨
      h % 131072 = 18962 ∨
      h % 131072 = 19020 ∨
      h % 131072 = 19270 ∨
      h % 131072 = 19320 ∨
      h % 131072 = 19534 ∨
      h % 131072 = 19582 ∨
      h % 131072 = 19680 ∨
      h % 131072 = 19782 ∨
      h % 131072 = 19960 ∨
      h % 131072 = 19986 ∨
      h % 131072 = 20044 ∨
      h % 131072 = 20146 ∨
      h % 131072 = 20344 ∨
      h % 131072 = 20380 ∨
      h % 131072 = 20466 ∨
      h % 131072 = 20550 ∨
      h % 131072 = 20658 ∨
      h % 131072 = 20742 ∨
      h % 131072 = 20862 ∨
      h % 131072 = 20930 ∨
      h % 131072 = 21062 ∨
      h % 131072 = 21064 ∨
      h % 131072 = 21170 ∨
      h % 131072 = 21254 ∨
      h % 131072 = 21340 ∨
      h % 131072 = 21368 ∨
      h % 131072 = 21404 ∨
      h % 131072 = 21426 ∨
      h % 131072 = 22086 ∨
      h % 131072 = 22146 ∨
      h % 131072 = 22162 ∨
      h % 131072 = 22172 ∨
      h % 131072 = 22194 ∨
      h % 131072 = 22298 ∨
      h % 131072 = 22342 ∨
      h % 131072 = 22450 ∨
      h % 131072 = 22460 ∨
      h % 131072 = 22598 ∨
      h % 131072 = 22642 ∨
      h % 131072 = 22706 ∨
      h % 131072 = 22712 ∨
      h % 131072 = 22930 ∨
      h % 131072 = 22978 ∨
      h % 131072 = 23132 ∨
      h % 131072 = 23346 ∨
      h % 131072 = 23388 ∨
      h % 131072 = 23452 ∨
      h % 131072 = 23490 ∨
      h % 131072 = 23548 ∨
      h % 131072 = 23678 ∨
      h % 131072 = 23740 ∨
      h % 131072 = 23858 ∨
      h % 131072 = 24002 ∨
      h % 131072 = 24032 ∨
      h % 131072 = 24060 ∨
      h % 131072 = 24082 ∨
      h % 131072 = 24092 ∨
      h % 131072 = 24134 ∨
      h % 131072 = 24140 ∨
      h % 131072 = 24440 ∨
      h % 131072 = 24476 ∨
      h % 131072 = 24530 ∨
      h % 131072 = 24582 ∨
      h % 131072 = 24646 ∨
      h % 131072 = 24696 ∨
      h % 131072 = 24706 ∨
      h % 131072 = 24754 ∨
      h % 131072 = 24908 ∨
      h % 131072 = 25106 ∨
      h % 131072 = 25158) :
    OriginalPaidRayResidual.Merged (82 + 288 * h) := by
  have hpar : 82 + 288 * h = 82 + 576 * (h / 2) := by omega
  rcases hh with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1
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
  · have hu' : h / 2 = 147 + 32768 * (h / 2 / 32768) := by omega
    refine ⟨21, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting21A.meet21_147 _).1.trans
      (QBDirectMeeting21A.meet21_147 _).2.symm
  · have hu' : h / 2 = 265 + 4096 * (h / 2 / 4096) := by omega
    refine ⟨18, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting18.meet18_265 _).1.trans
      (QBDirectMeeting18.meet18_265 _).2.symm
  · have hu' : h / 2 = 284 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22A.meet22_284 _).1.trans
      (QBDirectMeeting22A.meet22_284 _).2.symm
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
  · have hu' : h / 2 = 417 + 32768 * (h / 2 / 32768) := by omega
    refine ⟨21, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting21A.meet21_417 _).1.trans
      (QBDirectMeeting21A.meet21_417 _).2.symm
  · have hu' : h / 2 = 419 + 4096 * (h / 2 / 4096) := by omega
    refine ⟨18, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting18.meet18_419 _).1.trans
      (QBDirectMeeting18.meet18_419 _).2.symm
  · have hu' : h / 2 = 491 + 32768 * (h / 2 / 32768) := by omega
    refine ⟨21, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting21A.meet21_491 _).1.trans
      (QBDirectMeeting21A.meet21_491 _).2.symm
  · have hu' : h / 2 = 494 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22A.meet22_494 _).1.trans
      (QBDirectMeeting22A.meet22_494 _).2.symm
  · have hu' : h / 2 = 521 + 8192 * (h / 2 / 8192) := by omega
    refine ⟨19, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting19A.meet19_521 _).1.trans
      (QBDirectMeeting19A.meet19_521 _).2.symm
  · have hu' : h / 2 = 525 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22A.meet22_525 _).1.trans
      (QBDirectMeeting22A.meet22_525 _).2.symm
  · have hu' : h / 2 = 579 + 16384 * (h / 2 / 16384) := by omega
    refine ⟨20, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting20A.meet20_579 _).1.trans
      (QBDirectMeeting20A.meet20_579 _).2.symm
  · have hu' : h / 2 = 606 + 8192 * (h / 2 / 8192) := by omega
    refine ⟨19, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting19A.meet19_606 _).1.trans
      (QBDirectMeeting19A.meet19_606 _).2.symm
  · have hu' : h / 2 = 620 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22A.meet22_620 _).1.trans
      (QBDirectMeeting22A.meet22_620 _).2.symm
  · have hu' : h / 2 = 745 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22A.meet22_745 _).1.trans
      (QBDirectMeeting22A.meet22_745 _).2.symm
  · have hu' : h / 2 = 752 + 32768 * (h / 2 / 32768) := by omega
    refine ⟨21, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting21A.meet21_752 _).1.trans
      (QBDirectMeeting21A.meet21_752 _).2.symm
  · have hu' : h / 2 = 787 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22A.meet22_787 _).1.trans
      (QBDirectMeeting22A.meet22_787 _).2.symm
  · have hu' : h / 2 = 801 + 32768 * (h / 2 / 32768) := by omega
    refine ⟨21, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting21A.meet21_801 _).1.trans
      (QBDirectMeeting21A.meet21_801 _).2.symm
  · have hu' : h / 2 = 857 + 16384 * (h / 2 / 16384) := by omega
    refine ⟨20, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting20A.meet20_857 _).1.trans
      (QBDirectMeeting20A.meet20_857 _).2.symm
  · have hu' : h / 2 = 860 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22A.meet22_860 _).1.trans
      (QBDirectMeeting22A.meet22_860 _).2.symm
  · have hu' : h / 2 = 1059 + 2048 * (h / 2 / 2048) := by omega
    refine ⟨17, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting17.meet17_1059 _).1.trans
      (QBDirectMeeting17.meet17_1059 _).2.symm
  · have hu' : h / 2 = 1075 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22A.meet22_1075 _).1.trans
      (QBDirectMeeting22A.meet22_1075 _).2.symm
  · have hu' : h / 2 = 1113 + 2048 * (h / 2 / 2048) := by omega
    refine ⟨17, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting17.meet17_1113 _).1.trans
      (QBDirectMeeting17.meet17_1113 _).2.symm
  · have hu' : h / 2 = 1171 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22A.meet22_1171 _).1.trans
      (QBDirectMeeting22A.meet22_1171 _).2.symm
  · have hu' : h / 2 = 1313 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22A.meet22_1313 _).1.trans
      (QBDirectMeeting22A.meet22_1313 _).2.symm
  · have hu' : h / 2 = 1343 + 32768 * (h / 2 / 32768) := by omega
    refine ⟨21, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting21A.meet21_1343 _).1.trans
      (QBDirectMeeting21A.meet21_1343 _).2.symm
  · have hu' : h / 2 = 1375 + 32768 * (h / 2 / 32768) := by omega
    refine ⟨21, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting21A.meet21_1375 _).1.trans
      (QBDirectMeeting21A.meet21_1375 _).2.symm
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
  · have hu' : h / 2 = 1539 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22A.meet22_1539 _).1.trans
      (QBDirectMeeting22A.meet22_1539 _).2.symm
  · have hu' : h / 2 = 1575 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22A.meet22_1575 _).1.trans
      (QBDirectMeeting22A.meet22_1575 _).2.symm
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
  · have hu' : h / 2 = 1994 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22A.meet22_1994 _).1.trans
      (QBDirectMeeting22A.meet22_1994 _).2.symm
  · have hu' : h / 2 = 1998 + 2048 * (h / 2 / 2048) := by omega
    refine ⟨17, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting17.meet17_1998 _).1.trans
      (QBDirectMeeting17.meet17_1998 _).2.symm
  · have hu' : h / 2 = 2051 + 32768 * (h / 2 / 32768) := by omega
    refine ⟨21, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting21A.meet21_2051 _).1.trans
      (QBDirectMeeting21A.meet21_2051 _).2.symm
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
  · have hu' : h / 2 = 89 + 2048 * (h / 2 / 2048) := by omega
    refine ⟨17, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting17.meet17_89 _).1.trans
      (QBDirectMeeting17.meet17_89 _).2.symm
  · have hu' : h / 2 = 2203 + 16384 * (h / 2 / 16384) := by omega
    refine ⟨20, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting20A.meet20_2203 _).1.trans
      (QBDirectMeeting20A.meet20_2203 _).2.symm
  · have hu' : h / 2 = 2239 + 32768 * (h / 2 / 32768) := by omega
    refine ⟨21, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting21A.meet21_2239 _).1.trans
      (QBDirectMeeting21A.meet21_2239 _).2.symm
  · have hu' : h / 2 = 2273 + 8192 * (h / 2 / 8192) := by omega
    refine ⟨19, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting19A.meet19_2273 _).1.trans
      (QBDirectMeeting19A.meet19_2273 _).2.symm
  · have hu' : h / 2 = 291 + 2048 * (h / 2 / 2048) := by omega
    refine ⟨17, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting17.meet17_291 _).1.trans
      (QBDirectMeeting17.meet17_291 _).2.symm
  · have hu' : h / 2 = 2340 + 32768 * (h / 2 / 32768) := by omega
    refine ⟨21, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting21A.meet21_2340 _).1.trans
      (QBDirectMeeting21A.meet21_2340 _).2.symm
  · have hu' : h / 2 = 345 + 2048 * (h / 2 / 2048) := by omega
    refine ⟨17, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting17.meet17_345 _).1.trans
      (QBDirectMeeting17.meet17_345 _).2.symm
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
  · have hu' : h / 2 = 2569 + 32768 * (h / 2 / 32768) := by omega
    refine ⟨21, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting21A.meet21_2569 _).1.trans
      (QBDirectMeeting21A.meet21_2569 _).2.symm
  · have hu' : h / 2 = 2654 + 16384 * (h / 2 / 16384) := by omega
    refine ⟨20, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting20A.meet20_2654 _).1.trans
      (QBDirectMeeting20A.meet20_2654 _).2.symm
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
  · have hu' : h / 2 = 3025 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22A.meet22_3025 _).1.trans
      (QBDirectMeeting22A.meet22_3025 _).2.symm
  · have hu' : h / 2 = 3081 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22A.meet22_3081 _).1.trans
      (QBDirectMeeting22A.meet22_3081 _).2.symm
  · have hu' : h / 2 = 1059 + 2048 * (h / 2 / 2048) := by omega
    refine ⟨17, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting17.meet17_1059 _).1.trans
      (QBDirectMeeting17.meet17_1059 _).2.symm
  · have hu' : h / 2 = 3115 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22B.meet22_3115 _).1.trans
      (QBDirectMeeting22B.meet22_3115 _).2.symm
  · have hu' : h / 2 = 3148 + 32768 * (h / 2 / 32768) := by omega
    refine ⟨21, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting21A.meet21_3148 _).1.trans
      (QBDirectMeeting21A.meet21_3148 _).2.symm
  · have hu' : h / 2 = 1113 + 2048 * (h / 2 / 2048) := by omega
    refine ⟨17, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting17.meet17_1113 _).1.trans
      (QBDirectMeeting17.meet17_1113 _).2.symm
  · have hu' : h / 2 = 3212 + 32768 * (h / 2 / 32768) := by omega
    refine ⟨21, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting21A.meet21_3212 _).1.trans
      (QBDirectMeeting21A.meet21_3212 _).2.symm
  · have hu' : h / 2 = 3297 + 4096 * (h / 2 / 4096) := by omega
    refine ⟨18, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting18.meet18_3297 _).1.trans
      (QBDirectMeeting18.meet18_3297 _).2.symm
  · have hu' : h / 2 = 3481 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22B.meet22_3481 _).1.trans
      (QBDirectMeeting22B.meet22_3481 _).2.symm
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
  · have hu' : h / 2 = 3582 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22B.meet22_3582 _).1.trans
      (QBDirectMeeting22B.meet22_3582 _).2.symm
  · have hu' : h / 2 = 3737 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22B.meet22_3737 _).1.trans
      (QBDirectMeeting22B.meet22_3737 _).2.symm
  · have hu' : h / 2 = 3772 + 16384 * (h / 2 / 16384) := by omega
    refine ⟨20, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting20A.meet20_3772 _).1.trans
      (QBDirectMeeting20A.meet20_3772 _).2.symm
  · have hu' : h / 2 = 3803 + 32768 * (h / 2 / 32768) := by omega
    refine ⟨21, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting21A.meet21_3803 _).1.trans
      (QBDirectMeeting21A.meet21_3803 _).2.symm
  · have hu' : h / 2 = 3824 + 32768 * (h / 2 / 32768) := by omega
    refine ⟨21, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting21A.meet21_3824 _).1.trans
      (QBDirectMeeting21A.meet21_3824 _).2.symm
  · have hu' : h / 2 = 3836 + 16384 * (h / 2 / 16384) := by omega
    refine ⟨20, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting20A.meet20_3836 _).1.trans
      (QBDirectMeeting20A.meet20_3836 _).2.symm
  · have hu' : h / 2 = 3838 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22B.meet22_3838 _).1.trans
      (QBDirectMeeting22B.meet22_3838 _).2.symm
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
  · have hu' : h / 2 = 3981 + 32768 * (h / 2 / 32768) := by omega
    refine ⟨21, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting21B.meet21_3981 _).1.trans
      (QBDirectMeeting21B.meet21_3981 _).2.symm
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
  · have hu' : h / 2 = 4059 + 32768 * (h / 2 / 32768) := by omega
    refine ⟨21, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting21B.meet21_4059 _).1.trans
      (QBDirectMeeting21B.meet21_4059 _).2.symm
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
  · have hu' : h / 2 = 89 + 2048 * (h / 2 / 2048) := by omega
    refine ⟨17, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting17.meet17_89 _).1.trans
      (QBDirectMeeting17.meet17_89 _).2.symm
  · have hu' : h / 2 = 4217 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22B.meet22_4217 _).1.trans
      (QBDirectMeeting22B.meet22_4217 _).2.symm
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
  · have hu' : h / 2 = 4430 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22B.meet22_4430 _).1.trans
      (QBDirectMeeting22B.meet22_4430 _).2.symm
  · have hu' : h / 2 = 345 + 2048 * (h / 2 / 2048) := by omega
    refine ⟨17, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting17.meet17_345 _).1.trans
      (QBDirectMeeting17.meet17_345 _).2.symm
  · have hu' : h / 2 = 4483 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22B.meet22_4483 _).1.trans
      (QBDirectMeeting22B.meet22_4483 _).2.symm
  · have hu' : h / 2 = 419 + 4096 * (h / 2 / 4096) := by omega
    refine ⟨18, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting18.meet18_419 _).1.trans
      (QBDirectMeeting18.meet18_419 _).2.symm
  · have hu' : h / 2 = 4523 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22B.meet22_4523 _).1.trans
      (QBDirectMeeting22B.meet22_4523 _).2.symm
  · have hu' : h / 2 = 4526 + 8192 * (h / 2 / 8192) := by omega
    refine ⟨19, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting19A.meet19_4526 _).1.trans
      (QBDirectMeeting19A.meet19_4526 _).2.symm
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
  · have hu' : h / 2 = 4793 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22B.meet22_4793 _).1.trans
      (QBDirectMeeting22B.meet22_4793 _).2.symm
  · have hu' : h / 2 = 4859 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22B.meet22_4859 _).1.trans
      (QBDirectMeeting22B.meet22_4859 _).2.symm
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
  · have hu' : h / 2 = 4953 + 32768 * (h / 2 / 32768) := by omega
    refine ⟨21, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting21B.meet21_4953 _).1.trans
      (QBDirectMeeting21B.meet21_4953 _).2.symm
  · have hu' : h / 2 = 5027 + 16384 * (h / 2 / 16384) := by omega
    refine ⟨20, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting20B.meet20_5027 _).1.trans
      (QBDirectMeeting20B.meet20_5027 _).2.symm
  · have hu' : h / 2 = 5097 + 32768 * (h / 2 / 32768) := by omega
    refine ⟨21, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting21B.meet21_5097 _).1.trans
      (QBDirectMeeting21B.meet21_5097 _).2.symm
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
  · have hu' : h / 2 = 5278 + 32768 * (h / 2 / 32768) := by omega
    refine ⟨21, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting21B.meet21_5278 _).1.trans
      (QBDirectMeeting21B.meet21_5278 _).2.symm
  · have hu' : h / 2 = 5321 + 8192 * (h / 2 / 8192) := by omega
    refine ⟨19, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting19B.meet19_5321 _).1.trans
      (QBDirectMeeting19B.meet19_5321 _).2.symm
  · have hu' : h / 2 = 5385 + 32768 * (h / 2 / 32768) := by omega
    refine ⟨21, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting21B.meet21_5385 _).1.trans
      (QBDirectMeeting21B.meet21_5385 _).2.symm
  · have hu' : h / 2 = 5389 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22B.meet22_5389 _).1.trans
      (QBDirectMeeting22B.meet22_5389 _).2.symm
  · have hu' : h / 2 = 5401 + 8192 * (h / 2 / 8192) := by omega
    refine ⟨19, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting19B.meet19_5401 _).1.trans
      (QBDirectMeeting19B.meet19_5401 _).2.symm
  · have hu' : h / 2 = 5466 + 32768 * (h / 2 / 32768) := by omega
    refine ⟨21, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting21B.meet21_5466 _).1.trans
      (QBDirectMeeting21B.meet21_5466 _).2.symm
  · have hu' : h / 2 = 5475 + 32768 * (h / 2 / 32768) := by omega
    refine ⟨21, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting21B.meet21_5475 _).1.trans
      (QBDirectMeeting21B.meet21_5475 _).2.symm
  · have hu' : h / 2 = 5561 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22B.meet22_5561 _).1.trans
      (QBDirectMeeting22B.meet22_5561 _).2.symm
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
  · have hu' : h / 2 = 5665 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22B.meet22_5665 _).1.trans
      (QBDirectMeeting22B.meet22_5665 _).2.symm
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
  · have hu' : h / 2 = 5731 + 32768 * (h / 2 / 32768) := by omega
    refine ⟨21, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting21B.meet21_5731 _).1.trans
      (QBDirectMeeting21B.meet21_5731 _).2.symm
  · have hu' : h / 2 = 5838 + 16384 * (h / 2 / 16384) := by omega
    refine ⟨20, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting20B.meet20_5838 _).1.trans
      (QBDirectMeeting20B.meet20_5838 _).2.symm
  · have hu' : h / 2 = 5857 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22B.meet22_5857 _).1.trans
      (QBDirectMeeting22B.meet22_5857 _).2.symm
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
  · have hu' : h / 2 = 5985 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22C.meet22_5985 _).1.trans
      (QBDirectMeeting22C.meet22_5985 _).2.symm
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
  · have hu' : h / 2 = 6157 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22C.meet22_6157 _).1.trans
      (QBDirectMeeting22C.meet22_6157 _).2.symm
  · have hu' : h / 2 = 6177 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22C.meet22_6177 _).1.trans
      (QBDirectMeeting22C.meet22_6177 _).2.symm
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
  · have hu' : h / 2 = 6299 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22C.meet22_6299 _).1.trans
      (QBDirectMeeting22C.meet22_6299 _).2.symm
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
  · have hu' : h / 2 = 6345 + 32768 * (h / 2 / 32768) := by omega
    refine ⟨21, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting21B.meet21_6345 _).1.trans
      (QBDirectMeeting21B.meet21_6345 _).2.symm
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
  · have hu' : h / 2 = 6547 + 32768 * (h / 2 / 32768) := by omega
    refine ⟨21, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting21B.meet21_6547 _).1.trans
      (QBDirectMeeting21B.meet21_6547 _).2.symm
  · have hu' : h / 2 = 6602 + 32768 * (h / 2 / 32768) := by omega
    refine ⟨21, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting21B.meet21_6602 _).1.trans
      (QBDirectMeeting21B.meet21_6602 _).2.symm
  · have hu' : h / 2 = 6606 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22C.meet22_6606 _).1.trans
      (QBDirectMeeting22C.meet22_6606 _).2.symm
  · have hu' : h / 2 = 2521 + 4096 * (h / 2 / 4096) := by omega
    refine ⟨18, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting18.meet18_2521 _).1.trans
      (QBDirectMeeting18.meet18_2521 _).2.symm
  · have hu' : h / 2 = 6761 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22C.meet22_6761 _).1.trans
      (QBDirectMeeting22C.meet22_6761 _).2.symm
  · have hu' : h / 2 = 6783 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22C.meet22_6783 _).1.trans
      (QBDirectMeeting22C.meet22_6783 _).2.symm
  · have hu' : h / 2 = 6909 + 32768 * (h / 2 / 32768) := by omega
    refine ⟨21, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting21B.meet21_6909 _).1.trans
      (QBDirectMeeting21B.meet21_6909 _).2.symm
  · have hu' : h / 2 = 6926 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22C.meet22_6926 _).1.trans
      (QBDirectMeeting22C.meet22_6926 _).2.symm
  · have hu' : h / 2 = 6945 + 8192 * (h / 2 / 8192) := by omega
    refine ⟨19, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting19B.meet19_6945 _).1.trans
      (QBDirectMeeting19B.meet19_6945 _).2.symm
  · have hu' : h / 2 = 6950 + 32768 * (h / 2 / 32768) := by omega
    refine ⟨21, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting21B.meet21_6950 _).1.trans
      (QBDirectMeeting21B.meet21_6950 _).2.symm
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
  · have hu' : h / 2 = 7260 + 32768 * (h / 2 / 32768) := by omega
    refine ⟨21, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting21B.meet21_7260 _).1.trans
      (QBDirectMeeting21B.meet21_7260 _).2.symm
  · have hu' : h / 2 = 7315 + 8192 * (h / 2 / 8192) := by omega
    refine ⟨19, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting19B.meet19_7315 _).1.trans
      (QBDirectMeeting19B.meet19_7315 _).2.symm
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
  · have hu' : h / 2 = 7433 + 8192 * (h / 2 / 8192) := by omega
    refine ⟨19, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting19B.meet19_7433 _).1.trans
      (QBDirectMeeting19B.meet19_7433 _).2.symm
  · have hu' : h / 2 = 7467 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22C.meet22_7467 _).1.trans
      (QBDirectMeeting22C.meet22_7467 _).2.symm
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
  · have hu' : h / 2 = 7650 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22C.meet22_7650 _).1.trans
      (QBDirectMeeting22C.meet22_7650 _).2.symm
  · have hu' : h / 2 = 7771 + 16384 * (h / 2 / 16384) := by omega
    refine ⟨20, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting20B.meet20_7771 _).1.trans
      (QBDirectMeeting20B.meet20_7771 _).2.symm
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
  · have hu' : h / 2 = 7935 + 32768 * (h / 2 / 32768) := by omega
    refine ⟨21, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting21C.meet21_7935 _).1.trans
      (QBDirectMeeting21C.meet21_7935 _).2.symm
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
  · have hu' : h / 2 = 8339 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22C.meet22_8339 _).1.trans
      (QBDirectMeeting22C.meet22_8339 _).2.symm
  · have hu' : h / 2 = 8425 + 32768 * (h / 2 / 32768) := by omega
    refine ⟨21, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting21C.meet21_8425 _).1.trans
      (QBDirectMeeting21C.meet21_8425 _).2.symm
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
  · have hu' : h / 2 = 8550 + 16384 * (h / 2 / 16384) := by omega
    refine ⟨20, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting20C.meet20_8550 _).1.trans
      (QBDirectMeeting20C.meet20_8550 _).2.symm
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
  · have hu' : h / 2 = 8681 + 32768 * (h / 2 / 32768) := by omega
    refine ⟨21, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting21C.meet21_8681 _).1.trans
      (QBDirectMeeting21C.meet21_8681 _).2.symm
  · have hu' : h / 2 = 8686 + 32768 * (h / 2 / 32768) := by omega
    refine ⟨21, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting21C.meet21_8686 _).1.trans
      (QBDirectMeeting21C.meet21_8686 _).2.symm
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
  · have hu' : h / 2 = 8755 + 32768 * (h / 2 / 32768) := by omega
    refine ⟨21, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting21C.meet21_8755 _).1.trans
      (QBDirectMeeting21C.meet21_8755 _).2.symm
  · have hu' : h / 2 = 8795 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22C.meet22_8795 _).1.trans
      (QBDirectMeeting22C.meet22_8795 _).2.symm
  · have hu' : h / 2 = 606 + 8192 * (h / 2 / 8192) := by omega
    refine ⟨19, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting19A.meet19_606 _).1.trans
      (QBDirectMeeting19A.meet19_606 _).2.symm
  · have hu' : h / 2 = 8979 + 32768 * (h / 2 / 32768) := by omega
    refine ⟨21, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting21C.meet21_8979 _).1.trans
      (QBDirectMeeting21C.meet21_8979 _).2.symm
  · have hu' : h / 2 = 9101 + 16384 * (h / 2 / 16384) := by omega
    refine ⟨20, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting20C.meet20_9101 _).1.trans
      (QBDirectMeeting20C.meet20_9101 _).2.symm
  · have hu' : h / 2 = 9193 + 16384 * (h / 2 / 16384) := by omega
    refine ⟨20, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting20C.meet20_9193 _).1.trans
      (QBDirectMeeting20C.meet20_9193 _).2.symm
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
  · have hu' : h / 2 = 9363 + 32768 * (h / 2 / 32768) := by omega
    refine ⟨21, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting21C.meet21_9363 _).1.trans
      (QBDirectMeeting21C.meet21_9363 _).2.symm
  · have hu' : h / 2 = 9443 + 16384 * (h / 2 / 16384) := by omega
    refine ⟨20, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting20C.meet20_9443 _).1.trans
      (QBDirectMeeting20C.meet20_9443 _).2.symm
  · have hu' : h / 2 = 9481 + 16384 * (h / 2 / 16384) := by omega
    refine ⟨20, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting20C.meet20_9481 _).1.trans
      (QBDirectMeeting20C.meet20_9481 _).2.symm
  · have hu' : h / 2 = 9510 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22C.meet22_9510 _).1.trans
      (QBDirectMeeting22C.meet22_9510 _).2.symm
  · have hu' : h / 2 = 9635 + 16384 * (h / 2 / 16384) := by omega
    refine ⟨20, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting20C.meet20_9635 _).1.trans
      (QBDirectMeeting20C.meet20_9635 _).2.symm
  · have hu' : h / 2 = 1468 + 4096 * (h / 2 / 4096) := by omega
    refine ⟨18, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting18.meet18_1468 _).1.trans
      (QBDirectMeeting18.meet18_1468 _).2.symm
  · have hu' : h / 2 = 9767 + 32768 * (h / 2 / 32768) := by omega
    refine ⟨21, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting21C.meet21_9767 _).1.trans
      (QBDirectMeeting21C.meet21_9767 _).2.symm
  · have hu' : h / 2 = 1599 + 8192 * (h / 2 / 8192) := by omega
    refine ⟨19, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting19A.meet19_1599 _).1.trans
      (QBDirectMeeting19A.meet19_1599 _).2.symm
  · have hu' : h / 2 = 9840 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22C.meet22_9840 _).1.trans
      (QBDirectMeeting22C.meet22_9840 _).2.symm
  · have hu' : h / 2 = 9891 + 32768 * (h / 2 / 32768) := by omega
    refine ⟨21, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting21C.meet21_9891 _).1.trans
      (QBDirectMeeting21C.meet21_9891 _).2.symm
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
  · have hu' : h / 2 = 10022 + 32768 * (h / 2 / 32768) := by omega
    refine ⟨21, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting21C.meet21_10022 _).1.trans
      (QBDirectMeeting21C.meet21_10022 _).2.symm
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
  · have hu' : h / 2 = 10233 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22C.meet22_10233 _).1.trans
      (QBDirectMeeting22C.meet22_10233 _).2.symm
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
  · have hu' : h / 2 = 10371 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22D.meet22_10371 _).1.trans
      (QBDirectMeeting22D.meet22_10371 _).2.symm
  · have hu' : h / 2 = 10431 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22D.meet22_10431 _).1.trans
      (QBDirectMeeting22D.meet22_10431 _).2.symm
  · have hu' : h / 2 = 2273 + 8192 * (h / 2 / 8192) := by omega
    refine ⟨19, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting19A.meet19_2273 _).1.trans
      (QBDirectMeeting19A.meet19_2273 _).2.symm
  · have hu' : h / 2 = 291 + 2048 * (h / 2 / 2048) := by omega
    refine ⟨17, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting17.meet17_291 _).1.trans
      (QBDirectMeeting17.meet17_291 _).2.symm
  · have hu' : h / 2 = 10532 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22D.meet22_10532 _).1.trans
      (QBDirectMeeting22D.meet22_10532 _).2.symm
  · have hu' : h / 2 = 345 + 2048 * (h / 2 / 2048) := by omega
    refine ⟨17, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting17.meet17_345 _).1.trans
      (QBDirectMeeting17.meet17_345 _).2.symm
  · have hu' : h / 2 = 10627 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22D.meet22_10627 _).1.trans
      (QBDirectMeeting22D.meet22_10627 _).2.symm
  · have hu' : h / 2 = 10670 + 16384 * (h / 2 / 16384) := by omega
    refine ⟨20, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting20C.meet20_10670 _).1.trans
      (QBDirectMeeting20C.meet20_10670 _).2.symm
  · have hu' : h / 2 = 2492 + 8192 * (h / 2 / 8192) := by omega
    refine ⟨19, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting19A.meet19_2492 _).1.trans
      (QBDirectMeeting19A.meet19_2492 _).2.symm
  · have hu' : h / 2 = 10702 + 16384 * (h / 2 / 16384) := by omega
    refine ⟨20, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting20C.meet20_10702 _).1.trans
      (QBDirectMeeting20C.meet20_10702 _).2.symm
  · have hu' : h / 2 = 2521 + 4096 * (h / 2 / 4096) := by omega
    refine ⟨18, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting18.meet18_2521 _).1.trans
      (QBDirectMeeting18.meet18_2521 _).2.symm
  · have hu' : h / 2 = 11043 + 16384 * (h / 2 / 16384) := by omega
    refine ⟨20, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting20C.meet20_11043 _).1.trans
      (QBDirectMeeting20C.meet20_11043 _).2.symm
  · have hu' : h / 2 = 11073 + 32768 * (h / 2 / 32768) := by omega
    refine ⟨21, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting21C.meet21_11073 _).1.trans
      (QBDirectMeeting21C.meet21_11073 _).2.symm
  · have hu' : h / 2 = 11081 + 16384 * (h / 2 / 16384) := by omega
    refine ⟨20, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting20C.meet20_11081 _).1.trans
      (QBDirectMeeting20C.meet20_11081 _).2.symm
  · have hu' : h / 2 = 11086 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22D.meet22_11086 _).1.trans
      (QBDirectMeeting22D.meet22_11086 _).2.symm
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
  · have hu' : h / 2 = 11171 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22D.meet22_11171 _).1.trans
      (QBDirectMeeting22D.meet22_11171 _).2.symm
  · have hu' : h / 2 = 11225 + 16384 * (h / 2 / 16384) := by omega
    refine ⟨20, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting20C.meet20_11225 _).1.trans
      (QBDirectMeeting20C.meet20_11225 _).2.symm
  · have hu' : h / 2 = 11230 + 16384 * (h / 2 / 16384) := by omega
    refine ⟨20, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting20C.meet20_11230 _).1.trans
      (QBDirectMeeting20C.meet20_11230 _).2.symm
  · have hu' : h / 2 = 1059 + 2048 * (h / 2 / 2048) := by omega
    refine ⟨17, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting17.meet17_1059 _).1.trans
      (QBDirectMeeting17.meet17_1059 _).2.symm
  · have hu' : h / 2 = 11321 + 16384 * (h / 2 / 16384) := by omega
    refine ⟨20, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting20C.meet20_11321 _).1.trans
      (QBDirectMeeting20C.meet20_11321 _).2.symm
  · have hu' : h / 2 = 1113 + 2048 * (h / 2 / 2048) := by omega
    refine ⟨17, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting17.meet17_1113 _).1.trans
      (QBDirectMeeting17.meet17_1113 _).2.symm
  · have hu' : h / 2 = 11356 + 16384 * (h / 2 / 16384) := by omega
    refine ⟨20, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting20D.meet20_11356 _).1.trans
      (QBDirectMeeting20D.meet20_11356 _).2.symm
  · have hu' : h / 2 = 11465 + 16384 * (h / 2 / 16384) := by omega
    refine ⟨20, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting20D.meet20_11465 _).1.trans
      (QBDirectMeeting20D.meet20_11465 _).2.symm
  · have hu' : h / 2 = 3297 + 4096 * (h / 2 / 4096) := by omega
    refine ⟨18, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting18.meet18_3297 _).1.trans
      (QBDirectMeeting18.meet18_3297 _).2.symm
  · have hu' : h / 2 = 11566 + 32768 * (h / 2 / 32768) := by omega
    refine ⟨21, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting21C.meet21_11566 _).1.trans
      (QBDirectMeeting21C.meet21_11566 _).2.symm
  · have hu' : h / 2 = 11673 + 32768 * (h / 2 / 32768) := by omega
    refine ⟨21, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting21C.meet21_11673 _).1.trans
      (QBDirectMeeting21C.meet21_11673 _).2.symm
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
  · have hu' : h / 2 = 11745 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22D.meet22_11745 _).1.trans
      (QBDirectMeeting22D.meet22_11745 _).2.symm
  · have hu' : h / 2 = 11774 + 32768 * (h / 2 / 32768) := by omega
    refine ⟨21, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting21C.meet21_11774 _).1.trans
      (QBDirectMeeting21C.meet21_11774 _).2.symm
  · have hu' : h / 2 = 11839 + 16384 * (h / 2 / 16384) := by omega
    refine ⟨20, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting20D.meet20_11839 _).1.trans
      (QBDirectMeeting20D.meet20_11839 _).2.symm
  · have hu' : h / 2 = 11870 + 32768 * (h / 2 / 32768) := by omega
    refine ⟨21, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting21C.meet21_11870 _).1.trans
      (QBDirectMeeting21C.meet21_11870 _).2.symm
  · have hu' : h / 2 = 11929 + 32768 * (h / 2 / 32768) := by omega
    refine ⟨21, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting21D.meet21_11929 _).1.trans
      (QBDirectMeeting21D.meet21_11929 _).2.symm
  · have hu' : h / 2 = 12001 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22D.meet22_12001 _).1.trans
      (QBDirectMeeting22D.meet22_12001 _).2.symm
  · have hu' : h / 2 = 12016 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22D.meet22_12016 _).1.trans
      (QBDirectMeeting22D.meet22_12016 _).2.symm
  · have hu' : h / 2 = 12030 + 32768 * (h / 2 / 32768) := by omega
    refine ⟨21, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting21D.meet21_12030 _).1.trans
      (QBDirectMeeting21D.meet21_12030 _).2.symm
  · have hu' : h / 2 = 1801 + 2048 * (h / 2 / 2048) := by omega
    refine ⟨17, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting17.meet17_1801 _).1.trans
      (QBDirectMeeting17.meet17_1801 _).2.symm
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
  · have hu' : h / 2 = 12348 + 32768 * (h / 2 / 32768) := by omega
    refine ⟨21, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting21D.meet21_12348 _).1.trans
      (QBDirectMeeting21D.meet21_12348 _).2.symm
  · have hu' : h / 2 = 12353 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22D.meet22_12353 _).1.trans
      (QBDirectMeeting22D.meet22_12353 _).2.symm
  · have hu' : h / 2 = 89 + 2048 * (h / 2 / 2048) := by omega
    refine ⟨17, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting17.meet17_89 _).1.trans
      (QBDirectMeeting17.meet17_89 _).2.symm
  · have hu' : h / 2 = 12454 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22D.meet22_12454 _).1.trans
      (QBDirectMeeting22D.meet22_12454 _).2.symm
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

end CollatzConjecture.PaidSourceEmpty22A
