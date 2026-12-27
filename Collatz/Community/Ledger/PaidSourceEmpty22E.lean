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
# Paid / Source-empty t = 22 assembly part E: 275 h-classes

lean-e, 2026-12-16. Part E of PaidSourceEmpty22 (1383 h-classes
2u mod131072, u merged-by-22 mod65536; certificate n-fd309b2d65,
completeness script-only). Consumer: PaidSourceEmpty22 final.
-/

namespace CollatzConjecture.PaidSourceEmpty22E

open CollatzConjecture.PaidSourceEmpty

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
theorem merged22e_of_mod {h : ℕ}
    (hh : h % 131072 = 105372 ∨
      h % 131072 = 105410 ∨
      h % 131072 = 105504 ∨
      h % 131072 = 105564 ∨
      h % 131072 = 105654 ∨
      h % 131072 = 105746 ∨
      h % 131072 = 105848 ∨
      h % 131072 = 105922 ∨
      h % 131072 = 105976 ∨
      h % 131072 = 106002 ∨
      h % 131072 = 106004 ∨
      h % 131072 = 106012 ∨
      h % 131072 = 106054 ∨
      h % 131072 = 106060 ∨
      h % 131072 = 106360 ∨
      h % 131072 = 106396 ∨
      h % 131072 = 106450 ∨
      h % 131072 = 106502 ∨
      h % 131072 = 106522 ∨
      h % 131072 = 106566 ∨
      h % 131072 = 106568 ∨
      h % 131072 = 106674 ∨
      h % 131072 = 106772 ∨
      h % 131072 = 106946 ∨
      h % 131072 = 107026 ∨
      h % 131072 = 107078 ∨
      h % 131072 = 107186 ∨
      h % 131072 = 107212 ∨
      h % 131072 = 107334 ∨
      h % 131072 = 107356 ∨
      h % 131072 = 107420 ∨
      h % 131072 = 107474 ∨
      h % 131072 = 107506 ∨
      h % 131072 = 107606 ∨
      h % 131072 = 108070 ∨
      h % 131072 = 108102 ∨
      h % 131072 = 108358 ∨
      h % 131072 = 108614 ∨
      h % 131072 = 108722 ∨
      h % 131072 = 108838 ∨
      h % 131072 = 108946 ∨
      h % 131072 = 108998 ∨
      h % 131072 = 109106 ∨
      h % 131072 = 109332 ∨
      h % 131072 = 109382 ∨
      h % 131072 = 109432 ∨
      h % 131072 = 109490 ∨
      h % 131072 = 109596 ∨
      h % 131072 = 109646 ∨
      h % 131072 = 109750 ∨
      h % 131072 = 109944 ∨
      h % 131072 = 109980 ∨
      h % 131072 = 110048 ∨
      h % 131072 = 110098 ∨
      h % 131072 = 110108 ∨
      h % 131072 = 110258 ∨
      h % 131072 = 110428 ∨
      h % 131072 = 110456 ∨
      h % 131072 = 110492 ∨
      h % 131072 = 110518 ∨
      h % 131072 = 110598 ∨
      h % 131072 = 110662 ∨
      h % 131072 = 110722 ∨
      h % 131072 = 110748 ∨
      h % 131072 = 110770 ∨
      h % 131072 = 110866 ∨
      h % 131072 = 110868 ∨
      h % 131072 = 110924 ∨
      h % 131072 = 110974 ∨
      h % 131072 = 111090 ∨
      h % 131072 = 111174 ∨
      h % 131072 = 111176 ∨
      h % 131072 = 111282 ∨
      h % 131072 = 111538 ∨
      h % 131072 = 111804 ∨
      h % 131072 = 112194 ∨
      h % 131072 = 112198 ∨
      h % 131072 = 112562 ∨
      h % 131072 = 112594 ∨
      h % 131072 = 112710 ∨
      h % 131072 = 112818 ∨
      h % 131072 = 112916 ∨
      h % 131072 = 112934 ∨
      h % 131072 = 113090 ∨
      h % 131072 = 113094 ∨
      h % 131072 = 113170 ∨
      h % 131072 = 113478 ∨
      h % 131072 = 113500 ∨
      h % 131072 = 113564 ∨
      h % 131072 = 113790 ∨
      h % 131072 = 113846 ∨
      h % 131072 = 113872 ∨
      h % 131072 = 113938 ∨
      h % 131072 = 113970 ∨
      h % 131072 = 114040 ∨
      h % 131072 = 114104 ∨
      h % 131072 = 114144 ∨
      h % 131072 = 114168 ∨
      h % 131072 = 114172 ∨
      h % 131072 = 114194 ∨
      h % 131072 = 114196 ∨
      h % 131072 = 114242 ∨
      h % 131072 = 114246 ∨
      h % 131072 = 114552 ∨
      h % 131072 = 114556 ∨
      h % 131072 = 114588 ∨
      h % 131072 = 114642 ∨
      h % 131072 = 114758 ∨
      h % 131072 = 114866 ∨
      h % 131072 = 114964 ∨
      h % 131072 = 115138 ∨
      h % 131072 = 115218 ∨
      h % 131072 = 115240 ∨
      h % 131072 = 115250 ∨
      h % 131072 = 115270 ∨
      h % 131072 = 115378 ∨
      h % 131072 = 115404 ∨
      h % 131072 = 115526 ∨
      h % 131072 = 115576 ∨
      h % 131072 = 115730 ∨
      h % 131072 = 115798 ∨
      h % 131072 = 115866 ∨
      h % 131072 = 115900 ∨
      h % 131072 = 116192 ∨
      h % 131072 = 116408 ∨
      h % 131072 = 116506 ∨
      h % 131072 = 116550 ∨
      h % 131072 = 116690 ∨
      h % 131072 = 116806 ∨
      h % 131072 = 116914 ∨
      h % 131072 = 117190 ∨
      h % 131072 = 117266 ∨
      h % 131072 = 117438 ∨
      h % 131072 = 117574 ∨
      h % 131072 = 117624 ∨
      h % 131072 = 117778 ∨
      h % 131072 = 117886 ∨
      h % 131072 = 117938 ∨
      h % 131072 = 118264 ∨
      h % 131072 = 118290 ∨
      h % 131072 = 118450 ∨
      h % 131072 = 118604 ∨
      h % 131072 = 118648 ∨
      h % 131072 = 118684 ∨
      h % 131072 = 118854 ∨
      h % 131072 = 118914 ∨
      h % 131072 = 118962 ∨
      h % 131072 = 119116 ∨
      h % 131072 = 119234 ∨
      h % 131072 = 119366 ∨
      h % 131072 = 119416 ∨
      h % 131072 = 119474 ∨
      h % 131072 = 119514 ∨
      h % 131072 = 119644 ∨
      h % 131072 = 119672 ∨
      h % 131072 = 119708 ∨
      h % 131072 = 119730 ∨
      h % 131072 = 120358 ∨
      h % 131072 = 120370 ∨
      h % 131072 = 120390 ∨
      h % 131072 = 120466 ∨
      h % 131072 = 120498 ∨
      h % 131072 = 120602 ∨
      h % 131072 = 120738 ∨
      h % 131072 = 120754 ∨
      h % 131072 = 120764 ∨
      h % 131072 = 120902 ∨
      h % 131072 = 120946 ∨
      h % 131072 = 121010 ∨
      h % 131072 = 121016 ∨
      h % 131072 = 121234 ∨
      h % 131072 = 121252 ∨
      h % 131072 = 121282 ∨
      h % 131072 = 121394 ∨
      h % 131072 = 121692 ∨
      h % 131072 = 121756 ∨
      h % 131072 = 121778 ∨
      h % 131072 = 121800 ∨
      h % 131072 = 121934 ∨
      h % 131072 = 121948 ∨
      h % 131072 = 121982 ∨
      h % 131072 = 122130 ∨
      h % 131072 = 122136 ∨
      h % 131072 = 122294 ∨
      h % 131072 = 122386 ∨
      h % 131072 = 122396 ∨
      h % 131072 = 122438 ∨
      h % 131072 = 122444 ∨
      h % 131072 = 122744 ∨
      h % 131072 = 122780 ∨
      h % 131072 = 122806 ∨
      h % 131072 = 122834 ∨
      h % 131072 = 122886 ∨
      h % 131072 = 122950 ∨
      h % 131072 = 122952 ∨
      h % 131072 = 123058 ∨
      h % 131072 = 123410 ∨
      h % 131072 = 123462 ∨
      h % 131072 = 123548 ∨
      h % 131072 = 123570 ∨
      h % 131072 = 123714 ∨
      h % 131072 = 123718 ∨
      h % 131072 = 123740 ∨
      h % 131072 = 123804 ∨
      h % 131072 = 123990 ∨
      h % 131072 = 124274 ∨
      h % 131072 = 124482 ∨
      h % 131072 = 124486 ∨
      h % 131072 = 124998 ∨
      h % 131072 = 125106 ∨
      h % 131072 = 125244 ∨
      h % 131072 = 125330 ∨
      h % 131072 = 125382 ∨
      h % 131072 = 125434 ∨
      h % 131072 = 125466 ∨
      h % 131072 = 125490 ∨
      h % 131072 = 125766 ∨
      h % 131072 = 125810 ∨
      h % 131072 = 125816 ∨
      h % 131072 = 125874 ∨
      h % 131072 = 126134 ∨
      h % 131072 = 126258 ∨
      h % 131072 = 126432 ∨
      h % 131072 = 126460 ∨
      h % 131072 = 126482 ∨
      h % 131072 = 126540 ∨
      h % 131072 = 126642 ∨
      h % 131072 = 126812 ∨
      h % 131072 = 126840 ∨
      h % 131072 = 126876 ∨
      h % 131072 = 126998 ∨
      h % 131072 = 127002 ∨
      h % 131072 = 127042 ∨
      h % 131072 = 127046 ∨
      h % 131072 = 127154 ∨
      h % 131072 = 127252 ∨
      h % 131072 = 127286 ∨
      h % 131072 = 127558 ∨
      h % 131072 = 127608 ∨
      h % 131072 = 127666 ∨
      h % 131072 = 127750 ∨
      h % 131072 = 127922 ∨
      h % 131072 = 128018 ∨
      h % 131072 = 128444 ∨
      h % 131072 = 128506 ∨
      h % 131072 = 128578 ∨
      h % 131072 = 128582 ∨
      h % 131072 = 128626 ∨
      h % 131072 = 128946 ∨
      h % 131072 = 128956 ∨
      h % 131072 = 128978 ∨
      h % 131072 = 129030 ∨
      h % 131072 = 129094 ∨
      h % 131072 = 129138 ∨
      h % 131072 = 129202 ∨
      h % 131072 = 129318 ∨
      h % 131072 = 129410 ∨
      h % 131072 = 129474 ∨
      h % 131072 = 129478 ∨
      h % 131072 = 129554 ∨
      h % 131072 = 129586 ∨
      h % 131072 = 129628 ∨
      h % 131072 = 129746 ∨
      h % 131072 = 129862 ∨
      h % 131072 = 129884 ∨
      h % 131072 = 129948 ∨
      h % 131072 = 129970 ∨
      h % 131072 = 130498 ∨
      h % 131072 = 130558 ∨
      h % 131072 = 130578 ∨
      h % 131072 = 130630 ∨
      h % 131072 = 130936 ∨
      h % 131072 = 130972 ∨
      h % 131072 = 130998 ∨
      h % 131072 = 131026) :
    OriginalPaidRayResidual.Merged (82 + 288 * h) := by
  have hpar : 82 + 288 * h = 82 + 576 * (h / 2) := by omega
  rcases hh with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1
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
  · have hu' : h / 2 = 52752 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22N.meet22_52752 _).1.trans
      (QBDirectMeeting22N.meet22_52752 _).2.symm
  · have hu' : h / 2 = 52782 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22N.meet22_52782 _).1.trans
      (QBDirectMeeting22N.meet22_52782 _).2.symm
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
  · have hu' : h / 2 = 53261 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22N.meet22_53261 _).1.trans
      (QBDirectMeeting22N.meet22_53261 _).2.symm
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
  · have hu' : h / 2 = 53753 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22N.meet22_53753 _).1.trans
      (QBDirectMeeting22N.meet22_53753 _).2.symm
  · have hu' : h / 2 = 21035 + 32768 * (h / 2 / 32768) := by omega
    refine ⟨21, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting21F.meet21_21035 _).1.trans
      (QBDirectMeeting21F.meet21_21035 _).2.symm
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
  · have hu' : h / 2 = 54798 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22N.meet22_54798 _).1.trans
      (QBDirectMeeting22N.meet22_54798 _).2.symm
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
  · have hu' : h / 2 = 54972 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22N.meet22_54972 _).1.trans
      (QBDirectMeeting22N.meet22_54972 _).2.symm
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
  · have hu' : h / 2 = 55259 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22O.meet22_55259 _).1.trans
      (QBDirectMeeting22O.meet22_55259 _).2.symm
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
  · have hu' : h / 2 = 55374 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22O.meet22_55374 _).1.trans
      (QBDirectMeeting22O.meet22_55374 _).2.symm
  · have hu' : h / 2 = 89 + 2048 * (h / 2 / 2048) := by omega
    refine ⟨17, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting17.meet17_89 _).1.trans
      (QBDirectMeeting17.meet17_89 _).2.symm
  · have hu' : h / 2 = 55433 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22O.meet22_55433 _).1.trans
      (QBDirectMeeting22O.meet22_55433 _).2.symm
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
  · have hu' : h / 2 = 2521 + 4096 * (h / 2 / 4096) := by omega
    refine ⟨18, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting18.meet18_2521 _).1.trans
      (QBDirectMeeting18.meet18_2521 _).2.symm
  · have hu' : h / 2 = 55902 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22O.meet22_55902 _).1.trans
      (QBDirectMeeting22O.meet22_55902 _).2.symm
  · have hu' : h / 2 = 6945 + 8192 * (h / 2 / 8192) := by omega
    refine ⟨19, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting19B.meet19_6945 _).1.trans
      (QBDirectMeeting19B.meet19_6945 _).2.symm
  · have hu' : h / 2 = 56099 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22O.meet22_56099 _).1.trans
      (QBDirectMeeting22O.meet22_56099 _).2.symm
  · have hu' : h / 2 = 56281 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22O.meet22_56281 _).1.trans
      (QBDirectMeeting22O.meet22_56281 _).2.symm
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
  · have hu' : h / 2 = 56458 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22O.meet22_56458 _).1.trans
      (QBDirectMeeting22O.meet22_56458 _).2.symm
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
  · have hu' : h / 2 = 56936 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22O.meet22_56936 _).1.trans
      (QBDirectMeeting22O.meet22_56936 _).2.symm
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
  · have hu' : h / 2 = 57020 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22O.meet22_57020 _).1.trans
      (QBDirectMeeting22O.meet22_57020 _).2.symm
  · have hu' : h / 2 = 57052 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22O.meet22_57052 _).1.trans
      (QBDirectMeeting22O.meet22_57052 _).2.symm
  · have hu' : h / 2 = 7920 + 16384 * (h / 2 / 16384) := by omega
    refine ⟨20, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting20B.meet20_7920 _).1.trans
      (QBDirectMeeting20B.meet20_7920 _).2.symm
  · have hu' : h / 2 = 57084 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22O.meet22_57084 _).1.trans
      (QBDirectMeeting22O.meet22_57084 _).2.symm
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
  · have hu' : h / 2 = 57278 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22O.meet22_57278 _).1.trans
      (QBDirectMeeting22O.meet22_57278 _).2.symm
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
  · have hu' : h / 2 = 57569 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22O.meet22_57569 _).1.trans
      (QBDirectMeeting22O.meet22_57569 _).2.symm
  · have hu' : h / 2 = 265 + 4096 * (h / 2 / 4096) := by omega
    refine ⟨18, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting18.meet18_265 _).1.trans
      (QBDirectMeeting18.meet18_265 _).2.symm
  · have hu' : h / 2 = 57620 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22O.meet22_57620 _).1.trans
      (QBDirectMeeting22O.meet22_57620 _).2.symm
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
  · have hu' : h / 2 = 57933 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22O.meet22_57933 _).1.trans
      (QBDirectMeeting22O.meet22_57933 _).2.symm
  · have hu' : h / 2 = 606 + 8192 * (h / 2 / 8192) := by omega
    refine ⟨19, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting19A.meet19_606 _).1.trans
      (QBDirectMeeting19A.meet19_606 _).2.symm
  · have hu' : h / 2 = 58096 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22P.meet22_58096 _).1.trans
      (QBDirectMeeting22P.meet22_58096 _).2.symm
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
  · have hu' : h / 2 = 25507 + 32768 * (h / 2 / 32768) := by omega
    refine ⟨21, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting21G.meet21_25507 _).1.trans
      (QBDirectMeeting21G.meet21_25507 _).2.symm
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
  · have hu' : h / 2 = 58719 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22P.meet22_58719 _).1.trans
      (QBDirectMeeting22P.meet22_58719 _).2.symm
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
  · have hu' : h / 2 = 26121 + 32768 * (h / 2 / 32768) := by omega
    refine ⟨21, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting21G.meet21_26121 _).1.trans
      (QBDirectMeeting21G.meet21_26121 _).2.symm
  · have hu' : h / 2 = 1599 + 8192 * (h / 2 / 8192) := by omega
    refine ⟨19, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting19A.meet19_1599 _).1.trans
      (QBDirectMeeting19A.meet19_1599 _).2.symm
  · have hu' : h / 2 = 58969 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22P.meet22_58969 _).1.trans
      (QBDirectMeeting22P.meet22_58969 _).2.symm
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
  · have hu' : h / 2 = 26534 + 32768 * (h / 2 / 32768) := by omega
    refine ⟨21, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting21G.meet21_26534 _).1.trans
      (QBDirectMeeting21G.meet21_26534 _).2.symm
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
  · have hu' : h / 2 = 35 + 2048 * (h / 2 / 2048) := by omega
    refine ⟨17, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting17.meet17_35 _).1.trans
      (QBDirectMeeting17.meet17_35 _).2.symm
  · have hu' : h / 2 = 26689 + 32768 * (h / 2 / 32768) := by omega
    refine ⟨21, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting21G.meet21_26689 _).1.trans
      (QBDirectMeeting21G.meet21_26689 _).2.symm
  · have hu' : h / 2 = 89 + 2048 * (h / 2 / 2048) := by omega
    refine ⟨17, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting17.meet17_89 _).1.trans
      (QBDirectMeeting17.meet17_89 _).2.symm
  · have hu' : h / 2 = 26790 + 32768 * (h / 2 / 32768) := by omega
    refine ⟨21, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting21G.meet21_26790 _).1.trans
      (QBDirectMeeting21G.meet21_26790 _).2.symm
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
  · have hu' : h / 2 = 26940 + 32768 * (h / 2 / 32768) := by omega
    refine ⟨21, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting21G.meet21_26940 _).1.trans
      (QBDirectMeeting21G.meet21_26940 _).2.symm
  · have hu' : h / 2 = 345 + 2048 * (h / 2 / 2048) := by omega
    refine ⟨17, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting17.meet17_345 _).1.trans
      (QBDirectMeeting17.meet17_345 _).2.symm
  · have hu' : h / 2 = 59757 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22P.meet22_59757 _).1.trans
      (QBDirectMeeting22P.meet22_59757 _).2.symm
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
  · have hu' : h / 2 = 60179 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22P.meet22_60179 _).1.trans
      (QBDirectMeeting22P.meet22_60179 _).2.symm
  · have hu' : h / 2 = 60185 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22P.meet22_60185 _).1.trans
      (QBDirectMeeting22P.meet22_60185 _).2.symm
  · have hu' : h / 2 = 11043 + 16384 * (h / 2 / 16384) := by omega
    refine ⟨20, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting20C.meet20_11043 _).1.trans
      (QBDirectMeeting20C.meet20_11043 _).2.symm
  · have hu' : h / 2 = 11081 + 16384 * (h / 2 / 16384) := by omega
    refine ⟨20, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting20C.meet20_11081 _).1.trans
      (QBDirectMeeting20C.meet20_11081 _).2.symm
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
  · have hu' : h / 2 = 27601 + 32768 * (h / 2 / 32768) := by omega
    refine ⟨21, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting21G.meet21_27601 _).1.trans
      (QBDirectMeeting21G.meet21_27601 _).2.symm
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
  · have hu' : h / 2 = 27858 + 32768 * (h / 2 / 32768) := by omega
    refine ⟨21, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting21G.meet21_27858 _).1.trans
      (QBDirectMeeting21G.meet21_27858 _).2.symm
  · have hu' : h / 2 = 3297 + 4096 * (h / 2 / 4096) := by omega
    refine ⟨18, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting18.meet18_3297 _).1.trans
      (QBDirectMeeting18.meet18_3297 _).2.symm
  · have hu' : h / 2 = 27929 + 32768 * (h / 2 / 32768) := by omega
    refine ⟨21, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting21G.meet21_27929 _).1.trans
      (QBDirectMeeting21G.meet21_27929 _).2.symm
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
  · have hu' : h / 2 = 28121 + 32768 * (h / 2 / 32768) := by omega
    refine ⟨21, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting21G.meet21_28121 _).1.trans
      (QBDirectMeeting21G.meet21_28121 _).2.symm
  · have hu' : h / 2 = 60900 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22P.meet22_60900 _).1.trans
      (QBDirectMeeting22P.meet22_60900 _).2.symm
  · have hu' : h / 2 = 60967 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22P.meet22_60967 _).1.trans
      (QBDirectMeeting22P.meet22_60967 _).2.symm
  · have hu' : h / 2 = 28206 + 32768 * (h / 2 / 32768) := by omega
    refine ⟨21, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting21H.meet21_28206 _).1.trans
      (QBDirectMeeting21H.meet21_28206 _).2.symm
  · have hu' : h / 2 = 11839 + 16384 * (h / 2 / 16384) := by omega
    refine ⟨20, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting20D.meet20_11839 _).1.trans
      (QBDirectMeeting20D.meet20_11839 _).2.symm
  · have hu' : h / 2 = 61065 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22P.meet22_61065 _).1.trans
      (QBDirectMeeting22P.meet22_61065 _).2.symm
  · have hu' : h / 2 = 61068 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22P.meet22_61068 _).1.trans
      (QBDirectMeeting22P.meet22_61068 _).2.symm
  · have hu' : h / 2 = 61147 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22P.meet22_61147 _).1.trans
      (QBDirectMeeting22P.meet22_61147 _).2.symm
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
  · have hu' : h / 2 = 61403 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22P.meet22_61403 _).1.trans
      (QBDirectMeeting22P.meet22_61403 _).2.symm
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
  · have hu' : h / 2 = 61476 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22P.meet22_61476 _).1.trans
      (QBDirectMeeting22P.meet22_61476 _).2.symm
  · have hu' : h / 2 = 89 + 2048 * (h / 2 / 2048) := by omega
    refine ⟨17, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting17.meet17_89 _).1.trans
      (QBDirectMeeting17.meet17_89 _).2.symm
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
  · have hu' : h / 2 = 29006 + 32768 * (h / 2 / 32768) := by omega
    refine ⟨21, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting21H.meet21_29006 _).1.trans
      (QBDirectMeeting21H.meet21_29006 _).2.symm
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
  · have hu' : h / 2 = 4558 + 8192 * (h / 2 / 8192) := by omega
    refine ⟨19, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting19A.meet19_4558 _).1.trans
      (QBDirectMeeting19A.meet19_4558 _).2.symm
  · have hu' : h / 2 = 61995 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22P.meet22_61995 _).1.trans
      (QBDirectMeeting22P.meet22_61995 _).2.symm
  · have hu' : h / 2 = 29369 + 32768 * (h / 2 / 32768) := by omega
    refine ⟨21, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting21H.meet21_29369 _).1.trans
      (QBDirectMeeting21H.meet21_29369 _).2.symm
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
  · have hu' : h / 2 = 62622 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22P.meet22_62622 _).1.trans
      (QBDirectMeeting22P.meet22_62622 _).2.symm
  · have hu' : h / 2 = 5321 + 8192 * (h / 2 / 8192) := by omega
    refine ⟨19, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting19B.meet19_5321 _).1.trans
      (QBDirectMeeting19B.meet19_5321 _).2.symm
  · have hu' : h / 2 = 62691 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22Q.meet22_62691 _).1.trans
      (QBDirectMeeting22Q.meet22_62691 _).2.symm
  · have hu' : h / 2 = 62717 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22Q.meet22_62717 _).1.trans
      (QBDirectMeeting22Q.meet22_62717 _).2.symm
  · have hu' : h / 2 = 29965 + 32768 * (h / 2 / 32768) := by omega
    refine ⟨21, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting21H.meet21_29965 _).1.trans
      (QBDirectMeeting21H.meet21_29965 _).2.symm
  · have hu' : h / 2 = 5401 + 8192 * (h / 2 / 8192) := by omega
    refine ⟨19, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting19B.meet19_5401 _).1.trans
      (QBDirectMeeting19B.meet19_5401 _).2.symm
  · have hu' : h / 2 = 62883 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22Q.meet22_62883 _).1.trans
      (QBDirectMeeting22Q.meet22_62883 _).2.symm
  · have hu' : h / 2 = 30137 + 32768 * (h / 2 / 32768) := by omega
    refine ⟨21, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting21H.meet21_30137 _).1.trans
      (QBDirectMeeting21H.meet21_30137 _).2.symm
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
  · have hu' : h / 2 = 63129 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22Q.meet22_63129 _).1.trans
      (QBDirectMeeting22Q.meet22_63129 _).2.symm
  · have hu' : h / 2 = 5872 + 8192 * (h / 2 / 8192) := by omega
    refine ⟨19, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting19B.meet19_5872 _).1.trans
      (QBDirectMeeting19B.meet19_5872 _).2.symm
  · have hu' : h / 2 = 63230 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22Q.meet22_63230 _).1.trans
      (QBDirectMeeting22Q.meet22_63230 _).2.symm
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
  · have hu' : h / 2 = 63406 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22Q.meet22_63406 _).1.trans
      (QBDirectMeeting22Q.meet22_63406 _).2.symm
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
  · have hu' : h / 2 = 63499 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22Q.meet22_63499 _).1.trans
      (QBDirectMeeting22Q.meet22_63499 _).2.symm
  · have hu' : h / 2 = 30733 + 32768 * (h / 2 / 32768) := by omega
    refine ⟨21, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting21H.meet21_30733 _).1.trans
      (QBDirectMeeting21H.meet21_30733 _).2.symm
  · have hu' : h / 2 = 30753 + 32768 * (h / 2 / 32768) := by omega
    refine ⟨21, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting21H.meet21_30753 _).1.trans
      (QBDirectMeeting21H.meet21_30753 _).2.symm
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
  · have hu' : h / 2 = 6282 + 8192 * (h / 2 / 8192) := by omega
    refine ⟨19, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting19B.meet19_6282 _).1.trans
      (QBDirectMeeting19B.meet19_6282 _).2.symm
  · have hu' : h / 2 = 30875 + 32768 * (h / 2 / 32768) := by omega
    refine ⟨21, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting21H.meet21_30875 _).1.trans
      (QBDirectMeeting21H.meet21_30875 _).2.symm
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
  · have hu' : h / 2 = 14723 + 16384 * (h / 2 / 16384) := by omega
    refine ⟨20, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting20D.meet20_14723 _).1.trans
      (QBDirectMeeting20D.meet20_14723 _).2.symm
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
  · have hu' : h / 2 = 31454 + 32768 * (h / 2 / 32768) := by omega
    refine ⟨21, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting21H.meet21_31454 _).1.trans
      (QBDirectMeeting21H.meet21_31454 _).2.symm
  · have hu' : h / 2 = 64253 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22Q.meet22_64253 _).1.trans
      (QBDirectMeeting22Q.meet22_64253 _).2.symm
  · have hu' : h / 2 = 6945 + 8192 * (h / 2 / 8192) := by omega
    refine ⟨19, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting19B.meet19_6945 _).1.trans
      (QBDirectMeeting19B.meet19_6945 _).2.symm
  · have hu' : h / 2 = 31523 + 32768 * (h / 2 / 32768) := by omega
    refine ⟨21, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting21H.meet21_31523 _).1.trans
      (QBDirectMeeting21H.meet21_31523 _).2.symm
  · have hu' : h / 2 = 31545 + 32768 * (h / 2 / 32768) := by omega
    refine ⟨21, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting21H.meet21_31545 _).1.trans
      (QBDirectMeeting21H.meet21_31545 _).2.symm
  · have hu' : h / 2 = 31705 + 32768 * (h / 2 / 32768) := by omega
    refine ⟨21, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting21H.meet21_31705 _).1.trans
      (QBDirectMeeting21H.meet21_31705 _).2.symm
  · have hu' : h / 2 = 31710 + 32768 * (h / 2 / 32768) := by omega
    refine ⟨21, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting21H.meet21_31710 _).1.trans
      (QBDirectMeeting21H.meet21_31710 _).2.symm
  · have hu' : h / 2 = 7145 + 8192 * (h / 2 / 8192) := by omega
    refine ⟨19, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting19B.meet19_7145 _).1.trans
      (QBDirectMeeting19B.meet19_7145 _).2.symm
  · have hu' : h / 2 = 31747 + 32768 * (h / 2 / 32768) := by omega
    refine ⟨21, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting21H.meet21_31747 _).1.trans
      (QBDirectMeeting21H.meet21_31747 _).2.symm
  · have hu' : h / 2 = 1059 + 2048 * (h / 2 / 2048) := by omega
    refine ⟨17, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting17.meet17_1059 _).1.trans
      (QBDirectMeeting17.meet17_1059 _).2.symm
  · have hu' : h / 2 = 31801 + 32768 * (h / 2 / 32768) := by omega
    refine ⟨21, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting21H.meet21_31801 _).1.trans
      (QBDirectMeeting21H.meet21_31801 _).2.symm
  · have hu' : h / 2 = 1113 + 2048 * (h / 2 / 2048) := by omega
    refine ⟨17, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting17.meet17_1113 _).1.trans
      (QBDirectMeeting17.meet17_1113 _).2.symm
  · have hu' : h / 2 = 7315 + 8192 * (h / 2 / 8192) := by omega
    refine ⟨19, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting19B.meet19_7315 _).1.trans
      (QBDirectMeeting19B.meet19_7315 _).2.symm
  · have hu' : h / 2 = 64705 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22Q.meet22_64705 _).1.trans
      (QBDirectMeeting22Q.meet22_64705 _).2.symm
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
  · have hu' : h / 2 = 64873 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22Q.meet22_64873 _).1.trans
      (QBDirectMeeting22Q.meet22_64873 _).2.symm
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
  · have hu' : h / 2 = 16097 + 16384 * (h / 2 / 16384) := by omega
    refine ⟨20, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting20D.meet20_16097 _).1.trans
      (QBDirectMeeting20D.meet20_16097 _).2.symm
  · have hu' : h / 2 = 65279 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22Q.meet22_65279 _).1.trans
      (QBDirectMeeting22Q.meet22_65279 _).2.symm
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

end CollatzConjecture.PaidSourceEmpty22E
