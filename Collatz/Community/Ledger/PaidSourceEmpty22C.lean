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
# Paid / Source-empty t = 22 assembly part C: 277 h-classes

lean-e, 2026-12-16. Part C of PaidSourceEmpty22 (1383 h-classes
2u mod131072, u merged-by-22 mod65536; certificate n-fd309b2d65,
completeness script-only). Consumer: PaidSourceEmpty22 final.
-/

namespace CollatzConjecture.PaidSourceEmpty22C

open CollatzConjecture.PaidSourceEmpty

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
theorem merged22c_of_mod {h : ℕ}
    (hh : h % 131072 = 51014 ∨
      h % 131072 = 51154 ∨
      h % 131072 = 51270 ∨
      h % 131072 = 51378 ∨
      h % 131072 = 51654 ∨
      h % 131072 = 51730 ∨
      h % 131072 = 51814 ∨
      h % 131072 = 51838 ∨
      h % 131072 = 52038 ∨
      h % 131072 = 52088 ∨
      h % 131072 = 52242 ∨
      h % 131072 = 52350 ∨
      h % 131072 = 52636 ∨
      h % 131072 = 52728 ∨
      h % 131072 = 52754 ∨
      h % 131072 = 52764 ∨
      h % 131072 = 52914 ∨
      h % 131072 = 52926 ∨
      h % 131072 = 53068 ∨
      h % 131072 = 53112 ∨
      h % 131072 = 53148 ∨
      h % 131072 = 53318 ∨
      h % 131072 = 53378 ∨
      h % 131072 = 53402 ∨
      h % 131072 = 53426 ∨
      h % 131072 = 53580 ∨
      h % 131072 = 53698 ∨
      h % 131072 = 53830 ∨
      h % 131072 = 53842 ∨
      h % 131072 = 53880 ∨
      h % 131072 = 53938 ∨
      h % 131072 = 54108 ∨
      h % 131072 = 54136 ∨
      h % 131072 = 54172 ∨
      h % 131072 = 54194 ∨
      h % 131072 = 54226 ∨
      h % 131072 = 54290 ∨
      h % 131072 = 54624 ∨
      h % 131072 = 54854 ∨
      h % 131072 = 54866 ∨
      h % 131072 = 54930 ∨
      h % 131072 = 54962 ∨
      h % 131072 = 55066 ∨
      h % 131072 = 55180 ∨
      h % 131072 = 55202 ∨
      h % 131072 = 55218 ∨
      h % 131072 = 55228 ∨
      h % 131072 = 55366 ∨
      h % 131072 = 55410 ∨
      h % 131072 = 55430 ∨
      h % 131072 = 55448 ∨
      h % 131072 = 55474 ∨
      h % 131072 = 55480 ∨
      h % 131072 = 55576 ∨
      h % 131072 = 55698 ∨
      h % 131072 = 55716 ∨
      h % 131072 = 55746 ∨
      h % 131072 = 55858 ∨
      h % 131072 = 56156 ∨
      h % 131072 = 56220 ∨
      h % 131072 = 56242 ∨
      h % 131072 = 56412 ∨
      h % 131072 = 56446 ∨
      h % 131072 = 56502 ∨
      h % 131072 = 56850 ∨
      h % 131072 = 56860 ∨
      h % 131072 = 56902 ∨
      h % 131072 = 56908 ∨
      h % 131072 = 57208 ∨
      h % 131072 = 57244 ∨
      h % 131072 = 57298 ∨
      h % 131072 = 57350 ∨
      h % 131072 = 57414 ∨
      h % 131072 = 57522 ∨
      h % 131072 = 57874 ∨
      h % 131072 = 57926 ∨
      h % 131072 = 58012 ∨
      h % 131072 = 58034 ∨
      h % 131072 = 58060 ∨
      h % 131072 = 58178 ∨
      h % 131072 = 58182 ∨
      h % 131072 = 58204 ∨
      h % 131072 = 58246 ∨
      h % 131072 = 58268 ∨
      h % 131072 = 58738 ∨
      h % 131072 = 58946 ∨
      h % 131072 = 58950 ∨
      h % 131072 = 59058 ∨
      h % 131072 = 59156 ∨
      h % 131072 = 59462 ∨
      h % 131072 = 59570 ∨
      h % 131072 = 59794 ∨
      h % 131072 = 59930 ∨
      h % 131072 = 59954 ∨
      h % 131072 = 60102 ∨
      h % 131072 = 60180 ∨
      h % 131072 = 60274 ∨
      h % 131072 = 60280 ∨
      h % 131072 = 60338 ∨
      h % 131072 = 60598 ∨
      h % 131072 = 60614 ∨
      h % 131072 = 60732 ∨
      h % 131072 = 60896 ∨
      h % 131072 = 60914 ∨
      h % 131072 = 60946 ∨
      h % 131072 = 61004 ∨
      h % 131072 = 61106 ∨
      h % 131072 = 61190 ∨
      h % 131072 = 61304 ∨
      h % 131072 = 61340 ∨
      h % 131072 = 61466 ∨
      h % 131072 = 61506 ∨
      h % 131072 = 61510 ∨
      h % 131072 = 61532 ∨
      h % 131072 = 61618 ∨
      h % 131072 = 61716 ∨
      h % 131072 = 61750 ∨
      h % 131072 = 61856 ∨
      h % 131072 = 61938 ∨
      h % 131072 = 62022 ∨
      h % 131072 = 62072 ∨
      h % 131072 = 62130 ∨
      h % 131072 = 62214 ∨
      h % 131072 = 62356 ∨
      h % 131072 = 62386 ∨
      h % 131072 = 62482 ∨
      h % 131072 = 62908 ∨
      h % 131072 = 63042 ∨
      h % 131072 = 63046 ∨
      h % 131072 = 63052 ∨
      h % 131072 = 63090 ∨
      h % 131072 = 63410 ∨
      h % 131072 = 63420 ∨
      h % 131072 = 63442 ∨
      h % 131072 = 63494 ∨
      h % 131072 = 63558 ∨
      h % 131072 = 63602 ∨
      h % 131072 = 63666 ∨
      h % 131072 = 63782 ∨
      h % 131072 = 63938 ∨
      h % 131072 = 63942 ∨
      h % 131072 = 64018 ∨
      h % 131072 = 64050 ∨
      h % 131072 = 64092 ∨
      h % 131072 = 64134 ∨
      h % 131072 = 64326 ∨
      h % 131072 = 64348 ∨
      h % 131072 = 64412 ∨
      h % 131072 = 64434 ∨
      h % 131072 = 64638 ∨
      h % 131072 = 64962 ∨
      h % 131072 = 65042 ∨
      h % 131072 = 65090 ∨
      h % 131072 = 65094 ∨
      h % 131072 = 65400 ∨
      h % 131072 = 65436 ∨
      h % 131072 = 65462 ∨
      h % 131072 = 65490 ∨
      h % 131072 = 65606 ∨
      h % 131072 = 65714 ∨
      h % 131072 = 65830 ∨
      h % 131072 = 66002 ∨
      h % 131072 = 66046 ∨
      h % 131072 = 66066 ∨
      h % 131072 = 66118 ∨
      h % 131072 = 66204 ∨
      h % 131072 = 66226 ∨
      h % 131072 = 66370 ∨
      h % 131072 = 66374 ∨
      h % 131072 = 66514 ∨
      h % 131072 = 66518 ∨
      h % 131072 = 66578 ∨
      h % 131072 = 66662 ∨
      h % 131072 = 66694 ∨
      h % 131072 = 66748 ∨
      h % 131072 = 67040 ∨
      h % 131072 = 67138 ∨
      h % 131072 = 67218 ∨
      h % 131072 = 67250 ∨
      h % 131072 = 67654 ∨
      h % 131072 = 67762 ∨
      h % 131072 = 68222 ∨
      h % 131072 = 68286 ∨
      h % 131072 = 68466 ∨
      h % 131072 = 68472 ∨
      h % 131072 = 68626 ∨
      h % 131072 = 68734 ∨
      h % 131072 = 68806 ∨
      h % 131072 = 69112 ∨
      h % 131072 = 69138 ∨
      h % 131072 = 69298 ∨
      h % 131072 = 69496 ∨
      h % 131072 = 69532 ∨
      h % 131072 = 69638 ∨
      h % 131072 = 69658 ∨
      h % 131072 = 69702 ∨
      h % 131072 = 69810 ∨
      h % 131072 = 69942 ∨
      h % 131072 = 70014 ∨
      h % 131072 = 70082 ∨
      h % 131072 = 70214 ∨
      h % 131072 = 70216 ∨
      h % 131072 = 70264 ∨
      h % 131072 = 70322 ∨
      h % 131072 = 70520 ∨
      h % 131072 = 70578 ∨
      h % 131072 = 70674 ∨
      h % 131072 = 70844 ∨
      h % 131072 = 70908 ∨
      h % 131072 = 71346 ∨
      h % 131072 = 71372 ∨
      h % 131072 = 71450 ∨
      h % 131072 = 71750 ∨
      h % 131072 = 71832 ∨
      h % 131072 = 71858 ∨
      h % 131072 = 71960 ∨
      h % 131072 = 72130 ∨
      h % 131072 = 72160 ∨
      h % 131072 = 72242 ∨
      h % 131072 = 72540 ∨
      h % 131072 = 72604 ∨
      h % 131072 = 72626 ∨
      h % 131072 = 72892 ∨
      h % 131072 = 73080 ∨
      h % 131072 = 73142 ∨
      h % 131072 = 73184 ∨
      h % 131072 = 73208 ∨
      h % 131072 = 73234 ∨
      h % 131072 = 73236 ∨
      h % 131072 = 73244 ∨
      h % 131072 = 73286 ∨
      h % 131072 = 73292 ∨
      h % 131072 = 73498 ∨
      h % 131072 = 73592 ∨
      h % 131072 = 73628 ∨
      h % 131072 = 73654 ∨
      h % 131072 = 73682 ∨
      h % 131072 = 73734 ∨
      h % 131072 = 73736 ∨
      h % 131072 = 73798 ∨
      h % 131072 = 73906 ∨
      h % 131072 = 74004 ∨
      h % 131072 = 74178 ∨
      h % 131072 = 74188 ∨
      h % 131072 = 74258 ∨
      h % 131072 = 74310 ∨
      h % 131072 = 74418 ∨
      h % 131072 = 74566 ∨
      h % 131072 = 74588 ∨
      h % 131072 = 74616 ∨
      h % 131072 = 74652 ∨
      h % 131072 = 74658 ∨
      h % 131072 = 74706 ∨
      h % 131072 = 75256 ∨
      h % 131072 = 75302 ∨
      h % 131072 = 75334 ∨
      h % 131072 = 75442 ∨
      h % 131072 = 75546 ∨
      h % 131072 = 75590 ∨
      h % 131072 = 75730 ∨
      h % 131072 = 75846 ∨
      h % 131072 = 75954 ∨
      h % 131072 = 76070 ∨
      h % 131072 = 76092 ∨
      h % 131072 = 76178 ∨
      h % 131072 = 76306 ∨
      h % 131072 = 76338 ∨
      h % 131072 = 76468 ∨
      h % 131072 = 76486 ∨
      h % 131072 = 76664 ∨
      h % 131072 = 76722 ∨
      h % 131072 = 76878 ∨
      h % 131072 = 76982 ∨
      h % 131072 = 76998 ∨
      h % 131072 = 77132 ∨
      h % 131072 = 77212 ∨
      h % 131072 = 77280) :
    OriginalPaidRayResidual.Merged (82 + 288 * h) := by
  have hpar : 82 + 288 * h = 82 + 576 * (h / 2) := by omega
  rcases hh with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1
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
  · have hu' : h / 2 = 25907 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22H.meet22_25907 _).1.trans
      (QBDirectMeeting22H.meet22_25907 _).2.symm
  · have hu' : h / 2 = 25919 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22H.meet22_25919 _).1.trans
      (QBDirectMeeting22H.meet22_25919 _).2.symm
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
  · have hu' : h / 2 = 26318 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22H.meet22_26318 _).1.trans
      (QBDirectMeeting22H.meet22_26318 _).2.symm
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
  · have hu' : h / 2 = 26382 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22H.meet22_26382 _).1.trans
      (QBDirectMeeting22H.meet22_26382 _).2.symm
  · have hu' : h / 2 = 1881 + 4096 * (h / 2 / 4096) := by omega
    refine ⟨18, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting18.meet18_1881 _).1.trans
      (QBDirectMeeting18.meet18_1881 _).2.symm
  · have hu' : h / 2 = 26463 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22H.meet22_26463 _).1.trans
      (QBDirectMeeting22H.meet22_26463 _).2.symm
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
  · have hu' : h / 2 = 26701 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22H.meet22_26701 _).1.trans
      (QBDirectMeeting22H.meet22_26701 _).2.symm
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
  · have hu' : h / 2 = 26921 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22H.meet22_26921 _).1.trans
      (QBDirectMeeting22H.meet22_26921 _).2.symm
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
  · have hu' : h / 2 = 27113 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22H.meet22_27113 _).1.trans
      (QBDirectMeeting22H.meet22_27113 _).2.symm
  · have hu' : h / 2 = 27145 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22I.meet22_27145 _).1.trans
      (QBDirectMeeting22I.meet22_27145 _).2.symm
  · have hu' : h / 2 = 27312 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22I.meet22_27312 _).1.trans
      (QBDirectMeeting22I.meet22_27312 _).2.symm
  · have hu' : h / 2 = 11043 + 16384 * (h / 2 / 16384) := by omega
    refine ⟨20, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting20C.meet20_11043 _).1.trans
      (QBDirectMeeting20C.meet20_11043 _).2.symm
  · have hu' : h / 2 = 27433 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22I.meet22_27433 _).1.trans
      (QBDirectMeeting22I.meet22_27433 _).2.symm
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
  · have hu' : h / 2 = 27590 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22I.meet22_27590 _).1.trans
      (QBDirectMeeting22I.meet22_27590 _).2.symm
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
  · have hu' : h / 2 = 27715 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22I.meet22_27715 _).1.trans
      (QBDirectMeeting22I.meet22_27715 _).2.symm
  · have hu' : h / 2 = 27724 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22I.meet22_27724 _).1.trans
      (QBDirectMeeting22I.meet22_27724 _).2.symm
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
  · have hu' : h / 2 = 27788 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22I.meet22_27788 _).1.trans
      (QBDirectMeeting22I.meet22_27788 _).2.symm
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
  · have hu' : h / 2 = 28251 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22I.meet22_28251 _).1.trans
      (QBDirectMeeting22I.meet22_28251 _).2.symm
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
  · have hu' : h / 2 = 29030 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22I.meet22_29030 _).1.trans
      (QBDirectMeeting22I.meet22_29030 _).2.symm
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
  · have hu' : h / 2 = 29123 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22I.meet22_29123 _).1.trans
      (QBDirectMeeting22I.meet22_29123 _).2.symm
  · have hu' : h / 2 = 4558 + 8192 * (h / 2 / 8192) := by omega
    refine ⟨19, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting19A.meet19_4558 _).1.trans
      (QBDirectMeeting19A.meet19_4558 _).2.symm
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
  · have hu' : h / 2 = 29529 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22I.meet22_29529 _).1.trans
      (QBDirectMeeting22I.meet22_29529 _).2.symm
  · have hu' : h / 2 = 29578 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22I.meet22_29578 _).1.trans
      (QBDirectMeeting22I.meet22_29578 _).2.symm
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
  · have hu' : h / 2 = 5321 + 8192 * (h / 2 / 8192) := by omega
    refine ⟨19, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting19B.meet19_5321 _).1.trans
      (QBDirectMeeting19B.meet19_5321 _).2.symm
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
  · have hu' : h / 2 = 30051 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22I.meet22_30051 _).1.trans
      (QBDirectMeeting22I.meet22_30051 _).2.symm
  · have hu' : h / 2 = 30090 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22I.meet22_30090 _).1.trans
      (QBDirectMeeting22I.meet22_30090 _).2.symm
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
  · have hu' : h / 2 = 30307 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22I.meet22_30307 _).1.trans
      (QBDirectMeeting22I.meet22_30307 _).2.symm
  · have hu' : h / 2 = 30366 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22J.meet22_30366 _).1.trans
      (QBDirectMeeting22J.meet22_30366 _).2.symm
  · have hu' : h / 2 = 5872 + 8192 * (h / 2 / 8192) := by omega
    refine ⟨19, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting19B.meet19_5872 _).1.trans
      (QBDirectMeeting19B.meet19_5872 _).2.symm
  · have hu' : h / 2 = 30457 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22J.meet22_30457 _).1.trans
      (QBDirectMeeting22J.meet22_30457 _).2.symm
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
  · have hu' : h / 2 = 30595 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22J.meet22_30595 _).1.trans
      (QBDirectMeeting22J.meet22_30595 _).2.symm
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
  · have hu' : h / 2 = 30766 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22J.meet22_30766 _).1.trans
      (QBDirectMeeting22J.meet22_30766 _).2.symm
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
  · have hu' : h / 2 = 30928 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22J.meet22_30928 _).1.trans
      (QBDirectMeeting22J.meet22_30928 _).2.symm
  · have hu' : h / 2 = 30969 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22J.meet22_30969 _).1.trans
      (QBDirectMeeting22J.meet22_30969 _).2.symm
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
  · have hu' : h / 2 = 31178 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22J.meet22_31178 _).1.trans
      (QBDirectMeeting22J.meet22_31178 _).2.symm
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
  · have hu' : h / 2 = 31526 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22J.meet22_31526 _).1.trans
      (QBDirectMeeting22J.meet22_31526 _).2.symm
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
  · have hu' : h / 2 = 32067 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22J.meet22_32067 _).1.trans
      (QBDirectMeeting22J.meet22_32067 _).2.symm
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
  · have hu' : h / 2 = 32319 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22J.meet22_32319 _).1.trans
      (QBDirectMeeting22J.meet22_32319 _).2.symm
  · have hu' : h / 2 = 16097 + 16384 * (h / 2 / 16384) := by omega
    refine ⟨20, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting20D.meet20_16097 _).1.trans
      (QBDirectMeeting20D.meet20_16097 _).2.symm
  · have hu' : h / 2 = 1801 + 2048 * (h / 2 / 2048) := by omega
    refine ⟨17, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting17.meet17_1801 _).1.trans
      (QBDirectMeeting17.meet17_1801 _).2.symm
  · have hu' : h / 2 = 32545 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22J.meet22_32545 _).1.trans
      (QBDirectMeeting22J.meet22_32545 _).2.symm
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
  · have hu' : h / 2 = 147 + 32768 * (h / 2 / 32768) := by omega
    refine ⟨21, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting21A.meet21_147 _).1.trans
      (QBDirectMeeting21A.meet21_147 _).2.symm
  · have hu' : h / 2 = 33001 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22J.meet22_33001 _).1.trans
      (QBDirectMeeting22J.meet22_33001 _).2.symm
  · have hu' : h / 2 = 33023 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22J.meet22_33023 _).1.trans
      (QBDirectMeeting22J.meet22_33023 _).2.symm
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
  · have hu' : h / 2 = 33257 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22J.meet22_33257 _).1.trans
      (QBDirectMeeting22J.meet22_33257 _).2.symm
  · have hu' : h / 2 = 491 + 32768 * (h / 2 / 32768) := by omega
    refine ⟨21, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting21A.meet21_491 _).1.trans
      (QBDirectMeeting21A.meet21_491 _).2.symm
  · have hu' : h / 2 = 521 + 8192 * (h / 2 / 8192) := by omega
    refine ⟨19, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting19A.meet19_521 _).1.trans
      (QBDirectMeeting19A.meet19_521 _).2.symm
  · have hu' : h / 2 = 33331 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22J.meet22_33331 _).1.trans
      (QBDirectMeeting22J.meet22_33331 _).2.symm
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
  · have hu' : h / 2 = 752 + 32768 * (h / 2 / 32768) := by omega
    refine ⟨21, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting21A.meet21_752 _).1.trans
      (QBDirectMeeting21A.meet21_752 _).2.symm
  · have hu' : h / 2 = 801 + 32768 * (h / 2 / 32768) := by omega
    refine ⟨21, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting21A.meet21_801 _).1.trans
      (QBDirectMeeting21A.meet21_801 _).2.symm
  · have hu' : h / 2 = 33609 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22K.meet22_33609 _).1.trans
      (QBDirectMeeting22K.meet22_33609 _).2.symm
  · have hu' : h / 2 = 857 + 16384 * (h / 2 / 16384) := by omega
    refine ⟨20, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting20A.meet20_857 _).1.trans
      (QBDirectMeeting20A.meet20_857 _).2.symm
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
  · have hu' : h / 2 = 34313 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22K.meet22_34313 _).1.trans
      (QBDirectMeeting22K.meet22_34313 _).2.symm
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
  · have hu' : h / 2 = 35132 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22K.meet22_35132 _).1.trans
      (QBDirectMeeting22K.meet22_35132 _).2.symm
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
  · have hu' : h / 2 = 35454 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22K.meet22_35454 _).1.trans
      (QBDirectMeeting22K.meet22_35454 _).2.symm
  · have hu' : h / 2 = 2905 + 8192 * (h / 2 / 8192) := by omega
    refine ⟨19, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting19A.meet19_2905 _).1.trans
      (QBDirectMeeting19A.meet19_2905 _).2.symm
  · have hu' : h / 2 = 35686 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22K.meet22_35686 _).1.trans
      (QBDirectMeeting22K.meet22_35686 _).2.symm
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
  · have hu' : h / 2 = 36080 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22K.meet22_36080 _).1.trans
      (QBDirectMeeting22K.meet22_36080 _).2.symm
  · have hu' : h / 2 = 36121 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22K.meet22_36121 _).1.trans
      (QBDirectMeeting22K.meet22_36121 _).2.symm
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
  · have hu' : h / 2 = 36313 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22K.meet22_36313 _).1.trans
      (QBDirectMeeting22K.meet22_36313 _).2.symm
  · have hu' : h / 2 = 36446 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22K.meet22_36446 _).1.trans
      (QBDirectMeeting22K.meet22_36446 _).2.symm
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
  · have hu' : h / 2 = 36868 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22K.meet22_36868 _).1.trans
      (QBDirectMeeting22K.meet22_36868 _).2.symm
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
  · have hu' : h / 2 = 37094 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22K.meet22_37094 _).1.trans
      (QBDirectMeeting22K.meet22_37094 _).2.symm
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
  · have hu' : h / 2 = 37308 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22K.meet22_37308 _).1.trans
      (QBDirectMeeting22K.meet22_37308 _).2.symm
  · have hu' : h / 2 = 4558 + 8192 * (h / 2 / 8192) := by omega
    refine ⟨19, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting19A.meet19_4558 _).1.trans
      (QBDirectMeeting19A.meet19_4558 _).2.symm
  · have hu' : h / 2 = 37329 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22K.meet22_37329 _).1.trans
      (QBDirectMeeting22K.meet22_37329 _).2.symm
  · have hu' : h / 2 = 4585 + 16384 * (h / 2 / 16384) := by omega
    refine ⟨20, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting20A.meet20_4585 _).1.trans
      (QBDirectMeeting20A.meet20_4585 _).2.symm
  · have hu' : h / 2 = 37628 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22K.meet22_37628 _).1.trans
      (QBDirectMeeting22K.meet22_37628 _).2.symm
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
  · have hu' : h / 2 = 37773 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22K.meet22_37773 _).1.trans
      (QBDirectMeeting22K.meet22_37773 _).2.symm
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
  · have hu' : h / 2 = 5731 + 32768 * (h / 2 / 32768) := by omega
    refine ⟨21, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting21B.meet21_5731 _).1.trans
      (QBDirectMeeting21B.meet21_5731 _).2.symm
  · have hu' : h / 2 = 38566 + 65536 * (h / 2 / 65536) := by omega
    refine ⟨22, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting22L.meet22_38566 _).1.trans
      (QBDirectMeeting22L.meet22_38566 _).2.symm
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

end CollatzConjecture.PaidSourceEmpty22C
