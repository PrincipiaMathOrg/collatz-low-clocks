import Mathlib
import Collatz.Community.Ledger.QBDirectMeeting18

/-!
# Direct Q(B) meeting at t = 19, B: new classes mod 8192

lean-e, 2026-12-16. Second half of the 26 new t=19 classes mod 8192
(82 total with t=18 lifts, density 82/8192; completeness script-only
audit/verify_lean_e_qb_t19.py, not asserted in Lean).  Each class
meets at t=19 by explicit affine forms for B and 9B-1.  Assembly
q19_of_invariant in QBDirectMeeting19.lean.  General Q(B)/S cover open.
-/

namespace CollatzConjecture.QBDirectMeeting19B

open CollatzConjecture.QBDirectMeeting
open CollatzConjecture.QBDirectMeeting18

theorem meet19_4899 (k : ℕ) :
    shortcutStep^[19] (82 + 576 * (4899 + 8192 * k)) = 1594323 * k + 953471 ∧
    shortcutStep^[19] (9 * (82 + 576 * (4899 + 8192 * k)) - 1) = 1594323 * k + 953471 := by
  constructor
  · have arg_eq : 82 + 576 * (4899 + 8192 * k) = 4718592 * k + 2821906 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (4718592 * k + 2821906) = 2359296 * k + 1410953 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (2359296 * k + 1410953) = 3538944 * k + 2116430 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (3538944 * k + 2116430) = 1769472 * k + 1058215 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (1769472 * k + 1058215) = 2654208 * k + 1587323 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (2654208 * k + 1587323) = 3981312 * k + 2380985 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (3981312 * k + 2380985) = 5971968 * k + 3571478 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (5971968 * k + 3571478) = 2985984 * k + 1785739 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (2985984 * k + 1785739) = 4478976 * k + 2678609 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (4478976 * k + 2678609) = 6718464 * k + 4017914 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (6718464 * k + 4017914) = 3359232 * k + 2008957 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (3359232 * k + 2008957) = 5038848 * k + 3013436 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (5038848 * k + 3013436) = 2519424 * k + 1506718 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (2519424 * k + 1506718) = 1259712 * k + 753359 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (1259712 * k + 753359) = 1889568 * k + 1130039 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (1889568 * k + 1130039) = 2834352 * k + 1695059 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (2834352 * k + 1695059) = 4251528 * k + 2542589 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (4251528 * k + 2542589) = 6377292 * k + 3813884 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (6377292 * k + 3813884) = 3188646 * k + 1906942 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (3188646 * k + 1906942) = 1594323 * k + 953471 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18]
  · have arg_eq : 9 * (82 + 576 * (4899 + 8192 * k)) - 1 = 42467328 * k + 25397153 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (42467328 * k + 25397153) = 63700992 * k + 38095730 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (63700992 * k + 38095730) = 31850496 * k + 19047865 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (31850496 * k + 19047865) = 47775744 * k + 28571798 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (47775744 * k + 28571798) = 23887872 * k + 14285899 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (23887872 * k + 14285899) = 35831808 * k + 21428849 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (35831808 * k + 21428849) = 53747712 * k + 32143274 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (53747712 * k + 32143274) = 26873856 * k + 16071637 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (26873856 * k + 16071637) = 40310784 * k + 24107456 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (40310784 * k + 24107456) = 20155392 * k + 12053728 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (20155392 * k + 12053728) = 10077696 * k + 6026864 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (10077696 * k + 6026864) = 5038848 * k + 3013432 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (5038848 * k + 3013432) = 2519424 * k + 1506716 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (2519424 * k + 1506716) = 1259712 * k + 753358 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (1259712 * k + 753358) = 629856 * k + 376679 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (629856 * k + 376679) = 944784 * k + 565019 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (944784 * k + 565019) = 1417176 * k + 847529 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (1417176 * k + 847529) = 2125764 * k + 1271294 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (2125764 * k + 1271294) = 1062882 * k + 635647 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (1062882 * k + 635647) = 1594323 * k + 953471 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18]

theorem meet19_5321 (k : ℕ) :
    shortcutStep^[19] (82 + 576 * (5321 + 8192 * k)) = 177147 * k + 115067 ∧
    shortcutStep^[19] (9 * (82 + 576 * (5321 + 8192 * k)) - 1) = 177147 * k + 115067 := by
  constructor
  · have arg_eq : 82 + 576 * (5321 + 8192 * k) = 4718592 * k + 3064978 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (4718592 * k + 3064978) = 2359296 * k + 1532489 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (2359296 * k + 1532489) = 3538944 * k + 2298734 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (3538944 * k + 2298734) = 1769472 * k + 1149367 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (1769472 * k + 1149367) = 2654208 * k + 1724051 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (2654208 * k + 1724051) = 3981312 * k + 2586077 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (3981312 * k + 2586077) = 5971968 * k + 3879116 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (5971968 * k + 3879116) = 2985984 * k + 1939558 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (2985984 * k + 1939558) = 1492992 * k + 969779 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (1492992 * k + 969779) = 2239488 * k + 1454669 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (2239488 * k + 1454669) = 3359232 * k + 2182004 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (3359232 * k + 2182004) = 1679616 * k + 1091002 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (1679616 * k + 1091002) = 839808 * k + 545501 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (839808 * k + 545501) = 1259712 * k + 818252 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (1259712 * k + 818252) = 629856 * k + 409126 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (629856 * k + 409126) = 314928 * k + 204563 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (314928 * k + 204563) = 472392 * k + 306845 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (472392 * k + 306845) = 708588 * k + 460268 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (708588 * k + 460268) = 354294 * k + 230134 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (354294 * k + 230134) = 177147 * k + 115067 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18]
  · have arg_eq : 9 * (82 + 576 * (5321 + 8192 * k)) - 1 = 42467328 * k + 27584801 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (42467328 * k + 27584801) = 63700992 * k + 41377202 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (63700992 * k + 41377202) = 31850496 * k + 20688601 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (31850496 * k + 20688601) = 47775744 * k + 31032902 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (47775744 * k + 31032902) = 23887872 * k + 15516451 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (23887872 * k + 15516451) = 35831808 * k + 23274677 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (35831808 * k + 23274677) = 53747712 * k + 34912016 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (53747712 * k + 34912016) = 26873856 * k + 17456008 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (26873856 * k + 17456008) = 13436928 * k + 8728004 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (13436928 * k + 8728004) = 6718464 * k + 4364002 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (6718464 * k + 4364002) = 3359232 * k + 2182001 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (3359232 * k + 2182001) = 5038848 * k + 3273002 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (5038848 * k + 3273002) = 2519424 * k + 1636501 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (2519424 * k + 1636501) = 3779136 * k + 2454752 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (3779136 * k + 2454752) = 1889568 * k + 1227376 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (1889568 * k + 1227376) = 944784 * k + 613688 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (944784 * k + 613688) = 472392 * k + 306844 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (472392 * k + 306844) = 236196 * k + 153422 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (236196 * k + 153422) = 118098 * k + 76711 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (118098 * k + 76711) = 177147 * k + 115067 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18]

theorem meet19_5401 (k : ℕ) :
    shortcutStep^[19] (82 + 576 * (5401 + 8192 * k)) = 531441 * k + 350390 ∧
    shortcutStep^[19] (9 * (82 + 576 * (5401 + 8192 * k)) - 1) = 531441 * k + 350390 := by
  constructor
  · have arg_eq : 82 + 576 * (5401 + 8192 * k) = 4718592 * k + 3111058 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (4718592 * k + 3111058) = 2359296 * k + 1555529 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (2359296 * k + 1555529) = 3538944 * k + 2333294 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (3538944 * k + 2333294) = 1769472 * k + 1166647 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (1769472 * k + 1166647) = 2654208 * k + 1749971 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (2654208 * k + 1749971) = 3981312 * k + 2624957 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (3981312 * k + 2624957) = 5971968 * k + 3937436 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (5971968 * k + 3937436) = 2985984 * k + 1968718 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (2985984 * k + 1968718) = 1492992 * k + 984359 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (1492992 * k + 984359) = 2239488 * k + 1476539 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (2239488 * k + 1476539) = 3359232 * k + 2214809 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (3359232 * k + 2214809) = 5038848 * k + 3322214 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (5038848 * k + 3322214) = 2519424 * k + 1661107 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (2519424 * k + 1661107) = 3779136 * k + 2491661 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (3779136 * k + 2491661) = 5668704 * k + 3737492 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (5668704 * k + 3737492) = 2834352 * k + 1868746 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (2834352 * k + 1868746) = 1417176 * k + 934373 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (1417176 * k + 934373) = 2125764 * k + 1401560 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (2125764 * k + 1401560) = 1062882 * k + 700780 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (1062882 * k + 700780) = 531441 * k + 350390 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18]
  · have arg_eq : 9 * (82 + 576 * (5401 + 8192 * k)) - 1 = 42467328 * k + 27999521 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (42467328 * k + 27999521) = 63700992 * k + 41999282 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (63700992 * k + 41999282) = 31850496 * k + 20999641 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (31850496 * k + 20999641) = 47775744 * k + 31499462 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (47775744 * k + 31499462) = 23887872 * k + 15749731 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (23887872 * k + 15749731) = 35831808 * k + 23624597 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (35831808 * k + 23624597) = 53747712 * k + 35436896 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (53747712 * k + 35436896) = 26873856 * k + 17718448 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (26873856 * k + 17718448) = 13436928 * k + 8859224 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (13436928 * k + 8859224) = 6718464 * k + 4429612 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (6718464 * k + 4429612) = 3359232 * k + 2214806 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (3359232 * k + 2214806) = 1679616 * k + 1107403 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (1679616 * k + 1107403) = 2519424 * k + 1661105 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (2519424 * k + 1661105) = 3779136 * k + 2491658 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (3779136 * k + 2491658) = 1889568 * k + 1245829 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (1889568 * k + 1245829) = 2834352 * k + 1868744 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (2834352 * k + 1868744) = 1417176 * k + 934372 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (1417176 * k + 934372) = 708588 * k + 467186 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (708588 * k + 467186) = 354294 * k + 233593 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (354294 * k + 233593) = 531441 * k + 350390 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18]

theorem meet19_5593 (k : ℕ) :
    shortcutStep^[19] (82 + 576 * (5593 + 8192 * k)) = 531441 * k + 362846 ∧
    shortcutStep^[19] (9 * (82 + 576 * (5593 + 8192 * k)) - 1) = 531441 * k + 362846 := by
  constructor
  · have arg_eq : 82 + 576 * (5593 + 8192 * k) = 4718592 * k + 3221650 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (4718592 * k + 3221650) = 2359296 * k + 1610825 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (2359296 * k + 1610825) = 3538944 * k + 2416238 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (3538944 * k + 2416238) = 1769472 * k + 1208119 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (1769472 * k + 1208119) = 2654208 * k + 1812179 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (2654208 * k + 1812179) = 3981312 * k + 2718269 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (3981312 * k + 2718269) = 5971968 * k + 4077404 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (5971968 * k + 4077404) = 2985984 * k + 2038702 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (2985984 * k + 2038702) = 1492992 * k + 1019351 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (1492992 * k + 1019351) = 2239488 * k + 1529027 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (2239488 * k + 1529027) = 3359232 * k + 2293541 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (3359232 * k + 2293541) = 5038848 * k + 3440312 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (5038848 * k + 3440312) = 2519424 * k + 1720156 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (2519424 * k + 1720156) = 1259712 * k + 860078 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (1259712 * k + 860078) = 629856 * k + 430039 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (629856 * k + 430039) = 944784 * k + 645059 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (944784 * k + 645059) = 1417176 * k + 967589 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (1417176 * k + 967589) = 2125764 * k + 1451384 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (2125764 * k + 1451384) = 1062882 * k + 725692 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (1062882 * k + 725692) = 531441 * k + 362846 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18]
  · have arg_eq : 9 * (82 + 576 * (5593 + 8192 * k)) - 1 = 42467328 * k + 28994849 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (42467328 * k + 28994849) = 63700992 * k + 43492274 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (63700992 * k + 43492274) = 31850496 * k + 21746137 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (31850496 * k + 21746137) = 47775744 * k + 32619206 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (47775744 * k + 32619206) = 23887872 * k + 16309603 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (23887872 * k + 16309603) = 35831808 * k + 24464405 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (35831808 * k + 24464405) = 53747712 * k + 36696608 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (53747712 * k + 36696608) = 26873856 * k + 18348304 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (26873856 * k + 18348304) = 13436928 * k + 9174152 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (13436928 * k + 9174152) = 6718464 * k + 4587076 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (6718464 * k + 4587076) = 3359232 * k + 2293538 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (3359232 * k + 2293538) = 1679616 * k + 1146769 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (1679616 * k + 1146769) = 2519424 * k + 1720154 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (2519424 * k + 1720154) = 1259712 * k + 860077 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (1259712 * k + 860077) = 1889568 * k + 1290116 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (1889568 * k + 1290116) = 944784 * k + 645058 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (944784 * k + 645058) = 472392 * k + 322529 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (472392 * k + 322529) = 708588 * k + 483794 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (708588 * k + 483794) = 354294 * k + 241897 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (354294 * k + 241897) = 531441 * k + 362846 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18]

theorem meet19_5723 (k : ℕ) :
    shortcutStep^[19] (82 + 576 * (5723 + 8192 * k)) = 531441 * k + 371279 ∧
    shortcutStep^[19] (9 * (82 + 576 * (5723 + 8192 * k)) - 1) = 531441 * k + 371279 := by
  constructor
  · have arg_eq : 82 + 576 * (5723 + 8192 * k) = 4718592 * k + 3296530 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (4718592 * k + 3296530) = 2359296 * k + 1648265 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (2359296 * k + 1648265) = 3538944 * k + 2472398 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (3538944 * k + 2472398) = 1769472 * k + 1236199 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (1769472 * k + 1236199) = 2654208 * k + 1854299 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (2654208 * k + 1854299) = 3981312 * k + 2781449 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (3981312 * k + 2781449) = 5971968 * k + 4172174 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (5971968 * k + 4172174) = 2985984 * k + 2086087 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (2985984 * k + 2086087) = 4478976 * k + 3129131 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (4478976 * k + 3129131) = 6718464 * k + 4693697 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (6718464 * k + 4693697) = 10077696 * k + 7040546 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (10077696 * k + 7040546) = 5038848 * k + 3520273 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (5038848 * k + 3520273) = 7558272 * k + 5280410 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (7558272 * k + 5280410) = 3779136 * k + 2640205 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (3779136 * k + 2640205) = 5668704 * k + 3960308 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (5668704 * k + 3960308) = 2834352 * k + 1980154 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (2834352 * k + 1980154) = 1417176 * k + 990077 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (1417176 * k + 990077) = 2125764 * k + 1485116 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (2125764 * k + 1485116) = 1062882 * k + 742558 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (1062882 * k + 742558) = 531441 * k + 371279 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18]
  · have arg_eq : 9 * (82 + 576 * (5723 + 8192 * k)) - 1 = 42467328 * k + 29668769 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (42467328 * k + 29668769) = 63700992 * k + 44503154 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (63700992 * k + 44503154) = 31850496 * k + 22251577 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (31850496 * k + 22251577) = 47775744 * k + 33377366 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (47775744 * k + 33377366) = 23887872 * k + 16688683 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (23887872 * k + 16688683) = 35831808 * k + 25033025 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (35831808 * k + 25033025) = 53747712 * k + 37549538 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (53747712 * k + 37549538) = 26873856 * k + 18774769 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (26873856 * k + 18774769) = 40310784 * k + 28162154 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (40310784 * k + 28162154) = 20155392 * k + 14081077 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (20155392 * k + 14081077) = 30233088 * k + 21121616 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (30233088 * k + 21121616) = 15116544 * k + 10560808 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (15116544 * k + 10560808) = 7558272 * k + 5280404 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (7558272 * k + 5280404) = 3779136 * k + 2640202 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (3779136 * k + 2640202) = 1889568 * k + 1320101 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (1889568 * k + 1320101) = 2834352 * k + 1980152 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (2834352 * k + 1980152) = 1417176 * k + 990076 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (1417176 * k + 990076) = 708588 * k + 495038 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (708588 * k + 495038) = 354294 * k + 247519 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (354294 * k + 247519) = 531441 * k + 371279 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18]

theorem meet19_5872 (k : ℕ) :
    shortcutStep^[19] (82 + 576 * (5872 + 8192 * k)) = 531441 * k + 380945 ∧
    shortcutStep^[19] (9 * (82 + 576 * (5872 + 8192 * k)) - 1) = 531441 * k + 380945 := by
  constructor
  · have arg_eq : 82 + 576 * (5872 + 8192 * k) = 4718592 * k + 3382354 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (4718592 * k + 3382354) = 2359296 * k + 1691177 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (2359296 * k + 1691177) = 3538944 * k + 2536766 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (3538944 * k + 2536766) = 1769472 * k + 1268383 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (1769472 * k + 1268383) = 2654208 * k + 1902575 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (2654208 * k + 1902575) = 3981312 * k + 2853863 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (3981312 * k + 2853863) = 5971968 * k + 4280795 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (5971968 * k + 4280795) = 8957952 * k + 6421193 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (8957952 * k + 6421193) = 13436928 * k + 9631790 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (13436928 * k + 9631790) = 6718464 * k + 4815895 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (6718464 * k + 4815895) = 10077696 * k + 7223843 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (10077696 * k + 7223843) = 15116544 * k + 10835765 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (15116544 * k + 10835765) = 22674816 * k + 16253648 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (22674816 * k + 16253648) = 11337408 * k + 8126824 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (11337408 * k + 8126824) = 5668704 * k + 4063412 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (5668704 * k + 4063412) = 2834352 * k + 2031706 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (2834352 * k + 2031706) = 1417176 * k + 1015853 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (1417176 * k + 1015853) = 2125764 * k + 1523780 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (2125764 * k + 1523780) = 1062882 * k + 761890 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (1062882 * k + 761890) = 531441 * k + 380945 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18]
  · have arg_eq : 9 * (82 + 576 * (5872 + 8192 * k)) - 1 = 42467328 * k + 30441185 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (42467328 * k + 30441185) = 63700992 * k + 45661778 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (63700992 * k + 45661778) = 31850496 * k + 22830889 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (31850496 * k + 22830889) = 47775744 * k + 34246334 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (47775744 * k + 34246334) = 23887872 * k + 17123167 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (23887872 * k + 17123167) = 35831808 * k + 25684751 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (35831808 * k + 25684751) = 53747712 * k + 38527127 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (53747712 * k + 38527127) = 80621568 * k + 57790691 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (80621568 * k + 57790691) = 120932352 * k + 86686037 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (120932352 * k + 86686037) = 181398528 * k + 130029056 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (181398528 * k + 130029056) = 90699264 * k + 65014528 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (90699264 * k + 65014528) = 45349632 * k + 32507264 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (45349632 * k + 32507264) = 22674816 * k + 16253632 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (22674816 * k + 16253632) = 11337408 * k + 8126816 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (11337408 * k + 8126816) = 5668704 * k + 4063408 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (5668704 * k + 4063408) = 2834352 * k + 2031704 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (2834352 * k + 2031704) = 1417176 * k + 1015852 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (1417176 * k + 1015852) = 708588 * k + 507926 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (708588 * k + 507926) = 354294 * k + 253963 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (354294 * k + 253963) = 531441 * k + 380945 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18]

theorem meet19_6282 (k : ℕ) :
    shortcutStep^[19] (82 + 576 * (6282 + 8192 * k)) = 177147 * k + 135848 ∧
    shortcutStep^[19] (9 * (82 + 576 * (6282 + 8192 * k)) - 1) = 177147 * k + 135848 := by
  constructor
  · have arg_eq : 82 + 576 * (6282 + 8192 * k) = 4718592 * k + 3618514 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (4718592 * k + 3618514) = 2359296 * k + 1809257 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (2359296 * k + 1809257) = 3538944 * k + 2713886 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (3538944 * k + 2713886) = 1769472 * k + 1356943 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (1769472 * k + 1356943) = 2654208 * k + 2035415 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (2654208 * k + 2035415) = 3981312 * k + 3053123 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (3981312 * k + 3053123) = 5971968 * k + 4579685 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (5971968 * k + 4579685) = 8957952 * k + 6869528 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (8957952 * k + 6869528) = 4478976 * k + 3434764 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (4478976 * k + 3434764) = 2239488 * k + 1717382 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (2239488 * k + 1717382) = 1119744 * k + 858691 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (1119744 * k + 858691) = 1679616 * k + 1288037 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (1679616 * k + 1288037) = 2519424 * k + 1932056 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (2519424 * k + 1932056) = 1259712 * k + 966028 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (1259712 * k + 966028) = 629856 * k + 483014 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (629856 * k + 483014) = 314928 * k + 241507 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (314928 * k + 241507) = 472392 * k + 362261 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (472392 * k + 362261) = 708588 * k + 543392 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (708588 * k + 543392) = 354294 * k + 271696 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (354294 * k + 271696) = 177147 * k + 135848 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18]
  · have arg_eq : 9 * (82 + 576 * (6282 + 8192 * k)) - 1 = 42467328 * k + 32566625 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (42467328 * k + 32566625) = 63700992 * k + 48849938 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (63700992 * k + 48849938) = 31850496 * k + 24424969 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (31850496 * k + 24424969) = 47775744 * k + 36637454 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (47775744 * k + 36637454) = 23887872 * k + 18318727 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (23887872 * k + 18318727) = 35831808 * k + 27478091 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (35831808 * k + 27478091) = 53747712 * k + 41217137 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (53747712 * k + 41217137) = 80621568 * k + 61825706 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (80621568 * k + 61825706) = 40310784 * k + 30912853 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (40310784 * k + 30912853) = 60466176 * k + 46369280 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (60466176 * k + 46369280) = 30233088 * k + 23184640 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (30233088 * k + 23184640) = 15116544 * k + 11592320 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (15116544 * k + 11592320) = 7558272 * k + 5796160 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (7558272 * k + 5796160) = 3779136 * k + 2898080 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (3779136 * k + 2898080) = 1889568 * k + 1449040 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (1889568 * k + 1449040) = 944784 * k + 724520 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (944784 * k + 724520) = 472392 * k + 362260 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (472392 * k + 362260) = 236196 * k + 181130 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (236196 * k + 181130) = 118098 * k + 90565 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (118098 * k + 90565) = 177147 * k + 135848 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18]

theorem meet19_6945 (k : ℕ) :
    shortcutStep^[19] (82 + 576 * (6945 + 8192 * k)) = 177147 * k + 150185 ∧
    shortcutStep^[19] (9 * (82 + 576 * (6945 + 8192 * k)) - 1) = 177147 * k + 150185 := by
  constructor
  · have arg_eq : 82 + 576 * (6945 + 8192 * k) = 4718592 * k + 4000402 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (4718592 * k + 4000402) = 2359296 * k + 2000201 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (2359296 * k + 2000201) = 3538944 * k + 3000302 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (3538944 * k + 3000302) = 1769472 * k + 1500151 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (1769472 * k + 1500151) = 2654208 * k + 2250227 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (2654208 * k + 2250227) = 3981312 * k + 3375341 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (3981312 * k + 3375341) = 5971968 * k + 5063012 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (5971968 * k + 5063012) = 2985984 * k + 2531506 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (2985984 * k + 2531506) = 1492992 * k + 1265753 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (1492992 * k + 1265753) = 2239488 * k + 1898630 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (2239488 * k + 1898630) = 1119744 * k + 949315 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (1119744 * k + 949315) = 1679616 * k + 1423973 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (1679616 * k + 1423973) = 2519424 * k + 2135960 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (2519424 * k + 2135960) = 1259712 * k + 1067980 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (1259712 * k + 1067980) = 629856 * k + 533990 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (629856 * k + 533990) = 314928 * k + 266995 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (314928 * k + 266995) = 472392 * k + 400493 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (472392 * k + 400493) = 708588 * k + 600740 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (708588 * k + 600740) = 354294 * k + 300370 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (354294 * k + 300370) = 177147 * k + 150185 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18]
  · have arg_eq : 9 * (82 + 576 * (6945 + 8192 * k)) - 1 = 42467328 * k + 36003617 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (42467328 * k + 36003617) = 63700992 * k + 54005426 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (63700992 * k + 54005426) = 31850496 * k + 27002713 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (31850496 * k + 27002713) = 47775744 * k + 40504070 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (47775744 * k + 40504070) = 23887872 * k + 20252035 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (23887872 * k + 20252035) = 35831808 * k + 30378053 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (35831808 * k + 30378053) = 53747712 * k + 45567080 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (53747712 * k + 45567080) = 26873856 * k + 22783540 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (26873856 * k + 22783540) = 13436928 * k + 11391770 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (13436928 * k + 11391770) = 6718464 * k + 5695885 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (6718464 * k + 5695885) = 10077696 * k + 8543828 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (10077696 * k + 8543828) = 5038848 * k + 4271914 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (5038848 * k + 4271914) = 2519424 * k + 2135957 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (2519424 * k + 2135957) = 3779136 * k + 3203936 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (3779136 * k + 3203936) = 1889568 * k + 1601968 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (1889568 * k + 1601968) = 944784 * k + 800984 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (944784 * k + 800984) = 472392 * k + 400492 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (472392 * k + 400492) = 236196 * k + 200246 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (236196 * k + 200246) = 118098 * k + 100123 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (118098 * k + 100123) = 177147 * k + 150185 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18]

theorem meet19_7145 (k : ℕ) :
    shortcutStep^[19] (82 + 576 * (7145 + 8192 * k)) = 531441 * k + 463529 ∧
    shortcutStep^[19] (9 * (82 + 576 * (7145 + 8192 * k)) - 1) = 531441 * k + 463529 := by
  constructor
  · have arg_eq : 82 + 576 * (7145 + 8192 * k) = 4718592 * k + 4115602 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (4718592 * k + 4115602) = 2359296 * k + 2057801 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (2359296 * k + 2057801) = 3538944 * k + 3086702 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (3538944 * k + 3086702) = 1769472 * k + 1543351 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (1769472 * k + 1543351) = 2654208 * k + 2315027 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (2654208 * k + 2315027) = 3981312 * k + 3472541 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (3981312 * k + 3472541) = 5971968 * k + 5208812 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (5971968 * k + 5208812) = 2985984 * k + 2604406 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (2985984 * k + 2604406) = 1492992 * k + 1302203 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (1492992 * k + 1302203) = 2239488 * k + 1953305 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (2239488 * k + 1953305) = 3359232 * k + 2929958 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (3359232 * k + 2929958) = 1679616 * k + 1464979 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (1679616 * k + 1464979) = 2519424 * k + 2197469 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (2519424 * k + 2197469) = 3779136 * k + 3296204 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (3779136 * k + 3296204) = 1889568 * k + 1648102 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (1889568 * k + 1648102) = 944784 * k + 824051 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (944784 * k + 824051) = 1417176 * k + 1236077 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (1417176 * k + 1236077) = 2125764 * k + 1854116 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (2125764 * k + 1854116) = 1062882 * k + 927058 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (1062882 * k + 927058) = 531441 * k + 463529 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18]
  · have arg_eq : 9 * (82 + 576 * (7145 + 8192 * k)) - 1 = 42467328 * k + 37040417 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (42467328 * k + 37040417) = 63700992 * k + 55560626 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (63700992 * k + 55560626) = 31850496 * k + 27780313 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (31850496 * k + 27780313) = 47775744 * k + 41670470 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (47775744 * k + 41670470) = 23887872 * k + 20835235 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (23887872 * k + 20835235) = 35831808 * k + 31252853 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (35831808 * k + 31252853) = 53747712 * k + 46879280 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (53747712 * k + 46879280) = 26873856 * k + 23439640 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (26873856 * k + 23439640) = 13436928 * k + 11719820 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (13436928 * k + 11719820) = 6718464 * k + 5859910 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (6718464 * k + 5859910) = 3359232 * k + 2929955 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (3359232 * k + 2929955) = 5038848 * k + 4394933 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (5038848 * k + 4394933) = 7558272 * k + 6592400 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (7558272 * k + 6592400) = 3779136 * k + 3296200 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (3779136 * k + 3296200) = 1889568 * k + 1648100 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (1889568 * k + 1648100) = 944784 * k + 824050 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (944784 * k + 824050) = 472392 * k + 412025 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (472392 * k + 412025) = 708588 * k + 618038 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (708588 * k + 618038) = 354294 * k + 309019 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (354294 * k + 309019) = 531441 * k + 463529 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18]

theorem meet19_7315 (k : ℕ) :
    shortcutStep^[19] (82 + 576 * (7315 + 8192 * k)) = 177147 * k + 158186 ∧
    shortcutStep^[19] (9 * (82 + 576 * (7315 + 8192 * k)) - 1) = 177147 * k + 158186 := by
  constructor
  · have arg_eq : 82 + 576 * (7315 + 8192 * k) = 4718592 * k + 4213522 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (4718592 * k + 4213522) = 2359296 * k + 2106761 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (2359296 * k + 2106761) = 3538944 * k + 3160142 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (3538944 * k + 3160142) = 1769472 * k + 1580071 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (1769472 * k + 1580071) = 2654208 * k + 2370107 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (2654208 * k + 2370107) = 3981312 * k + 3555161 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (3981312 * k + 3555161) = 5971968 * k + 5332742 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (5971968 * k + 5332742) = 2985984 * k + 2666371 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (2985984 * k + 2666371) = 4478976 * k + 3999557 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (4478976 * k + 3999557) = 6718464 * k + 5999336 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (6718464 * k + 5999336) = 3359232 * k + 2999668 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (3359232 * k + 2999668) = 1679616 * k + 1499834 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (1679616 * k + 1499834) = 839808 * k + 749917 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (839808 * k + 749917) = 1259712 * k + 1124876 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (1259712 * k + 1124876) = 629856 * k + 562438 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (629856 * k + 562438) = 314928 * k + 281219 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (314928 * k + 281219) = 472392 * k + 421829 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (472392 * k + 421829) = 708588 * k + 632744 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (708588 * k + 632744) = 354294 * k + 316372 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (354294 * k + 316372) = 177147 * k + 158186 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18]
  · have arg_eq : 9 * (82 + 576 * (7315 + 8192 * k)) - 1 = 42467328 * k + 37921697 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (42467328 * k + 37921697) = 63700992 * k + 56882546 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (63700992 * k + 56882546) = 31850496 * k + 28441273 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (31850496 * k + 28441273) = 47775744 * k + 42661910 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (47775744 * k + 42661910) = 23887872 * k + 21330955 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (23887872 * k + 21330955) = 35831808 * k + 31996433 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (35831808 * k + 31996433) = 53747712 * k + 47994650 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (53747712 * k + 47994650) = 26873856 * k + 23997325 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (26873856 * k + 23997325) = 40310784 * k + 35995988 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (40310784 * k + 35995988) = 20155392 * k + 17997994 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (20155392 * k + 17997994) = 10077696 * k + 8998997 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (10077696 * k + 8998997) = 15116544 * k + 13498496 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (15116544 * k + 13498496) = 7558272 * k + 6749248 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (7558272 * k + 6749248) = 3779136 * k + 3374624 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (3779136 * k + 3374624) = 1889568 * k + 1687312 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (1889568 * k + 1687312) = 944784 * k + 843656 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (944784 * k + 843656) = 472392 * k + 421828 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (472392 * k + 421828) = 236196 * k + 210914 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (236196 * k + 210914) = 118098 * k + 105457 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (118098 * k + 105457) = 177147 * k + 158186 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18]

theorem meet19_7395 (k : ℕ) :
    shortcutStep^[19] (82 + 576 * (7395 + 8192 * k)) = 531441 * k + 479747 ∧
    shortcutStep^[19] (9 * (82 + 576 * (7395 + 8192 * k)) - 1) = 531441 * k + 479747 := by
  constructor
  · have arg_eq : 82 + 576 * (7395 + 8192 * k) = 4718592 * k + 4259602 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (4718592 * k + 4259602) = 2359296 * k + 2129801 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (2359296 * k + 2129801) = 3538944 * k + 3194702 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (3538944 * k + 3194702) = 1769472 * k + 1597351 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (1769472 * k + 1597351) = 2654208 * k + 2396027 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (2654208 * k + 2396027) = 3981312 * k + 3594041 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (3981312 * k + 3594041) = 5971968 * k + 5391062 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (5971968 * k + 5391062) = 2985984 * k + 2695531 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (2985984 * k + 2695531) = 4478976 * k + 4043297 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (4478976 * k + 4043297) = 6718464 * k + 6064946 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (6718464 * k + 6064946) = 3359232 * k + 3032473 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (3359232 * k + 3032473) = 5038848 * k + 4548710 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (5038848 * k + 4548710) = 2519424 * k + 2274355 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (2519424 * k + 2274355) = 3779136 * k + 3411533 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (3779136 * k + 3411533) = 5668704 * k + 5117300 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (5668704 * k + 5117300) = 2834352 * k + 2558650 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (2834352 * k + 2558650) = 1417176 * k + 1279325 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (1417176 * k + 1279325) = 2125764 * k + 1918988 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (2125764 * k + 1918988) = 1062882 * k + 959494 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (1062882 * k + 959494) = 531441 * k + 479747 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18]
  · have arg_eq : 9 * (82 + 576 * (7395 + 8192 * k)) - 1 = 42467328 * k + 38336417 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (42467328 * k + 38336417) = 63700992 * k + 57504626 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (63700992 * k + 57504626) = 31850496 * k + 28752313 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (31850496 * k + 28752313) = 47775744 * k + 43128470 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (47775744 * k + 43128470) = 23887872 * k + 21564235 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (23887872 * k + 21564235) = 35831808 * k + 32346353 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (35831808 * k + 32346353) = 53747712 * k + 48519530 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (53747712 * k + 48519530) = 26873856 * k + 24259765 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (26873856 * k + 24259765) = 40310784 * k + 36389648 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (40310784 * k + 36389648) = 20155392 * k + 18194824 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (20155392 * k + 18194824) = 10077696 * k + 9097412 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (10077696 * k + 9097412) = 5038848 * k + 4548706 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (5038848 * k + 4548706) = 2519424 * k + 2274353 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (2519424 * k + 2274353) = 3779136 * k + 3411530 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (3779136 * k + 3411530) = 1889568 * k + 1705765 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (1889568 * k + 1705765) = 2834352 * k + 2558648 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (2834352 * k + 2558648) = 1417176 * k + 1279324 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (1417176 * k + 1279324) = 708588 * k + 639662 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (708588 * k + 639662) = 354294 * k + 319831 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (354294 * k + 319831) = 531441 * k + 479747 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18]

theorem meet19_7433 (k : ℕ) :
    shortcutStep^[19] (82 + 576 * (7433 + 8192 * k)) = 531441 * k + 482213 ∧
    shortcutStep^[19] (9 * (82 + 576 * (7433 + 8192 * k)) - 1) = 531441 * k + 482213 := by
  constructor
  · have arg_eq : 82 + 576 * (7433 + 8192 * k) = 4718592 * k + 4281490 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (4718592 * k + 4281490) = 2359296 * k + 2140745 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (2359296 * k + 2140745) = 3538944 * k + 3211118 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (3538944 * k + 3211118) = 1769472 * k + 1605559 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (1769472 * k + 1605559) = 2654208 * k + 2408339 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (2654208 * k + 2408339) = 3981312 * k + 3612509 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (3981312 * k + 3612509) = 5971968 * k + 5418764 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (5971968 * k + 5418764) = 2985984 * k + 2709382 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (2985984 * k + 2709382) = 1492992 * k + 1354691 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (1492992 * k + 1354691) = 2239488 * k + 2032037 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (2239488 * k + 2032037) = 3359232 * k + 3048056 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (3359232 * k + 3048056) = 1679616 * k + 1524028 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (1679616 * k + 1524028) = 839808 * k + 762014 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (839808 * k + 762014) = 419904 * k + 381007 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (419904 * k + 381007) = 629856 * k + 571511 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (629856 * k + 571511) = 944784 * k + 857267 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (944784 * k + 857267) = 1417176 * k + 1285901 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (1417176 * k + 1285901) = 2125764 * k + 1928852 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (2125764 * k + 1928852) = 1062882 * k + 964426 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (1062882 * k + 964426) = 531441 * k + 482213 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18]
  · have arg_eq : 9 * (82 + 576 * (7433 + 8192 * k)) - 1 = 42467328 * k + 38533409 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (42467328 * k + 38533409) = 63700992 * k + 57800114 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (63700992 * k + 57800114) = 31850496 * k + 28900057 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (31850496 * k + 28900057) = 47775744 * k + 43350086 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (47775744 * k + 43350086) = 23887872 * k + 21675043 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (23887872 * k + 21675043) = 35831808 * k + 32512565 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (35831808 * k + 32512565) = 53747712 * k + 48768848 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (53747712 * k + 48768848) = 26873856 * k + 24384424 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (26873856 * k + 24384424) = 13436928 * k + 12192212 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (13436928 * k + 12192212) = 6718464 * k + 6096106 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (6718464 * k + 6096106) = 3359232 * k + 3048053 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (3359232 * k + 3048053) = 5038848 * k + 4572080 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (5038848 * k + 4572080) = 2519424 * k + 2286040 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (2519424 * k + 2286040) = 1259712 * k + 1143020 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (1259712 * k + 1143020) = 629856 * k + 571510 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (629856 * k + 571510) = 314928 * k + 285755 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (314928 * k + 285755) = 472392 * k + 428633 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (472392 * k + 428633) = 708588 * k + 642950 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (708588 * k + 642950) = 354294 * k + 321475 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (354294 * k + 321475) = 531441 * k + 482213 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18]

theorem meet19_7587 (k : ℕ) :
    shortcutStep^[19] (82 + 576 * (7587 + 8192 * k)) = 531441 * k + 492203 ∧
    shortcutStep^[19] (9 * (82 + 576 * (7587 + 8192 * k)) - 1) = 531441 * k + 492203 := by
  constructor
  · have arg_eq : 82 + 576 * (7587 + 8192 * k) = 4718592 * k + 4370194 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (4718592 * k + 4370194) = 2359296 * k + 2185097 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (2359296 * k + 2185097) = 3538944 * k + 3277646 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (3538944 * k + 3277646) = 1769472 * k + 1638823 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (1769472 * k + 1638823) = 2654208 * k + 2458235 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (2654208 * k + 2458235) = 3981312 * k + 3687353 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (3981312 * k + 3687353) = 5971968 * k + 5531030 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (5971968 * k + 5531030) = 2985984 * k + 2765515 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (2985984 * k + 2765515) = 4478976 * k + 4148273 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (4478976 * k + 4148273) = 6718464 * k + 6222410 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (6718464 * k + 6222410) = 3359232 * k + 3111205 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (3359232 * k + 3111205) = 5038848 * k + 4666808 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (5038848 * k + 4666808) = 2519424 * k + 2333404 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (2519424 * k + 2333404) = 1259712 * k + 1166702 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (1259712 * k + 1166702) = 629856 * k + 583351 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (629856 * k + 583351) = 944784 * k + 875027 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (944784 * k + 875027) = 1417176 * k + 1312541 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (1417176 * k + 1312541) = 2125764 * k + 1968812 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (2125764 * k + 1968812) = 1062882 * k + 984406 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (1062882 * k + 984406) = 531441 * k + 492203 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18]
  · have arg_eq : 9 * (82 + 576 * (7587 + 8192 * k)) - 1 = 42467328 * k + 39331745 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (42467328 * k + 39331745) = 63700992 * k + 58997618 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (63700992 * k + 58997618) = 31850496 * k + 29498809 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (31850496 * k + 29498809) = 47775744 * k + 44248214 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (47775744 * k + 44248214) = 23887872 * k + 22124107 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (23887872 * k + 22124107) = 35831808 * k + 33186161 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (35831808 * k + 33186161) = 53747712 * k + 49779242 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (53747712 * k + 49779242) = 26873856 * k + 24889621 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (26873856 * k + 24889621) = 40310784 * k + 37334432 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (40310784 * k + 37334432) = 20155392 * k + 18667216 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (20155392 * k + 18667216) = 10077696 * k + 9333608 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (10077696 * k + 9333608) = 5038848 * k + 4666804 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (5038848 * k + 4666804) = 2519424 * k + 2333402 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (2519424 * k + 2333402) = 1259712 * k + 1166701 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (1259712 * k + 1166701) = 1889568 * k + 1750052 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (1889568 * k + 1750052) = 944784 * k + 875026 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (944784 * k + 875026) = 472392 * k + 437513 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (472392 * k + 437513) = 708588 * k + 656270 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (708588 * k + 656270) = 354294 * k + 328135 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (354294 * k + 328135) = 531441 * k + 492203 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18]

end CollatzConjecture.QBDirectMeeting19B
