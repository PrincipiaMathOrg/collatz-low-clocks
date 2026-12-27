-- Owner-terminal contact identities for owners 1430 and 2815, and the
-- resulting Q transport (notes n-911da2078f, n-09f1ef7226). All iterate
-- identities are single-branch affine: at every step the slope is even,
-- so the parity (hence the shortcutStep branch) is constant along each
-- arm. B1430 = 241131826 + 241864704u, C1430 = 173419099282 + 173946175488u;
-- B2815 = 62972722 + 241864704u, C2815 = 362313774226 + 1391569403904u.
-- The Six/special/Guard-Live314 chart conditions and the price hinge
-- (not-Paid) are not formalized here; they are outside the contact
-- identities themselves.
import Collatz.Community.Ledger.NativeUpperPathAPI
import Collatz.Community.Ledger.PhiReachBound
import Mathlib

namespace CollatzConjecture.OwnerTerminalContacts

open PhiReachBound (step_even step_odd)

theorem iff_iterate {P : ℕ → Prop} (hP : ∀ n, P n ↔ P (shortcutStep n)) :
    ∀ (k n : ℕ), P n ↔ P (shortcutStep^[k] n) := by
  intro k
  induction k with
  | zero => intro n; simp
  | succ k ih =>
    intro n
    rw [Function.iterate_succ_apply]
    exact (hP n).trans (ih (shortcutStep n))

theorem q_of_q {P : ℕ → Prop} (hP : ∀ n, P n ↔ P (shortcutStep n))
    {B C b1 c1 b2 c2 : ℕ}
    (harm1 : shortcutStep^[b1] (9 * B - 1) = shortcutStep^[c1] (9 * C - 1))
    (harm2 : shortcutStep^[b2] B = shortcutStep^[c2] C)
    (hQ : NativeUpperPathAPI.Q P B) : NativeUpperPathAPI.Q P C := by
  have e2 : P B ↔ P C :=
    (iff_iterate hP b2 B).trans (by rw [harm2]; exact (iff_iterate hP c2 C).symm)
  have e1 : P (9 * B - 1) ↔ P (9 * C - 1) :=
    (iff_iterate hP b1 (9 * B - 1)).trans
      (by rw [harm1]; exact (iff_iterate hP c1 (9 * C - 1)).symm)
  exact e2.symm.trans (hQ.trans e1)

theorem iter1430_B9 (u : ℕ) :
    shortcutStep^[12] (9 * (241131826 + 241864704 * u) - 1) = 128748854 + 129140163 * u := by
  have h1 : shortcutStep (9 * (241131826 + 241864704 * u) - 1) = 3255279650 + 3265173504 * u := by
    rw [step_odd (by omega)]; omega
  have h2 : shortcutStep (3255279650 + 3265173504 * u) = 1627639825 + 1632586752 * u := by
    rw [step_even (by omega)]; omega
  have h3 : shortcutStep (1627639825 + 1632586752 * u) = 2441459738 + 2448880128 * u := by
    rw [step_odd (by omega)]; omega
  have h4 : shortcutStep (2441459738 + 2448880128 * u) = 1220729869 + 1224440064 * u := by
    rw [step_even (by omega)]; omega
  have h5 : shortcutStep (1220729869 + 1224440064 * u) = 1831094804 + 1836660096 * u := by
    rw [step_odd (by omega)]; omega
  have h6 : shortcutStep (1831094804 + 1836660096 * u) = 915547402 + 918330048 * u := by
    rw [step_even (by omega)]; omega
  have h7 : shortcutStep (915547402 + 918330048 * u) = 457773701 + 459165024 * u := by
    rw [step_even (by omega)]; omega
  have h8 : shortcutStep (457773701 + 459165024 * u) = 686660552 + 688747536 * u := by
    rw [step_odd (by omega)]; omega
  have h9 : shortcutStep (686660552 + 688747536 * u) = 343330276 + 344373768 * u := by
    rw [step_even (by omega)]; omega
  have h10 : shortcutStep (343330276 + 344373768 * u) = 171665138 + 172186884 * u := by
    rw [step_even (by omega)]; omega
  have h11 : shortcutStep (171665138 + 172186884 * u) = 85832569 + 86093442 * u := by
    rw [step_even (by omega)]; omega
  have h12 : shortcutStep (85832569 + 86093442 * u) = 128748854 + 129140163 * u := by
    rw [step_odd (by omega)]; omega
  rw [Function.iterate_succ_apply, h1, Function.iterate_succ_apply, h2, Function.iterate_succ_apply, h3, Function.iterate_succ_apply, h4, Function.iterate_succ_apply, h5, Function.iterate_succ_apply, h6, Function.iterate_succ_apply, h7, Function.iterate_succ_apply, h8, Function.iterate_succ_apply, h9, Function.iterate_succ_apply, h10, Function.iterate_succ_apply, h11, Function.iterate_one, h12]

theorem iter1430_C9 (u : ℕ) :
    shortcutStep^[31] (9 * (173419099282 + 173946175488 * u) - 1) = 128748854 + 129140163 * u := by
  have h1 : shortcutStep (9 * (173419099282 + 173946175488 * u) - 1) = 2341157840306 + 2348273369088 * u := by
    rw [step_odd (by omega)]; omega
  have h2 : shortcutStep (2341157840306 + 2348273369088 * u) = 1170578920153 + 1174136684544 * u := by
    rw [step_even (by omega)]; omega
  have h3 : shortcutStep (1170578920153 + 1174136684544 * u) = 1755868380230 + 1761205026816 * u := by
    rw [step_odd (by omega)]; omega
  have h4 : shortcutStep (1755868380230 + 1761205026816 * u) = 877934190115 + 880602513408 * u := by
    rw [step_even (by omega)]; omega
  have h5 : shortcutStep (877934190115 + 880602513408 * u) = 1316901285173 + 1320903770112 * u := by
    rw [step_odd (by omega)]; omega
  have h6 : shortcutStep (1316901285173 + 1320903770112 * u) = 1975351927760 + 1981355655168 * u := by
    rw [step_odd (by omega)]; omega
  have h7 : shortcutStep (1975351927760 + 1981355655168 * u) = 987675963880 + 990677827584 * u := by
    rw [step_even (by omega)]; omega
  have h8 : shortcutStep (987675963880 + 990677827584 * u) = 493837981940 + 495338913792 * u := by
    rw [step_even (by omega)]; omega
  have h9 : shortcutStep (493837981940 + 495338913792 * u) = 246918990970 + 247669456896 * u := by
    rw [step_even (by omega)]; omega
  have h10 : shortcutStep (246918990970 + 247669456896 * u) = 123459495485 + 123834728448 * u := by
    rw [step_even (by omega)]; omega
  have h11 : shortcutStep (123459495485 + 123834728448 * u) = 185189243228 + 185752092672 * u := by
    rw [step_odd (by omega)]; omega
  have h12 : shortcutStep (185189243228 + 185752092672 * u) = 92594621614 + 92876046336 * u := by
    rw [step_even (by omega)]; omega
  have h13 : shortcutStep (92594621614 + 92876046336 * u) = 46297310807 + 46438023168 * u := by
    rw [step_even (by omega)]; omega
  have h14 : shortcutStep (46297310807 + 46438023168 * u) = 69445966211 + 69657034752 * u := by
    rw [step_odd (by omega)]; omega
  have h15 : shortcutStep (69445966211 + 69657034752 * u) = 104168949317 + 104485552128 * u := by
    rw [step_odd (by omega)]; omega
  have h16 : shortcutStep (104168949317 + 104485552128 * u) = 156253423976 + 156728328192 * u := by
    rw [step_odd (by omega)]; omega
  have h17 : shortcutStep (156253423976 + 156728328192 * u) = 78126711988 + 78364164096 * u := by
    rw [step_even (by omega)]; omega
  have h18 : shortcutStep (78126711988 + 78364164096 * u) = 39063355994 + 39182082048 * u := by
    rw [step_even (by omega)]; omega
  have h19 : shortcutStep (39063355994 + 39182082048 * u) = 19531677997 + 19591041024 * u := by
    rw [step_even (by omega)]; omega
  have h20 : shortcutStep (19531677997 + 19591041024 * u) = 29297516996 + 29386561536 * u := by
    rw [step_odd (by omega)]; omega
  have h21 : shortcutStep (29297516996 + 29386561536 * u) = 14648758498 + 14693280768 * u := by
    rw [step_even (by omega)]; omega
  have h22 : shortcutStep (14648758498 + 14693280768 * u) = 7324379249 + 7346640384 * u := by
    rw [step_even (by omega)]; omega
  have h23 : shortcutStep (7324379249 + 7346640384 * u) = 10986568874 + 11019960576 * u := by
    rw [step_odd (by omega)]; omega
  have h24 : shortcutStep (10986568874 + 11019960576 * u) = 5493284437 + 5509980288 * u := by
    rw [step_even (by omega)]; omega
  have h25 : shortcutStep (5493284437 + 5509980288 * u) = 8239926656 + 8264970432 * u := by
    rw [step_odd (by omega)]; omega
  have h26 : shortcutStep (8239926656 + 8264970432 * u) = 4119963328 + 4132485216 * u := by
    rw [step_even (by omega)]; omega
  have h27 : shortcutStep (4119963328 + 4132485216 * u) = 2059981664 + 2066242608 * u := by
    rw [step_even (by omega)]; omega
  have h28 : shortcutStep (2059981664 + 2066242608 * u) = 1029990832 + 1033121304 * u := by
    rw [step_even (by omega)]; omega
  have h29 : shortcutStep (1029990832 + 1033121304 * u) = 514995416 + 516560652 * u := by
    rw [step_even (by omega)]; omega
  have h30 : shortcutStep (514995416 + 516560652 * u) = 257497708 + 258280326 * u := by
    rw [step_even (by omega)]; omega
  have h31 : shortcutStep (257497708 + 258280326 * u) = 128748854 + 129140163 * u := by
    rw [step_even (by omega)]; omega
  rw [Function.iterate_succ_apply, h1, Function.iterate_succ_apply, h2, Function.iterate_succ_apply, h3, Function.iterate_succ_apply, h4, Function.iterate_succ_apply, h5, Function.iterate_succ_apply, h6, Function.iterate_succ_apply, h7, Function.iterate_succ_apply, h8, Function.iterate_succ_apply, h9, Function.iterate_succ_apply, h10, Function.iterate_succ_apply, h11, Function.iterate_succ_apply, h12, Function.iterate_succ_apply, h13, Function.iterate_succ_apply, h14, Function.iterate_succ_apply, h15, Function.iterate_succ_apply, h16, Function.iterate_succ_apply, h17, Function.iterate_succ_apply, h18, Function.iterate_succ_apply, h19, Function.iterate_succ_apply, h20, Function.iterate_succ_apply, h21, Function.iterate_succ_apply, h22, Function.iterate_succ_apply, h23, Function.iterate_succ_apply, h24, Function.iterate_succ_apply, h25, Function.iterate_succ_apply, h26, Function.iterate_succ_apply, h27, Function.iterate_succ_apply, h28, Function.iterate_succ_apply, h29, Function.iterate_succ_apply, h30, Function.iterate_one, h31]

theorem iter1430_B15 (w : ℕ) :
    shortcutStep^[15] (241131826 + 241864704 * (7 + 8 * w)) = 129091250 + 129140163 * w := by
  have h1 : shortcutStep (241131826 + 241864704 * (7 + 8 * w)) = 967092377 + 967458816 * w := by
    rw [step_even (by omega)]; omega
  have h2 : shortcutStep (967092377 + 967458816 * w) = 1450638566 + 1451188224 * w := by
    rw [step_odd (by omega)]; omega
  have h3 : shortcutStep (1450638566 + 1451188224 * w) = 725319283 + 725594112 * w := by
    rw [step_even (by omega)]; omega
  have h4 : shortcutStep (725319283 + 725594112 * w) = 1087978925 + 1088391168 * w := by
    rw [step_odd (by omega)]; omega
  have h5 : shortcutStep (1087978925 + 1088391168 * w) = 1631968388 + 1632586752 * w := by
    rw [step_odd (by omega)]; omega
  have h6 : shortcutStep (1631968388 + 1632586752 * w) = 815984194 + 816293376 * w := by
    rw [step_even (by omega)]; omega
  have h7 : shortcutStep (815984194 + 816293376 * w) = 407992097 + 408146688 * w := by
    rw [step_even (by omega)]; omega
  have h8 : shortcutStep (407992097 + 408146688 * w) = 611988146 + 612220032 * w := by
    rw [step_odd (by omega)]; omega
  have h9 : shortcutStep (611988146 + 612220032 * w) = 305994073 + 306110016 * w := by
    rw [step_even (by omega)]; omega
  have h10 : shortcutStep (305994073 + 306110016 * w) = 458991110 + 459165024 * w := by
    rw [step_odd (by omega)]; omega
  have h11 : shortcutStep (458991110 + 459165024 * w) = 229495555 + 229582512 * w := by
    rw [step_even (by omega)]; omega
  have h12 : shortcutStep (229495555 + 229582512 * w) = 344243333 + 344373768 * w := by
    rw [step_odd (by omega)]; omega
  have h13 : shortcutStep (344243333 + 344373768 * w) = 516365000 + 516560652 * w := by
    rw [step_odd (by omega)]; omega
  have h14 : shortcutStep (516365000 + 516560652 * w) = 258182500 + 258280326 * w := by
    rw [step_even (by omega)]; omega
  have h15 : shortcutStep (258182500 + 258280326 * w) = 129091250 + 129140163 * w := by
    rw [step_even (by omega)]; omega
  rw [Function.iterate_succ_apply, h1, Function.iterate_succ_apply, h2, Function.iterate_succ_apply, h3, Function.iterate_succ_apply, h4, Function.iterate_succ_apply, h5, Function.iterate_succ_apply, h6, Function.iterate_succ_apply, h7, Function.iterate_succ_apply, h8, Function.iterate_succ_apply, h9, Function.iterate_succ_apply, h10, Function.iterate_succ_apply, h11, Function.iterate_succ_apply, h12, Function.iterate_succ_apply, h13, Function.iterate_succ_apply, h14, Function.iterate_one, h15]

theorem iter1430_C34 (w : ℕ) :
    shortcutStep^[34] (173419099282 + 173946175488 * (7 + 8 * w)) = 129091250 + 129140163 * w := by
  have h1 : shortcutStep (173419099282 + 173946175488 * (7 + 8 * w)) = 695521163849 + 695784701952 * w := by
    rw [step_even (by omega)]; omega
  have h2 : shortcutStep (695521163849 + 695784701952 * w) = 1043281745774 + 1043677052928 * w := by
    rw [step_odd (by omega)]; omega
  have h3 : shortcutStep (1043281745774 + 1043677052928 * w) = 521640872887 + 521838526464 * w := by
    rw [step_even (by omega)]; omega
  have h4 : shortcutStep (521640872887 + 521838526464 * w) = 782461309331 + 782757789696 * w := by
    rw [step_odd (by omega)]; omega
  have h5 : shortcutStep (782461309331 + 782757789696 * w) = 1173691963997 + 1174136684544 * w := by
    rw [step_odd (by omega)]; omega
  have h6 : shortcutStep (1173691963997 + 1174136684544 * w) = 1760537945996 + 1761205026816 * w := by
    rw [step_odd (by omega)]; omega
  have h7 : shortcutStep (1760537945996 + 1761205026816 * w) = 880268972998 + 880602513408 * w := by
    rw [step_even (by omega)]; omega
  have h8 : shortcutStep (880268972998 + 880602513408 * w) = 440134486499 + 440301256704 * w := by
    rw [step_even (by omega)]; omega
  have h9 : shortcutStep (440134486499 + 440301256704 * w) = 660201729749 + 660451885056 * w := by
    rw [step_odd (by omega)]; omega
  have h10 : shortcutStep (660201729749 + 660451885056 * w) = 990302594624 + 990677827584 * w := by
    rw [step_odd (by omega)]; omega
  have h11 : shortcutStep (990302594624 + 990677827584 * w) = 495151297312 + 495338913792 * w := by
    rw [step_even (by omega)]; omega
  have h12 : shortcutStep (495151297312 + 495338913792 * w) = 247575648656 + 247669456896 * w := by
    rw [step_even (by omega)]; omega
  have h13 : shortcutStep (247575648656 + 247669456896 * w) = 123787824328 + 123834728448 * w := by
    rw [step_even (by omega)]; omega
  have h14 : shortcutStep (123787824328 + 123834728448 * w) = 61893912164 + 61917364224 * w := by
    rw [step_even (by omega)]; omega
  have h15 : shortcutStep (61893912164 + 61917364224 * w) = 30946956082 + 30958682112 * w := by
    rw [step_even (by omega)]; omega
  have h16 : shortcutStep (30946956082 + 30958682112 * w) = 15473478041 + 15479341056 * w := by
    rw [step_even (by omega)]; omega
  have h17 : shortcutStep (15473478041 + 15479341056 * w) = 23210217062 + 23219011584 * w := by
    rw [step_odd (by omega)]; omega
  have h18 : shortcutStep (23210217062 + 23219011584 * w) = 11605108531 + 11609505792 * w := by
    rw [step_even (by omega)]; omega
  have h19 : shortcutStep (11605108531 + 11609505792 * w) = 17407662797 + 17414258688 * w := by
    rw [step_odd (by omega)]; omega
  have h20 : shortcutStep (17407662797 + 17414258688 * w) = 26111494196 + 26121388032 * w := by
    rw [step_odd (by omega)]; omega
  have h21 : shortcutStep (26111494196 + 26121388032 * w) = 13055747098 + 13060694016 * w := by
    rw [step_even (by omega)]; omega
  have h22 : shortcutStep (13055747098 + 13060694016 * w) = 6527873549 + 6530347008 * w := by
    rw [step_even (by omega)]; omega
  have h23 : shortcutStep (6527873549 + 6530347008 * w) = 9791810324 + 9795520512 * w := by
    rw [step_odd (by omega)]; omega
  have h24 : shortcutStep (9791810324 + 9795520512 * w) = 4895905162 + 4897760256 * w := by
    rw [step_even (by omega)]; omega
  have h25 : shortcutStep (4895905162 + 4897760256 * w) = 2447952581 + 2448880128 * w := by
    rw [step_even (by omega)]; omega
  have h26 : shortcutStep (2447952581 + 2448880128 * w) = 3671928872 + 3673320192 * w := by
    rw [step_odd (by omega)]; omega
  have h27 : shortcutStep (3671928872 + 3673320192 * w) = 1835964436 + 1836660096 * w := by
    rw [step_even (by omega)]; omega
  have h28 : shortcutStep (1835964436 + 1836660096 * w) = 917982218 + 918330048 * w := by
    rw [step_even (by omega)]; omega
  have h29 : shortcutStep (917982218 + 918330048 * w) = 458991109 + 459165024 * w := by
    rw [step_even (by omega)]; omega
  have h30 : shortcutStep (458991109 + 459165024 * w) = 688486664 + 688747536 * w := by
    rw [step_odd (by omega)]; omega
  have h31 : shortcutStep (688486664 + 688747536 * w) = 344243332 + 344373768 * w := by
    rw [step_even (by omega)]; omega
  have h32 : shortcutStep (344243332 + 344373768 * w) = 172121666 + 172186884 * w := by
    rw [step_even (by omega)]; omega
  have h33 : shortcutStep (172121666 + 172186884 * w) = 86060833 + 86093442 * w := by
    rw [step_even (by omega)]; omega
  have h34 : shortcutStep (86060833 + 86093442 * w) = 129091250 + 129140163 * w := by
    rw [step_odd (by omega)]; omega
  rw [Function.iterate_succ_apply, h1, Function.iterate_succ_apply, h2, Function.iterate_succ_apply, h3, Function.iterate_succ_apply, h4, Function.iterate_succ_apply, h5, Function.iterate_succ_apply, h6, Function.iterate_succ_apply, h7, Function.iterate_succ_apply, h8, Function.iterate_succ_apply, h9, Function.iterate_succ_apply, h10, Function.iterate_succ_apply, h11, Function.iterate_succ_apply, h12, Function.iterate_succ_apply, h13, Function.iterate_succ_apply, h14, Function.iterate_succ_apply, h15, Function.iterate_succ_apply, h16, Function.iterate_succ_apply, h17, Function.iterate_succ_apply, h18, Function.iterate_succ_apply, h19, Function.iterate_succ_apply, h20, Function.iterate_succ_apply, h21, Function.iterate_succ_apply, h22, Function.iterate_succ_apply, h23, Function.iterate_succ_apply, h24, Function.iterate_succ_apply, h25, Function.iterate_succ_apply, h26, Function.iterate_succ_apply, h27, Function.iterate_succ_apply, h28, Function.iterate_succ_apply, h29, Function.iterate_succ_apply, h30, Function.iterate_succ_apply, h31, Function.iterate_succ_apply, h32, Function.iterate_succ_apply, h33, Function.iterate_one, h34]

theorem iter2815_B9 (u : ℕ) :
    shortcutStep^[10] (9 * (62972722 + 241864704 * u) - 1) = 134493500 + 516560652 * u := by
  have h1 : shortcutStep (9 * (62972722 + 241864704 * u) - 1) = 850131746 + 3265173504 * u := by
    rw [step_odd (by omega)]; omega
  have h2 : shortcutStep (850131746 + 3265173504 * u) = 425065873 + 1632586752 * u := by
    rw [step_even (by omega)]; omega
  have h3 : shortcutStep (425065873 + 1632586752 * u) = 637598810 + 2448880128 * u := by
    rw [step_odd (by omega)]; omega
  have h4 : shortcutStep (637598810 + 2448880128 * u) = 318799405 + 1224440064 * u := by
    rw [step_even (by omega)]; omega
  have h5 : shortcutStep (318799405 + 1224440064 * u) = 478199108 + 1836660096 * u := by
    rw [step_odd (by omega)]; omega
  have h6 : shortcutStep (478199108 + 1836660096 * u) = 239099554 + 918330048 * u := by
    rw [step_even (by omega)]; omega
  have h7 : shortcutStep (239099554 + 918330048 * u) = 119549777 + 459165024 * u := by
    rw [step_even (by omega)]; omega
  have h8 : shortcutStep (119549777 + 459165024 * u) = 179324666 + 688747536 * u := by
    rw [step_odd (by omega)]; omega
  have h9 : shortcutStep (179324666 + 688747536 * u) = 89662333 + 344373768 * u := by
    rw [step_even (by omega)]; omega
  have h10 : shortcutStep (89662333 + 344373768 * u) = 134493500 + 516560652 * u := by
    rw [step_odd (by omega)]; omega
  rw [Function.iterate_succ_apply, h1, Function.iterate_succ_apply, h2, Function.iterate_succ_apply, h3, Function.iterate_succ_apply, h4, Function.iterate_succ_apply, h5, Function.iterate_succ_apply, h6, Function.iterate_succ_apply, h7, Function.iterate_succ_apply, h8, Function.iterate_succ_apply, h9, Function.iterate_one, h10]

theorem iter2815_C9 (u : ℕ) :
    shortcutStep^[32] (9 * (362313774226 + 1391569403904 * u) - 1) = 134493500 + 516560652 * u := by
  have h1 : shortcutStep (9 * (362313774226 + 1391569403904 * u) - 1) = 4891235952050 + 18786186952704 * u := by
    rw [step_odd (by omega)]; omega
  have h2 : shortcutStep (4891235952050 + 18786186952704 * u) = 2445617976025 + 9393093476352 * u := by
    rw [step_even (by omega)]; omega
  have h3 : shortcutStep (2445617976025 + 9393093476352 * u) = 3668426964038 + 14089640214528 * u := by
    rw [step_odd (by omega)]; omega
  have h4 : shortcutStep (3668426964038 + 14089640214528 * u) = 1834213482019 + 7044820107264 * u := by
    rw [step_even (by omega)]; omega
  have h5 : shortcutStep (1834213482019 + 7044820107264 * u) = 2751320223029 + 10567230160896 * u := by
    rw [step_odd (by omega)]; omega
  have h6 : shortcutStep (2751320223029 + 10567230160896 * u) = 4126980334544 + 15850845241344 * u := by
    rw [step_odd (by omega)]; omega
  have h7 : shortcutStep (4126980334544 + 15850845241344 * u) = 2063490167272 + 7925422620672 * u := by
    rw [step_even (by omega)]; omega
  have h8 : shortcutStep (2063490167272 + 7925422620672 * u) = 1031745083636 + 3962711310336 * u := by
    rw [step_even (by omega)]; omega
  have h9 : shortcutStep (1031745083636 + 3962711310336 * u) = 515872541818 + 1981355655168 * u := by
    rw [step_even (by omega)]; omega
  have h10 : shortcutStep (515872541818 + 1981355655168 * u) = 257936270909 + 990677827584 * u := by
    rw [step_even (by omega)]; omega
  have h11 : shortcutStep (257936270909 + 990677827584 * u) = 386904406364 + 1486016741376 * u := by
    rw [step_odd (by omega)]; omega
  have h12 : shortcutStep (386904406364 + 1486016741376 * u) = 193452203182 + 743008370688 * u := by
    rw [step_even (by omega)]; omega
  have h13 : shortcutStep (193452203182 + 743008370688 * u) = 96726101591 + 371504185344 * u := by
    rw [step_even (by omega)]; omega
  have h14 : shortcutStep (96726101591 + 371504185344 * u) = 145089152387 + 557256278016 * u := by
    rw [step_odd (by omega)]; omega
  have h15 : shortcutStep (145089152387 + 557256278016 * u) = 217633728581 + 835884417024 * u := by
    rw [step_odd (by omega)]; omega
  have h16 : shortcutStep (217633728581 + 835884417024 * u) = 326450592872 + 1253826625536 * u := by
    rw [step_odd (by omega)]; omega
  have h17 : shortcutStep (326450592872 + 1253826625536 * u) = 163225296436 + 626913312768 * u := by
    rw [step_even (by omega)]; omega
  have h18 : shortcutStep (163225296436 + 626913312768 * u) = 81612648218 + 313456656384 * u := by
    rw [step_even (by omega)]; omega
  have h19 : shortcutStep (81612648218 + 313456656384 * u) = 40806324109 + 156728328192 * u := by
    rw [step_even (by omega)]; omega
  have h20 : shortcutStep (40806324109 + 156728328192 * u) = 61209486164 + 235092492288 * u := by
    rw [step_odd (by omega)]; omega
  have h21 : shortcutStep (61209486164 + 235092492288 * u) = 30604743082 + 117546246144 * u := by
    rw [step_even (by omega)]; omega
  have h22 : shortcutStep (30604743082 + 117546246144 * u) = 15302371541 + 58773123072 * u := by
    rw [step_even (by omega)]; omega
  have h23 : shortcutStep (15302371541 + 58773123072 * u) = 22953557312 + 88159684608 * u := by
    rw [step_odd (by omega)]; omega
  have h24 : shortcutStep (22953557312 + 88159684608 * u) = 11476778656 + 44079842304 * u := by
    rw [step_even (by omega)]; omega
  have h25 : shortcutStep (11476778656 + 44079842304 * u) = 5738389328 + 22039921152 * u := by
    rw [step_even (by omega)]; omega
  have h26 : shortcutStep (5738389328 + 22039921152 * u) = 2869194664 + 11019960576 * u := by
    rw [step_even (by omega)]; omega
  have h27 : shortcutStep (2869194664 + 11019960576 * u) = 1434597332 + 5509980288 * u := by
    rw [step_even (by omega)]; omega
  have h28 : shortcutStep (1434597332 + 5509980288 * u) = 717298666 + 2754990144 * u := by
    rw [step_even (by omega)]; omega
  have h29 : shortcutStep (717298666 + 2754990144 * u) = 358649333 + 1377495072 * u := by
    rw [step_even (by omega)]; omega
  have h30 : shortcutStep (358649333 + 1377495072 * u) = 537974000 + 2066242608 * u := by
    rw [step_odd (by omega)]; omega
  have h31 : shortcutStep (537974000 + 2066242608 * u) = 268987000 + 1033121304 * u := by
    rw [step_even (by omega)]; omega
  have h32 : shortcutStep (268987000 + 1033121304 * u) = 134493500 + 516560652 * u := by
    rw [step_even (by omega)]; omega
  rw [Function.iterate_succ_apply, h1, Function.iterate_succ_apply, h2, Function.iterate_succ_apply, h3, Function.iterate_succ_apply, h4, Function.iterate_succ_apply, h5, Function.iterate_succ_apply, h6, Function.iterate_succ_apply, h7, Function.iterate_succ_apply, h8, Function.iterate_succ_apply, h9, Function.iterate_succ_apply, h10, Function.iterate_succ_apply, h11, Function.iterate_succ_apply, h12, Function.iterate_succ_apply, h13, Function.iterate_succ_apply, h14, Function.iterate_succ_apply, h15, Function.iterate_succ_apply, h16, Function.iterate_succ_apply, h17, Function.iterate_succ_apply, h18, Function.iterate_succ_apply, h19, Function.iterate_succ_apply, h20, Function.iterate_succ_apply, h21, Function.iterate_succ_apply, h22, Function.iterate_succ_apply, h23, Function.iterate_succ_apply, h24, Function.iterate_succ_apply, h25, Function.iterate_succ_apply, h26, Function.iterate_succ_apply, h27, Function.iterate_succ_apply, h28, Function.iterate_succ_apply, h29, Function.iterate_succ_apply, h30, Function.iterate_succ_apply, h31, Function.iterate_one, h32]

theorem iter2815_B26_57 (v : ℕ) :
    shortcutStep^[26] (62972722 + 241864704 * (57 + 16384 * v)) = 109673516 + 31381059609 * v := by
  have h1 : shortcutStep (62972722 + 241864704 * (57 + 16384 * v)) = 6924630425 + 1981355655168 * v := by
    rw [step_even (by omega)]; omega
  have h2 : shortcutStep (6924630425 + 1981355655168 * v) = 10386945638 + 2972033482752 * v := by
    rw [step_odd (by omega)]; omega
  have h3 : shortcutStep (10386945638 + 2972033482752 * v) = 5193472819 + 1486016741376 * v := by
    rw [step_even (by omega)]; omega
  have h4 : shortcutStep (5193472819 + 1486016741376 * v) = 7790209229 + 2229025112064 * v := by
    rw [step_odd (by omega)]; omega
  have h5 : shortcutStep (7790209229 + 2229025112064 * v) = 11685313844 + 3343537668096 * v := by
    rw [step_odd (by omega)]; omega
  have h6 : shortcutStep (11685313844 + 3343537668096 * v) = 5842656922 + 1671768834048 * v := by
    rw [step_even (by omega)]; omega
  have h7 : shortcutStep (5842656922 + 1671768834048 * v) = 2921328461 + 835884417024 * v := by
    rw [step_even (by omega)]; omega
  have h8 : shortcutStep (2921328461 + 835884417024 * v) = 4381992692 + 1253826625536 * v := by
    rw [step_odd (by omega)]; omega
  have h9 : shortcutStep (4381992692 + 1253826625536 * v) = 2190996346 + 626913312768 * v := by
    rw [step_even (by omega)]; omega
  have h10 : shortcutStep (2190996346 + 626913312768 * v) = 1095498173 + 313456656384 * v := by
    rw [step_even (by omega)]; omega
  have h11 : shortcutStep (1095498173 + 313456656384 * v) = 1643247260 + 470184984576 * v := by
    rw [step_odd (by omega)]; omega
  have h12 : shortcutStep (1643247260 + 470184984576 * v) = 821623630 + 235092492288 * v := by
    rw [step_even (by omega)]; omega
  have h13 : shortcutStep (821623630 + 235092492288 * v) = 410811815 + 117546246144 * v := by
    rw [step_even (by omega)]; omega
  have h14 : shortcutStep (410811815 + 117546246144 * v) = 616217723 + 176319369216 * v := by
    rw [step_odd (by omega)]; omega
  have h15 : shortcutStep (616217723 + 176319369216 * v) = 924326585 + 264479053824 * v := by
    rw [step_odd (by omega)]; omega
  have h16 : shortcutStep (924326585 + 264479053824 * v) = 1386489878 + 396718580736 * v := by
    rw [step_odd (by omega)]; omega
  have h17 : shortcutStep (1386489878 + 396718580736 * v) = 693244939 + 198359290368 * v := by
    rw [step_even (by omega)]; omega
  have h18 : shortcutStep (693244939 + 198359290368 * v) = 1039867409 + 297538935552 * v := by
    rw [step_odd (by omega)]; omega
  have h19 : shortcutStep (1039867409 + 297538935552 * v) = 1559801114 + 446308403328 * v := by
    rw [step_odd (by omega)]; omega
  have h20 : shortcutStep (1559801114 + 446308403328 * v) = 779900557 + 223154201664 * v := by
    rw [step_even (by omega)]; omega
  have h21 : shortcutStep (779900557 + 223154201664 * v) = 1169850836 + 334731302496 * v := by
    rw [step_odd (by omega)]; omega
  have h22 : shortcutStep (1169850836 + 334731302496 * v) = 584925418 + 167365651248 * v := by
    rw [step_even (by omega)]; omega
  have h23 : shortcutStep (584925418 + 167365651248 * v) = 292462709 + 83682825624 * v := by
    rw [step_even (by omega)]; omega
  have h24 : shortcutStep (292462709 + 83682825624 * v) = 438694064 + 125524238436 * v := by
    rw [step_odd (by omega)]; omega
  have h25 : shortcutStep (438694064 + 125524238436 * v) = 219347032 + 62762119218 * v := by
    rw [step_even (by omega)]; omega
  have h26 : shortcutStep (219347032 + 62762119218 * v) = 109673516 + 31381059609 * v := by
    rw [step_even (by omega)]; omega
  rw [Function.iterate_succ_apply, h1, Function.iterate_succ_apply, h2, Function.iterate_succ_apply, h3, Function.iterate_succ_apply, h4, Function.iterate_succ_apply, h5, Function.iterate_succ_apply, h6, Function.iterate_succ_apply, h7, Function.iterate_succ_apply, h8, Function.iterate_succ_apply, h9, Function.iterate_succ_apply, h10, Function.iterate_succ_apply, h11, Function.iterate_succ_apply, h12, Function.iterate_succ_apply, h13, Function.iterate_succ_apply, h14, Function.iterate_succ_apply, h15, Function.iterate_succ_apply, h16, Function.iterate_succ_apply, h17, Function.iterate_succ_apply, h18, Function.iterate_succ_apply, h19, Function.iterate_succ_apply, h20, Function.iterate_succ_apply, h21, Function.iterate_succ_apply, h22, Function.iterate_succ_apply, h23, Function.iterate_succ_apply, h24, Function.iterate_succ_apply, h25, Function.iterate_one, h26]

theorem iter2815_C48_57 (v : ℕ) :
    shortcutStep^[48] (362313774226 + 1391569403904 * (57 + 16384 * v)) = 109673516 + 31381059609 * v := by
  have h1 : shortcutStep (362313774226 + 1391569403904 * (57 + 16384 * v)) = 39840884898377 + 11399736556781568 * v := by
    rw [step_even (by omega)]; omega
  have h2 : shortcutStep (39840884898377 + 11399736556781568 * v) = 59761327347566 + 17099604835172352 * v := by
    rw [step_odd (by omega)]; omega
  have h3 : shortcutStep (59761327347566 + 17099604835172352 * v) = 29880663673783 + 8549802417586176 * v := by
    rw [step_even (by omega)]; omega
  have h4 : shortcutStep (29880663673783 + 8549802417586176 * v) = 44820995510675 + 12824703626379264 * v := by
    rw [step_odd (by omega)]; omega
  have h5 : shortcutStep (44820995510675 + 12824703626379264 * v) = 67231493266013 + 19237055439568896 * v := by
    rw [step_odd (by omega)]; omega
  have h6 : shortcutStep (67231493266013 + 19237055439568896 * v) = 100847239899020 + 28855583159353344 * v := by
    rw [step_odd (by omega)]; omega
  have h7 : shortcutStep (100847239899020 + 28855583159353344 * v) = 50423619949510 + 14427791579676672 * v := by
    rw [step_even (by omega)]; omega
  have h8 : shortcutStep (50423619949510 + 14427791579676672 * v) = 25211809974755 + 7213895789838336 * v := by
    rw [step_even (by omega)]; omega
  have h9 : shortcutStep (25211809974755 + 7213895789838336 * v) = 37817714962133 + 10820843684757504 * v := by
    rw [step_odd (by omega)]; omega
  have h10 : shortcutStep (37817714962133 + 10820843684757504 * v) = 56726572443200 + 16231265527136256 * v := by
    rw [step_odd (by omega)]; omega
  have h11 : shortcutStep (56726572443200 + 16231265527136256 * v) = 28363286221600 + 8115632763568128 * v := by
    rw [step_even (by omega)]; omega
  have h12 : shortcutStep (28363286221600 + 8115632763568128 * v) = 14181643110800 + 4057816381784064 * v := by
    rw [step_even (by omega)]; omega
  have h13 : shortcutStep (14181643110800 + 4057816381784064 * v) = 7090821555400 + 2028908190892032 * v := by
    rw [step_even (by omega)]; omega
  have h14 : shortcutStep (7090821555400 + 2028908190892032 * v) = 3545410777700 + 1014454095446016 * v := by
    rw [step_even (by omega)]; omega
  have h15 : shortcutStep (3545410777700 + 1014454095446016 * v) = 1772705388850 + 507227047723008 * v := by
    rw [step_even (by omega)]; omega
  have h16 : shortcutStep (1772705388850 + 507227047723008 * v) = 886352694425 + 253613523861504 * v := by
    rw [step_even (by omega)]; omega
  have h17 : shortcutStep (886352694425 + 253613523861504 * v) = 1329529041638 + 380420285792256 * v := by
    rw [step_odd (by omega)]; omega
  have h18 : shortcutStep (1329529041638 + 380420285792256 * v) = 664764520819 + 190210142896128 * v := by
    rw [step_even (by omega)]; omega
  have h19 : shortcutStep (664764520819 + 190210142896128 * v) = 997146781229 + 285315214344192 * v := by
    rw [step_odd (by omega)]; omega
  have h20 : shortcutStep (997146781229 + 285315214344192 * v) = 1495720171844 + 427972821516288 * v := by
    rw [step_odd (by omega)]; omega
  have h21 : shortcutStep (1495720171844 + 427972821516288 * v) = 747860085922 + 213986410758144 * v := by
    rw [step_even (by omega)]; omega
  have h22 : shortcutStep (747860085922 + 213986410758144 * v) = 373930042961 + 106993205379072 * v := by
    rw [step_even (by omega)]; omega
  have h23 : shortcutStep (373930042961 + 106993205379072 * v) = 560895064442 + 160489808068608 * v := by
    rw [step_odd (by omega)]; omega
  have h24 : shortcutStep (560895064442 + 160489808068608 * v) = 280447532221 + 80244904034304 * v := by
    rw [step_even (by omega)]; omega
  have h25 : shortcutStep (280447532221 + 80244904034304 * v) = 420671298332 + 120367356051456 * v := by
    rw [step_odd (by omega)]; omega
  have h26 : shortcutStep (420671298332 + 120367356051456 * v) = 210335649166 + 60183678025728 * v := by
    rw [step_even (by omega)]; omega
  have h27 : shortcutStep (210335649166 + 60183678025728 * v) = 105167824583 + 30091839012864 * v := by
    rw [step_even (by omega)]; omega
  have h28 : shortcutStep (105167824583 + 30091839012864 * v) = 157751736875 + 45137758519296 * v := by
    rw [step_odd (by omega)]; omega
  have h29 : shortcutStep (157751736875 + 45137758519296 * v) = 236627605313 + 67706637778944 * v := by
    rw [step_odd (by omega)]; omega
  have h30 : shortcutStep (236627605313 + 67706637778944 * v) = 354941407970 + 101559956668416 * v := by
    rw [step_odd (by omega)]; omega
  have h31 : shortcutStep (354941407970 + 101559956668416 * v) = 177470703985 + 50779978334208 * v := by
    rw [step_even (by omega)]; omega
  have h32 : shortcutStep (177470703985 + 50779978334208 * v) = 266206055978 + 76169967501312 * v := by
    rw [step_odd (by omega)]; omega
  have h33 : shortcutStep (266206055978 + 76169967501312 * v) = 133103027989 + 38084983750656 * v := by
    rw [step_even (by omega)]; omega
  have h34 : shortcutStep (133103027989 + 38084983750656 * v) = 199654541984 + 57127475625984 * v := by
    rw [step_odd (by omega)]; omega
  have h35 : shortcutStep (199654541984 + 57127475625984 * v) = 99827270992 + 28563737812992 * v := by
    rw [step_even (by omega)]; omega
  have h36 : shortcutStep (99827270992 + 28563737812992 * v) = 49913635496 + 14281868906496 * v := by
    rw [step_even (by omega)]; omega
  have h37 : shortcutStep (49913635496 + 14281868906496 * v) = 24956817748 + 7140934453248 * v := by
    rw [step_even (by omega)]; omega
  have h38 : shortcutStep (24956817748 + 7140934453248 * v) = 12478408874 + 3570467226624 * v := by
    rw [step_even (by omega)]; omega
  have h39 : shortcutStep (12478408874 + 3570467226624 * v) = 6239204437 + 1785233613312 * v := by
    rw [step_even (by omega)]; omega
  have h40 : shortcutStep (6239204437 + 1785233613312 * v) = 9358806656 + 2677850419968 * v := by
    rw [step_odd (by omega)]; omega
  have h41 : shortcutStep (9358806656 + 2677850419968 * v) = 4679403328 + 1338925209984 * v := by
    rw [step_even (by omega)]; omega
  have h42 : shortcutStep (4679403328 + 1338925209984 * v) = 2339701664 + 669462604992 * v := by
    rw [step_even (by omega)]; omega
  have h43 : shortcutStep (2339701664 + 669462604992 * v) = 1169850832 + 334731302496 * v := by
    rw [step_even (by omega)]; omega
  have h44 : shortcutStep (1169850832 + 334731302496 * v) = 584925416 + 167365651248 * v := by
    rw [step_even (by omega)]; omega
  have h45 : shortcutStep (584925416 + 167365651248 * v) = 292462708 + 83682825624 * v := by
    rw [step_even (by omega)]; omega
  have h46 : shortcutStep (292462708 + 83682825624 * v) = 146231354 + 41841412812 * v := by
    rw [step_even (by omega)]; omega
  have h47 : shortcutStep (146231354 + 41841412812 * v) = 73115677 + 20920706406 * v := by
    rw [step_even (by omega)]; omega
  have h48 : shortcutStep (73115677 + 20920706406 * v) = 109673516 + 31381059609 * v := by
    rw [step_odd (by omega)]; omega
  rw [Function.iterate_succ_apply, h1, Function.iterate_succ_apply, h2, Function.iterate_succ_apply, h3, Function.iterate_succ_apply, h4, Function.iterate_succ_apply, h5, Function.iterate_succ_apply, h6, Function.iterate_succ_apply, h7, Function.iterate_succ_apply, h8, Function.iterate_succ_apply, h9, Function.iterate_succ_apply, h10, Function.iterate_succ_apply, h11, Function.iterate_succ_apply, h12, Function.iterate_succ_apply, h13, Function.iterate_succ_apply, h14, Function.iterate_succ_apply, h15, Function.iterate_succ_apply, h16, Function.iterate_succ_apply, h17, Function.iterate_succ_apply, h18, Function.iterate_succ_apply, h19, Function.iterate_succ_apply, h20, Function.iterate_succ_apply, h21, Function.iterate_succ_apply, h22, Function.iterate_succ_apply, h23, Function.iterate_succ_apply, h24, Function.iterate_succ_apply, h25, Function.iterate_succ_apply, h26, Function.iterate_succ_apply, h27, Function.iterate_succ_apply, h28, Function.iterate_succ_apply, h29, Function.iterate_succ_apply, h30, Function.iterate_succ_apply, h31, Function.iterate_succ_apply, h32, Function.iterate_succ_apply, h33, Function.iterate_succ_apply, h34, Function.iterate_succ_apply, h35, Function.iterate_succ_apply, h36, Function.iterate_succ_apply, h37, Function.iterate_succ_apply, h38, Function.iterate_succ_apply, h39, Function.iterate_succ_apply, h40, Function.iterate_succ_apply, h41, Function.iterate_succ_apply, h42, Function.iterate_succ_apply, h43, Function.iterate_succ_apply, h44, Function.iterate_succ_apply, h45, Function.iterate_succ_apply, h46, Function.iterate_succ_apply, h47, Function.iterate_one, h48]

theorem iter2815_B26_6553 (v : ℕ) :
    shortcutStep^[26] (62972722 + 241864704 * (6553 + 16384 * v)) = 12551773322 + 31381059609 * v := by
  have h1 : shortcutStep (62972722 + 241864704 * (6553 + 16384 * v)) = 792501189017 + 1981355655168 * v := by
    rw [step_even (by omega)]; omega
  have h2 : shortcutStep (792501189017 + 1981355655168 * v) = 1188751783526 + 2972033482752 * v := by
    rw [step_odd (by omega)]; omega
  have h3 : shortcutStep (1188751783526 + 2972033482752 * v) = 594375891763 + 1486016741376 * v := by
    rw [step_even (by omega)]; omega
  have h4 : shortcutStep (594375891763 + 1486016741376 * v) = 891563837645 + 2229025112064 * v := by
    rw [step_odd (by omega)]; omega
  have h5 : shortcutStep (891563837645 + 2229025112064 * v) = 1337345756468 + 3343537668096 * v := by
    rw [step_odd (by omega)]; omega
  have h6 : shortcutStep (1337345756468 + 3343537668096 * v) = 668672878234 + 1671768834048 * v := by
    rw [step_even (by omega)]; omega
  have h7 : shortcutStep (668672878234 + 1671768834048 * v) = 334336439117 + 835884417024 * v := by
    rw [step_even (by omega)]; omega
  have h8 : shortcutStep (334336439117 + 835884417024 * v) = 501504658676 + 1253826625536 * v := by
    rw [step_odd (by omega)]; omega
  have h9 : shortcutStep (501504658676 + 1253826625536 * v) = 250752329338 + 626913312768 * v := by
    rw [step_even (by omega)]; omega
  have h10 : shortcutStep (250752329338 + 626913312768 * v) = 125376164669 + 313456656384 * v := by
    rw [step_even (by omega)]; omega
  have h11 : shortcutStep (125376164669 + 313456656384 * v) = 188064247004 + 470184984576 * v := by
    rw [step_odd (by omega)]; omega
  have h12 : shortcutStep (188064247004 + 470184984576 * v) = 94032123502 + 235092492288 * v := by
    rw [step_even (by omega)]; omega
  have h13 : shortcutStep (94032123502 + 235092492288 * v) = 47016061751 + 117546246144 * v := by
    rw [step_even (by omega)]; omega
  have h14 : shortcutStep (47016061751 + 117546246144 * v) = 70524092627 + 176319369216 * v := by
    rw [step_odd (by omega)]; omega
  have h15 : shortcutStep (70524092627 + 176319369216 * v) = 105786138941 + 264479053824 * v := by
    rw [step_odd (by omega)]; omega
  have h16 : shortcutStep (105786138941 + 264479053824 * v) = 158679208412 + 396718580736 * v := by
    rw [step_odd (by omega)]; omega
  have h17 : shortcutStep (158679208412 + 396718580736 * v) = 79339604206 + 198359290368 * v := by
    rw [step_even (by omega)]; omega
  have h18 : shortcutStep (79339604206 + 198359290368 * v) = 39669802103 + 99179645184 * v := by
    rw [step_even (by omega)]; omega
  have h19 : shortcutStep (39669802103 + 99179645184 * v) = 59504703155 + 148769467776 * v := by
    rw [step_odd (by omega)]; omega
  have h20 : shortcutStep (59504703155 + 148769467776 * v) = 89257054733 + 223154201664 * v := by
    rw [step_odd (by omega)]; omega
  have h21 : shortcutStep (89257054733 + 223154201664 * v) = 133885582100 + 334731302496 * v := by
    rw [step_odd (by omega)]; omega
  have h22 : shortcutStep (133885582100 + 334731302496 * v) = 66942791050 + 167365651248 * v := by
    rw [step_even (by omega)]; omega
  have h23 : shortcutStep (66942791050 + 167365651248 * v) = 33471395525 + 83682825624 * v := by
    rw [step_even (by omega)]; omega
  have h24 : shortcutStep (33471395525 + 83682825624 * v) = 50207093288 + 125524238436 * v := by
    rw [step_odd (by omega)]; omega
  have h25 : shortcutStep (50207093288 + 125524238436 * v) = 25103546644 + 62762119218 * v := by
    rw [step_even (by omega)]; omega
  have h26 : shortcutStep (25103546644 + 62762119218 * v) = 12551773322 + 31381059609 * v := by
    rw [step_even (by omega)]; omega
  rw [Function.iterate_succ_apply, h1, Function.iterate_succ_apply, h2, Function.iterate_succ_apply, h3, Function.iterate_succ_apply, h4, Function.iterate_succ_apply, h5, Function.iterate_succ_apply, h6, Function.iterate_succ_apply, h7, Function.iterate_succ_apply, h8, Function.iterate_succ_apply, h9, Function.iterate_succ_apply, h10, Function.iterate_succ_apply, h11, Function.iterate_succ_apply, h12, Function.iterate_succ_apply, h13, Function.iterate_succ_apply, h14, Function.iterate_succ_apply, h15, Function.iterate_succ_apply, h16, Function.iterate_succ_apply, h17, Function.iterate_succ_apply, h18, Function.iterate_succ_apply, h19, Function.iterate_succ_apply, h20, Function.iterate_succ_apply, h21, Function.iterate_succ_apply, h22, Function.iterate_succ_apply, h23, Function.iterate_succ_apply, h24, Function.iterate_succ_apply, h25, Function.iterate_one, h26]

theorem iter2815_C48_6553 (v : ℕ) :
    shortcutStep^[48] (362313774226 + 1391569403904 * (6553 + 16384 * v)) = 12551773322 + 31381059609 * v := by
  have h1 : shortcutStep (362313774226 + 1391569403904 * (6553 + 16384 * v)) = 4559658308778569 + 11399736556781568 * v := by
    rw [step_even (by omega)]; omega
  have h2 : shortcutStep (4559658308778569 + 11399736556781568 * v) = 6839487463167854 + 17099604835172352 * v := by
    rw [step_odd (by omega)]; omega
  have h3 : shortcutStep (6839487463167854 + 17099604835172352 * v) = 3419743731583927 + 8549802417586176 * v := by
    rw [step_even (by omega)]; omega
  have h4 : shortcutStep (3419743731583927 + 8549802417586176 * v) = 5129615597375891 + 12824703626379264 * v := by
    rw [step_odd (by omega)]; omega
  have h5 : shortcutStep (5129615597375891 + 12824703626379264 * v) = 7694423396063837 + 19237055439568896 * v := by
    rw [step_odd (by omega)]; omega
  have h6 : shortcutStep (7694423396063837 + 19237055439568896 * v) = 11541635094095756 + 28855583159353344 * v := by
    rw [step_odd (by omega)]; omega
  have h7 : shortcutStep (11541635094095756 + 28855583159353344 * v) = 5770817547047878 + 14427791579676672 * v := by
    rw [step_even (by omega)]; omega
  have h8 : shortcutStep (5770817547047878 + 14427791579676672 * v) = 2885408773523939 + 7213895789838336 * v := by
    rw [step_even (by omega)]; omega
  have h9 : shortcutStep (2885408773523939 + 7213895789838336 * v) = 4328113160285909 + 10820843684757504 * v := by
    rw [step_odd (by omega)]; omega
  have h10 : shortcutStep (4328113160285909 + 10820843684757504 * v) = 6492169740428864 + 16231265527136256 * v := by
    rw [step_odd (by omega)]; omega
  have h11 : shortcutStep (6492169740428864 + 16231265527136256 * v) = 3246084870214432 + 8115632763568128 * v := by
    rw [step_even (by omega)]; omega
  have h12 : shortcutStep (3246084870214432 + 8115632763568128 * v) = 1623042435107216 + 4057816381784064 * v := by
    rw [step_even (by omega)]; omega
  have h13 : shortcutStep (1623042435107216 + 4057816381784064 * v) = 811521217553608 + 2028908190892032 * v := by
    rw [step_even (by omega)]; omega
  have h14 : shortcutStep (811521217553608 + 2028908190892032 * v) = 405760608776804 + 1014454095446016 * v := by
    rw [step_even (by omega)]; omega
  have h15 : shortcutStep (405760608776804 + 1014454095446016 * v) = 202880304388402 + 507227047723008 * v := by
    rw [step_even (by omega)]; omega
  have h16 : shortcutStep (202880304388402 + 507227047723008 * v) = 101440152194201 + 253613523861504 * v := by
    rw [step_even (by omega)]; omega
  have h17 : shortcutStep (101440152194201 + 253613523861504 * v) = 152160228291302 + 380420285792256 * v := by
    rw [step_odd (by omega)]; omega
  have h18 : shortcutStep (152160228291302 + 380420285792256 * v) = 76080114145651 + 190210142896128 * v := by
    rw [step_even (by omega)]; omega
  have h19 : shortcutStep (76080114145651 + 190210142896128 * v) = 114120171218477 + 285315214344192 * v := by
    rw [step_odd (by omega)]; omega
  have h20 : shortcutStep (114120171218477 + 285315214344192 * v) = 171180256827716 + 427972821516288 * v := by
    rw [step_odd (by omega)]; omega
  have h21 : shortcutStep (171180256827716 + 427972821516288 * v) = 85590128413858 + 213986410758144 * v := by
    rw [step_even (by omega)]; omega
  have h22 : shortcutStep (85590128413858 + 213986410758144 * v) = 42795064206929 + 106993205379072 * v := by
    rw [step_even (by omega)]; omega
  have h23 : shortcutStep (42795064206929 + 106993205379072 * v) = 64192596310394 + 160489808068608 * v := by
    rw [step_odd (by omega)]; omega
  have h24 : shortcutStep (64192596310394 + 160489808068608 * v) = 32096298155197 + 80244904034304 * v := by
    rw [step_even (by omega)]; omega
  have h25 : shortcutStep (32096298155197 + 80244904034304 * v) = 48144447232796 + 120367356051456 * v := by
    rw [step_odd (by omega)]; omega
  have h26 : shortcutStep (48144447232796 + 120367356051456 * v) = 24072223616398 + 60183678025728 * v := by
    rw [step_even (by omega)]; omega
  have h27 : shortcutStep (24072223616398 + 60183678025728 * v) = 12036111808199 + 30091839012864 * v := by
    rw [step_even (by omega)]; omega
  have h28 : shortcutStep (12036111808199 + 30091839012864 * v) = 18054167712299 + 45137758519296 * v := by
    rw [step_odd (by omega)]; omega
  have h29 : shortcutStep (18054167712299 + 45137758519296 * v) = 27081251568449 + 67706637778944 * v := by
    rw [step_odd (by omega)]; omega
  have h30 : shortcutStep (27081251568449 + 67706637778944 * v) = 40621877352674 + 101559956668416 * v := by
    rw [step_odd (by omega)]; omega
  have h31 : shortcutStep (40621877352674 + 101559956668416 * v) = 20310938676337 + 50779978334208 * v := by
    rw [step_even (by omega)]; omega
  have h32 : shortcutStep (20310938676337 + 50779978334208 * v) = 30466408014506 + 76169967501312 * v := by
    rw [step_odd (by omega)]; omega
  have h33 : shortcutStep (30466408014506 + 76169967501312 * v) = 15233204007253 + 38084983750656 * v := by
    rw [step_even (by omega)]; omega
  have h34 : shortcutStep (15233204007253 + 38084983750656 * v) = 22849806010880 + 57127475625984 * v := by
    rw [step_odd (by omega)]; omega
  have h35 : shortcutStep (22849806010880 + 57127475625984 * v) = 11424903005440 + 28563737812992 * v := by
    rw [step_even (by omega)]; omega
  have h36 : shortcutStep (11424903005440 + 28563737812992 * v) = 5712451502720 + 14281868906496 * v := by
    rw [step_even (by omega)]; omega
  have h37 : shortcutStep (5712451502720 + 14281868906496 * v) = 2856225751360 + 7140934453248 * v := by
    rw [step_even (by omega)]; omega
  have h38 : shortcutStep (2856225751360 + 7140934453248 * v) = 1428112875680 + 3570467226624 * v := by
    rw [step_even (by omega)]; omega
  have h39 : shortcutStep (1428112875680 + 3570467226624 * v) = 714056437840 + 1785233613312 * v := by
    rw [step_even (by omega)]; omega
  have h40 : shortcutStep (714056437840 + 1785233613312 * v) = 357028218920 + 892616806656 * v := by
    rw [step_even (by omega)]; omega
  have h41 : shortcutStep (357028218920 + 892616806656 * v) = 178514109460 + 446308403328 * v := by
    rw [step_even (by omega)]; omega
  have h42 : shortcutStep (178514109460 + 446308403328 * v) = 89257054730 + 223154201664 * v := by
    rw [step_even (by omega)]; omega
  have h43 : shortcutStep (89257054730 + 223154201664 * v) = 44628527365 + 111577100832 * v := by
    rw [step_even (by omega)]; omega
  have h44 : shortcutStep (44628527365 + 111577100832 * v) = 66942791048 + 167365651248 * v := by
    rw [step_odd (by omega)]; omega
  have h45 : shortcutStep (66942791048 + 167365651248 * v) = 33471395524 + 83682825624 * v := by
    rw [step_even (by omega)]; omega
  have h46 : shortcutStep (33471395524 + 83682825624 * v) = 16735697762 + 41841412812 * v := by
    rw [step_even (by omega)]; omega
  have h47 : shortcutStep (16735697762 + 41841412812 * v) = 8367848881 + 20920706406 * v := by
    rw [step_even (by omega)]; omega
  have h48 : shortcutStep (8367848881 + 20920706406 * v) = 12551773322 + 31381059609 * v := by
    rw [step_odd (by omega)]; omega
  rw [Function.iterate_succ_apply, h1, Function.iterate_succ_apply, h2, Function.iterate_succ_apply, h3, Function.iterate_succ_apply, h4, Function.iterate_succ_apply, h5, Function.iterate_succ_apply, h6, Function.iterate_succ_apply, h7, Function.iterate_succ_apply, h8, Function.iterate_succ_apply, h9, Function.iterate_succ_apply, h10, Function.iterate_succ_apply, h11, Function.iterate_succ_apply, h12, Function.iterate_succ_apply, h13, Function.iterate_succ_apply, h14, Function.iterate_succ_apply, h15, Function.iterate_succ_apply, h16, Function.iterate_succ_apply, h17, Function.iterate_succ_apply, h18, Function.iterate_succ_apply, h19, Function.iterate_succ_apply, h20, Function.iterate_succ_apply, h21, Function.iterate_succ_apply, h22, Function.iterate_succ_apply, h23, Function.iterate_succ_apply, h24, Function.iterate_succ_apply, h25, Function.iterate_succ_apply, h26, Function.iterate_succ_apply, h27, Function.iterate_succ_apply, h28, Function.iterate_succ_apply, h29, Function.iterate_succ_apply, h30, Function.iterate_succ_apply, h31, Function.iterate_succ_apply, h32, Function.iterate_succ_apply, h33, Function.iterate_succ_apply, h34, Function.iterate_succ_apply, h35, Function.iterate_succ_apply, h36, Function.iterate_succ_apply, h37, Function.iterate_succ_apply, h38, Function.iterate_succ_apply, h39, Function.iterate_succ_apply, h40, Function.iterate_succ_apply, h41, Function.iterate_succ_apply, h42, Function.iterate_succ_apply, h43, Function.iterate_succ_apply, h44, Function.iterate_succ_apply, h45, Function.iterate_succ_apply, h46, Function.iterate_succ_apply, h47, Function.iterate_one, h48]

theorem contact1430_all (u : ℕ) :
    shortcutStep^[12] (9 * (241131826 + 241864704 * u) - 1)
      = shortcutStep^[31] (9 * (173419099282 + 173946175488 * u) - 1) := by
  rw [iter1430_B9 u, iter1430_C9 u]

theorem contact2815_all (u : ℕ) :
    shortcutStep^[10] (9 * (62972722 + 241864704 * u) - 1)
      = shortcutStep^[32] (9 * (362313774226 + 1391569403904 * u) - 1) := by
  rw [iter2815_B9 u, iter2815_C9 u]

theorem q1430 {P : ℕ → Prop} (hP : ∀ n, P n ↔ P (shortcutStep n)) (w : ℕ)
    (hQ : NativeUpperPathAPI.Q P (241131826 + 241864704 * (7 + 8 * w))) :
    NativeUpperPathAPI.Q P (173419099282 + 173946175488 * (7 + 8 * w)) :=
  q_of_q hP (contact1430_all (7 + 8 * w))
    (by rw [iter1430_B15 w, iter1430_C34 w]) hQ

theorem q2815_57 {P : ℕ → Prop} (hP : ∀ n, P n ↔ P (shortcutStep n)) (v : ℕ)
    (hQ : NativeUpperPathAPI.Q P (62972722 + 241864704 * (57 + 16384 * v))) :
    NativeUpperPathAPI.Q P (362313774226 + 1391569403904 * (57 + 16384 * v)) :=
  q_of_q hP (contact2815_all (57 + 16384 * v))
    (by rw [iter2815_B26_57 v, iter2815_C48_57 v]) hQ

theorem q2815_6553 {P : ℕ → Prop} (hP : ∀ n, P n ↔ P (shortcutStep n)) (v : ℕ)
    (hQ : NativeUpperPathAPI.Q P (62972722 + 241864704 * (6553 + 16384 * v))) :
    NativeUpperPathAPI.Q P (362313774226 + 1391569403904 * (6553 + 16384 * v)) :=
  q_of_q hP (contact2815_all (6553 + 16384 * v))
    (by rw [iter2815_B26_6553 v, iter2815_C48_6553 v]) hQ

#print axioms contact1430_all
#print axioms contact2815_all
#print axioms q1430
#print axioms q2815_57
#print axioms q2815_6553

end CollatzConjecture.OwnerTerminalContacts
