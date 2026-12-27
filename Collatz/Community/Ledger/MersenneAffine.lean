import Collatz.Ledger.MixedResiduesMore

namespace MersenneAffine

open CollatzConjecture

theorem step_two_mul (s : ℕ) : shortcutStep (2 * s) = s := by
  unfold shortcutStep
  rw [if_pos ⟨s, by ring⟩]
  omega

theorem step_two_mul_add_one (s : ℕ) : shortcutStep (2 * s + 1) = 3 * s + 2 := by
  unfold shortcutStep
  rw [if_neg (by intro h; obtain ⟨r, hr⟩ := h; omega)]
  omega

theorem mersenne_B13 (u : ℕ) :
    shortcutStep^[13] (136522 + 73728 * u) = 328049 + 177147 * u := by
  have e0 : shortcutStep (136522 + 73728 * u) = 68261 + 36864 * u := by
    have h : 136522 + 73728 * u = 2 * (68261 + 36864 * u) := by ring
    rw [h, step_two_mul]
  have e1 : shortcutStep (68261 + 36864 * u) = 102392 + 55296 * u := by
    have h : 68261 + 36864 * u = 2 * (34130 + 18432 * u) + 1 := by ring
    rw [h, step_two_mul_add_one]; ring
  have e2 : shortcutStep (102392 + 55296 * u) = 51196 + 27648 * u := by
    have h : 102392 + 55296 * u = 2 * (51196 + 27648 * u) := by ring
    rw [h, step_two_mul]
  have e3 : shortcutStep (51196 + 27648 * u) = 25598 + 13824 * u := by
    have h : 51196 + 27648 * u = 2 * (25598 + 13824 * u) := by ring
    rw [h, step_two_mul]
  have e4 : shortcutStep (25598 + 13824 * u) = 12799 + 6912 * u := by
    have h : 25598 + 13824 * u = 2 * (12799 + 6912 * u) := by ring
    rw [h, step_two_mul]
  have e5 : shortcutStep (12799 + 6912 * u) = 19199 + 10368 * u := by
    have h : 12799 + 6912 * u = 2 * (6399 + 3456 * u) + 1 := by ring
    rw [h, step_two_mul_add_one]; ring
  have e6 : shortcutStep (19199 + 10368 * u) = 28799 + 15552 * u := by
    have h : 19199 + 10368 * u = 2 * (9599 + 5184 * u) + 1 := by ring
    rw [h, step_two_mul_add_one]; ring
  have e7 : shortcutStep (28799 + 15552 * u) = 43199 + 23328 * u := by
    have h : 28799 + 15552 * u = 2 * (14399 + 7776 * u) + 1 := by ring
    rw [h, step_two_mul_add_one]; ring
  have e8 : shortcutStep (43199 + 23328 * u) = 64799 + 34992 * u := by
    have h : 43199 + 23328 * u = 2 * (21599 + 11664 * u) + 1 := by ring
    rw [h, step_two_mul_add_one]; ring
  have e9 : shortcutStep (64799 + 34992 * u) = 97199 + 52488 * u := by
    have h : 64799 + 34992 * u = 2 * (32399 + 17496 * u) + 1 := by ring
    rw [h, step_two_mul_add_one]; ring
  have e10 : shortcutStep (97199 + 52488 * u) = 145799 + 78732 * u := by
    have h : 97199 + 52488 * u = 2 * (48599 + 26244 * u) + 1 := by ring
    rw [h, step_two_mul_add_one]; ring
  have e11 : shortcutStep (145799 + 78732 * u) = 218699 + 118098 * u := by
    have h : 145799 + 78732 * u = 2 * (72899 + 39366 * u) + 1 := by ring
    rw [h, step_two_mul_add_one]; ring
  have e12 : shortcutStep (218699 + 118098 * u) = 328049 + 177147 * u := by
    have h : 218699 + 118098 * u = 2 * (109349 + 59049 * u) + 1 := by ring
    rw [h, step_two_mul_add_one]; ring
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12]

theorem mersenne_X13 (u : ℕ) :
    shortcutStep^[13] (1228697 + 663552 * u) = 12149 + 6561 * u := by
  have e0 : shortcutStep (1228697 + 663552 * u) = 1843046 + 995328 * u := by
    have h : 1228697 + 663552 * u = 2 * (614348 + 331776 * u) + 1 := by ring
    rw [h, step_two_mul_add_one]; ring
  have e1 : shortcutStep (1843046 + 995328 * u) = 921523 + 497664 * u := by
    have h : 1843046 + 995328 * u = 2 * (921523 + 497664 * u) := by ring
    rw [h, step_two_mul]
  have e2 : shortcutStep (921523 + 497664 * u) = 1382285 + 746496 * u := by
    have h : 921523 + 497664 * u = 2 * (460761 + 248832 * u) + 1 := by ring
    rw [h, step_two_mul_add_one]; ring
  have e3 : shortcutStep (1382285 + 746496 * u) = 2073428 + 1119744 * u := by
    have h : 1382285 + 746496 * u = 2 * (691142 + 373248 * u) + 1 := by ring
    rw [h, step_two_mul_add_one]; ring
  have e4 : shortcutStep (2073428 + 1119744 * u) = 1036714 + 559872 * u := by
    have h : 2073428 + 1119744 * u = 2 * (1036714 + 559872 * u) := by ring
    rw [h, step_two_mul]
  have e5 : shortcutStep (1036714 + 559872 * u) = 518357 + 279936 * u := by
    have h : 1036714 + 559872 * u = 2 * (518357 + 279936 * u) := by ring
    rw [h, step_two_mul]
  have e6 : shortcutStep (518357 + 279936 * u) = 777536 + 419904 * u := by
    have h : 518357 + 279936 * u = 2 * (259178 + 139968 * u) + 1 := by ring
    rw [h, step_two_mul_add_one]; ring
  have e7 : shortcutStep (777536 + 419904 * u) = 388768 + 209952 * u := by
    have h : 777536 + 419904 * u = 2 * (388768 + 209952 * u) := by ring
    rw [h, step_two_mul]
  have e8 : shortcutStep (388768 + 209952 * u) = 194384 + 104976 * u := by
    have h : 388768 + 209952 * u = 2 * (194384 + 104976 * u) := by ring
    rw [h, step_two_mul]
  have e9 : shortcutStep (194384 + 104976 * u) = 97192 + 52488 * u := by
    have h : 194384 + 104976 * u = 2 * (97192 + 52488 * u) := by ring
    rw [h, step_two_mul]
  have e10 : shortcutStep (97192 + 52488 * u) = 48596 + 26244 * u := by
    have h : 97192 + 52488 * u = 2 * (48596 + 26244 * u) := by ring
    rw [h, step_two_mul]
  have e11 : shortcutStep (48596 + 26244 * u) = 24298 + 13122 * u := by
    have h : 48596 + 26244 * u = 2 * (24298 + 13122 * u) := by ring
    rw [h, step_two_mul]
  have e12 : shortcutStep (24298 + 13122 * u) = 12149 + 6561 * u := by
    have h : 24298 + 13122 * u = 2 * (12149 + 6561 * u) := by ring
    rw [h, step_two_mul]
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12]

theorem mersenne_identity (u : ℕ) :
    shortcutStep^[13] (136522 + 73728 * u) =
      27 * shortcutStep^[13] (1228697 + 663552 * u) + 26 := by
  rw [mersenne_B13, mersenne_X13]; ring

theorem mersenne_merge_253 (t : ℕ) :
    shortcutStep^[21] (136522 + 73728 * (253 + 256 * t)) = 529058 + 531441 * t ∧
    shortcutStep^[21] (1228697 + 663552 * (253 + 256 * t)) = 529058 + 531441 * t := by
  constructor
  · have h : 136522 + 73728 * (253 + 256 * t) = 18789706 + 18874368 * t := by ring
    rw [h]
    have e0 : shortcutStep (18789706 + 18874368 * t) = 9394853 + 9437184 * t := by
      have h : 18789706 + 18874368 * t = 2 * (9394853 + 9437184 * t) := by ring
      rw [h, step_two_mul]
    have e1 : shortcutStep (9394853 + 9437184 * t) = 14092280 + 14155776 * t := by
      have h : 9394853 + 9437184 * t = 2 * (4697426 + 4718592 * t) + 1 := by ring
      rw [h, step_two_mul_add_one]; ring
    have e2 : shortcutStep (14092280 + 14155776 * t) = 7046140 + 7077888 * t := by
      have h : 14092280 + 14155776 * t = 2 * (7046140 + 7077888 * t) := by ring
      rw [h, step_two_mul]
    have e3 : shortcutStep (7046140 + 7077888 * t) = 3523070 + 3538944 * t := by
      have h : 7046140 + 7077888 * t = 2 * (3523070 + 3538944 * t) := by ring
      rw [h, step_two_mul]
    have e4 : shortcutStep (3523070 + 3538944 * t) = 1761535 + 1769472 * t := by
      have h : 3523070 + 3538944 * t = 2 * (1761535 + 1769472 * t) := by ring
      rw [h, step_two_mul]
    have e5 : shortcutStep (1761535 + 1769472 * t) = 2642303 + 2654208 * t := by
      have h : 1761535 + 1769472 * t = 2 * (880767 + 884736 * t) + 1 := by ring
      rw [h, step_two_mul_add_one]; ring
    have e6 : shortcutStep (2642303 + 2654208 * t) = 3963455 + 3981312 * t := by
      have h : 2642303 + 2654208 * t = 2 * (1321151 + 1327104 * t) + 1 := by ring
      rw [h, step_two_mul_add_one]; ring
    have e7 : shortcutStep (3963455 + 3981312 * t) = 5945183 + 5971968 * t := by
      have h : 3963455 + 3981312 * t = 2 * (1981727 + 1990656 * t) + 1 := by ring
      rw [h, step_two_mul_add_one]; ring
    have e8 : shortcutStep (5945183 + 5971968 * t) = 8917775 + 8957952 * t := by
      have h : 5945183 + 5971968 * t = 2 * (2972591 + 2985984 * t) + 1 := by ring
      rw [h, step_two_mul_add_one]; ring
    have e9 : shortcutStep (8917775 + 8957952 * t) = 13376663 + 13436928 * t := by
      have h : 8917775 + 8957952 * t = 2 * (4458887 + 4478976 * t) + 1 := by ring
      rw [h, step_two_mul_add_one]; ring
    have e10 : shortcutStep (13376663 + 13436928 * t) = 20064995 + 20155392 * t := by
      have h : 13376663 + 13436928 * t = 2 * (6688331 + 6718464 * t) + 1 := by ring
      rw [h, step_two_mul_add_one]; ring
    have e11 : shortcutStep (20064995 + 20155392 * t) = 30097493 + 30233088 * t := by
      have h : 20064995 + 20155392 * t = 2 * (10032497 + 10077696 * t) + 1 := by ring
      rw [h, step_two_mul_add_one]; ring
    have e12 : shortcutStep (30097493 + 30233088 * t) = 45146240 + 45349632 * t := by
      have h : 30097493 + 30233088 * t = 2 * (15048746 + 15116544 * t) + 1 := by ring
      rw [h, step_two_mul_add_one]; ring
    have e13 : shortcutStep (45146240 + 45349632 * t) = 22573120 + 22674816 * t := by
      have h : 45146240 + 45349632 * t = 2 * (22573120 + 22674816 * t) := by ring
      rw [h, step_two_mul]
    have e14 : shortcutStep (22573120 + 22674816 * t) = 11286560 + 11337408 * t := by
      have h : 22573120 + 22674816 * t = 2 * (11286560 + 11337408 * t) := by ring
      rw [h, step_two_mul]
    have e15 : shortcutStep (11286560 + 11337408 * t) = 5643280 + 5668704 * t := by
      have h : 11286560 + 11337408 * t = 2 * (5643280 + 5668704 * t) := by ring
      rw [h, step_two_mul]
    have e16 : shortcutStep (5643280 + 5668704 * t) = 2821640 + 2834352 * t := by
      have h : 5643280 + 5668704 * t = 2 * (2821640 + 2834352 * t) := by ring
      rw [h, step_two_mul]
    have e17 : shortcutStep (2821640 + 2834352 * t) = 1410820 + 1417176 * t := by
      have h : 2821640 + 2834352 * t = 2 * (1410820 + 1417176 * t) := by ring
      rw [h, step_two_mul]
    have e18 : shortcutStep (1410820 + 1417176 * t) = 705410 + 708588 * t := by
      have h : 1410820 + 1417176 * t = 2 * (705410 + 708588 * t) := by ring
      rw [h, step_two_mul]
    have e19 : shortcutStep (705410 + 708588 * t) = 352705 + 354294 * t := by
      have h : 705410 + 708588 * t = 2 * (352705 + 354294 * t) := by ring
      rw [h, step_two_mul]
    have e20 : shortcutStep (352705 + 354294 * t) = 529058 + 531441 * t := by
      have h : 352705 + 354294 * t = 2 * (176352 + 177147 * t) + 1 := by ring
      rw [h, step_two_mul_add_one]; ring
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19, e20]
  · have h : 1228697 + 663552 * (253 + 256 * t) = 169107353 + 169869312 * t := by ring
    rw [h]
    have e0 : shortcutStep (169107353 + 169869312 * t) = 253661030 + 254803968 * t := by
      have h : 169107353 + 169869312 * t = 2 * (84553676 + 84934656 * t) + 1 := by ring
      rw [h, step_two_mul_add_one]; ring
    have e1 : shortcutStep (253661030 + 254803968 * t) = 126830515 + 127401984 * t := by
      have h : 253661030 + 254803968 * t = 2 * (126830515 + 127401984 * t) := by ring
      rw [h, step_two_mul]
    have e2 : shortcutStep (126830515 + 127401984 * t) = 190245773 + 191102976 * t := by
      have h : 126830515 + 127401984 * t = 2 * (63415257 + 63700992 * t) + 1 := by ring
      rw [h, step_two_mul_add_one]; ring
    have e3 : shortcutStep (190245773 + 191102976 * t) = 285368660 + 286654464 * t := by
      have h : 190245773 + 191102976 * t = 2 * (95122886 + 95551488 * t) + 1 := by ring
      rw [h, step_two_mul_add_one]; ring
    have e4 : shortcutStep (285368660 + 286654464 * t) = 142684330 + 143327232 * t := by
      have h : 285368660 + 286654464 * t = 2 * (142684330 + 143327232 * t) := by ring
      rw [h, step_two_mul]
    have e5 : shortcutStep (142684330 + 143327232 * t) = 71342165 + 71663616 * t := by
      have h : 142684330 + 143327232 * t = 2 * (71342165 + 71663616 * t) := by ring
      rw [h, step_two_mul]
    have e6 : shortcutStep (71342165 + 71663616 * t) = 107013248 + 107495424 * t := by
      have h : 71342165 + 71663616 * t = 2 * (35671082 + 35831808 * t) + 1 := by ring
      rw [h, step_two_mul_add_one]; ring
    have e7 : shortcutStep (107013248 + 107495424 * t) = 53506624 + 53747712 * t := by
      have h : 107013248 + 107495424 * t = 2 * (53506624 + 53747712 * t) := by ring
      rw [h, step_two_mul]
    have e8 : shortcutStep (53506624 + 53747712 * t) = 26753312 + 26873856 * t := by
      have h : 53506624 + 53747712 * t = 2 * (26753312 + 26873856 * t) := by ring
      rw [h, step_two_mul]
    have e9 : shortcutStep (26753312 + 26873856 * t) = 13376656 + 13436928 * t := by
      have h : 26753312 + 26873856 * t = 2 * (13376656 + 13436928 * t) := by ring
      rw [h, step_two_mul]
    have e10 : shortcutStep (13376656 + 13436928 * t) = 6688328 + 6718464 * t := by
      have h : 13376656 + 13436928 * t = 2 * (6688328 + 6718464 * t) := by ring
      rw [h, step_two_mul]
    have e11 : shortcutStep (6688328 + 6718464 * t) = 3344164 + 3359232 * t := by
      have h : 6688328 + 6718464 * t = 2 * (3344164 + 3359232 * t) := by ring
      rw [h, step_two_mul]
    have e12 : shortcutStep (3344164 + 3359232 * t) = 1672082 + 1679616 * t := by
      have h : 3344164 + 3359232 * t = 2 * (1672082 + 1679616 * t) := by ring
      rw [h, step_two_mul]
    have e13 : shortcutStep (1672082 + 1679616 * t) = 836041 + 839808 * t := by
      have h : 1672082 + 1679616 * t = 2 * (836041 + 839808 * t) := by ring
      rw [h, step_two_mul]
    have e14 : shortcutStep (836041 + 839808 * t) = 1254062 + 1259712 * t := by
      have h : 836041 + 839808 * t = 2 * (418020 + 419904 * t) + 1 := by ring
      rw [h, step_two_mul_add_one]; ring
    have e15 : shortcutStep (1254062 + 1259712 * t) = 627031 + 629856 * t := by
      have h : 1254062 + 1259712 * t = 2 * (627031 + 629856 * t) := by ring
      rw [h, step_two_mul]
    have e16 : shortcutStep (627031 + 629856 * t) = 940547 + 944784 * t := by
      have h : 627031 + 629856 * t = 2 * (313515 + 314928 * t) + 1 := by ring
      rw [h, step_two_mul_add_one]; ring
    have e17 : shortcutStep (940547 + 944784 * t) = 1410821 + 1417176 * t := by
      have h : 940547 + 944784 * t = 2 * (470273 + 472392 * t) + 1 := by ring
      rw [h, step_two_mul_add_one]; ring
    have e18 : shortcutStep (1410821 + 1417176 * t) = 2116232 + 2125764 * t := by
      have h : 1410821 + 1417176 * t = 2 * (705410 + 708588 * t) + 1 := by ring
      rw [h, step_two_mul_add_one]; ring
    have e19 : shortcutStep (2116232 + 2125764 * t) = 1058116 + 1062882 * t := by
      have h : 2116232 + 2125764 * t = 2 * (1058116 + 1062882 * t) := by ring
      rw [h, step_two_mul]
    have e20 : shortcutStep (1058116 + 1062882 * t) = 529058 + 531441 * t := by
      have h : 1058116 + 1062882 * t = 2 * (529058 + 531441 * t) := by ring
      rw [h, step_two_mul]
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19, e20]

#print axioms mersenne_B13
#print axioms mersenne_X13
#print axioms mersenne_merge_253

end MersenneAffine
