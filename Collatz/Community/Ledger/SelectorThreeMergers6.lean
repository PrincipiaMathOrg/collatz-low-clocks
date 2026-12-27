import Collatz.Community.Ledger.SelectorThreeMergers5

/- Selector-three branch mergers, mod-4096 extension
   batch 3 (lean-514e535195a4). Final twenty-four
   clock-12 merger classes for (1 + 243u, 2 + 729u),
   exact-verified, completing the 79 new mod-4096
   classes at clock <= 12. NOT established: depth-20
   coverage, support_iff composition, tariff/fee
   bounds, NewPurchase source exclusion. Collatz is
   not proved; remainder released open. -/

namespace CollatzConjecture.SelectorThreeMergers

/-- Merger class `u = 1411 mod 4096`, meeting at clock 12. -/
theorem merger6_u1411 (s : ℕ) :
    T^[ 12] (1 + 243 * (1411 + 4096 * s)) = 20342 + 59049 * s ∧
    T^[ 12] (2 + 729 * (1411 + 4096 * s)) = 20342 + 59049 * s := by
  constructor
  · show T^[ 12] (1 + 243 * (1411 + 4096 * s)) = 20342 + 59049 * s
    have hstart : (1 + 243 * (1411 + 4096 * s)) = 342874 + 995328 * s := by ring
    rw [hstart]
    have h0 : T (342874 + 995328 * s) = 171437 + 497664 * s := by
      rw [T_even (by omega)]; omega
    have h1 : T (171437 + 497664 * s) = 257156 + 746496 * s := by
      rw [T_odd (by omega)]; omega
    have h2 : T (257156 + 746496 * s) = 128578 + 373248 * s := by
      rw [T_even (by omega)]; omega
    have h3 : T (128578 + 373248 * s) = 64289 + 186624 * s := by
      rw [T_even (by omega)]; omega
    have h4 : T (64289 + 186624 * s) = 96434 + 279936 * s := by
      rw [T_odd (by omega)]; omega
    have h5 : T (96434 + 279936 * s) = 48217 + 139968 * s := by
      rw [T_even (by omega)]; omega
    have h6 : T (48217 + 139968 * s) = 72326 + 209952 * s := by
      rw [T_odd (by omega)]; omega
    have h7 : T (72326 + 209952 * s) = 36163 + 104976 * s := by
      rw [T_even (by omega)]; omega
    have h8 : T (36163 + 104976 * s) = 54245 + 157464 * s := by
      rw [T_odd (by omega)]; omega
    have h9 : T (54245 + 157464 * s) = 81368 + 236196 * s := by
      rw [T_odd (by omega)]; omega
    have h10 : T (81368 + 236196 * s) = 40684 + 118098 * s := by
      rw [T_even (by omega)]; omega
    have h11 : T (40684 + 118098 * s) = 20342 + 59049 * s := by
      rw [T_even (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]
    rfl
  · show T^[ 12] (2 + 729 * (1411 + 4096 * s)) = 20342 + 59049 * s
    have hstart : (2 + 729 * (1411 + 4096 * s)) = 1028621 + 2985984 * s := by ring
    rw [hstart]
    have h0 : T (1028621 + 2985984 * s) = 1542932 + 4478976 * s := by
      rw [T_odd (by omega)]; omega
    have h1 : T (1542932 + 4478976 * s) = 771466 + 2239488 * s := by
      rw [T_even (by omega)]; omega
    have h2 : T (771466 + 2239488 * s) = 385733 + 1119744 * s := by
      rw [T_even (by omega)]; omega
    have h3 : T (385733 + 1119744 * s) = 578600 + 1679616 * s := by
      rw [T_odd (by omega)]; omega
    have h4 : T (578600 + 1679616 * s) = 289300 + 839808 * s := by
      rw [T_even (by omega)]; omega
    have h5 : T (289300 + 839808 * s) = 144650 + 419904 * s := by
      rw [T_even (by omega)]; omega
    have h6 : T (144650 + 419904 * s) = 72325 + 209952 * s := by
      rw [T_even (by omega)]; omega
    have h7 : T (72325 + 209952 * s) = 108488 + 314928 * s := by
      rw [T_odd (by omega)]; omega
    have h8 : T (108488 + 314928 * s) = 54244 + 157464 * s := by
      rw [T_even (by omega)]; omega
    have h9 : T (54244 + 157464 * s) = 27122 + 78732 * s := by
      rw [T_even (by omega)]; omega
    have h10 : T (27122 + 78732 * s) = 13561 + 39366 * s := by
      rw [T_even (by omega)]; omega
    have h11 : T (13561 + 39366 * s) = 20342 + 59049 * s := by
      rw [T_odd (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]
    rfl

/-- Merger class `u = 1428 mod 4096`, meeting at clock 12. -/
theorem merger6_u1428 (s : ℕ) :
    T^[ 12] (1 + 243 * (1428 + 4096 * s)) = 61760 + 177147 * s ∧
    T^[ 12] (2 + 729 * (1428 + 4096 * s)) = 61760 + 177147 * s := by
  constructor
  · show T^[ 12] (1 + 243 * (1428 + 4096 * s)) = 61760 + 177147 * s
    have hstart : (1 + 243 * (1428 + 4096 * s)) = 347005 + 995328 * s := by ring
    rw [hstart]
    have h0 : T (347005 + 995328 * s) = 520508 + 1492992 * s := by
      rw [T_odd (by omega)]; omega
    have h1 : T (520508 + 1492992 * s) = 260254 + 746496 * s := by
      rw [T_even (by omega)]; omega
    have h2 : T (260254 + 746496 * s) = 130127 + 373248 * s := by
      rw [T_even (by omega)]; omega
    have h3 : T (130127 + 373248 * s) = 195191 + 559872 * s := by
      rw [T_odd (by omega)]; omega
    have h4 : T (195191 + 559872 * s) = 292787 + 839808 * s := by
      rw [T_odd (by omega)]; omega
    have h5 : T (292787 + 839808 * s) = 439181 + 1259712 * s := by
      rw [T_odd (by omega)]; omega
    have h6 : T (439181 + 1259712 * s) = 658772 + 1889568 * s := by
      rw [T_odd (by omega)]; omega
    have h7 : T (658772 + 1889568 * s) = 329386 + 944784 * s := by
      rw [T_even (by omega)]; omega
    have h8 : T (329386 + 944784 * s) = 164693 + 472392 * s := by
      rw [T_even (by omega)]; omega
    have h9 : T (164693 + 472392 * s) = 247040 + 708588 * s := by
      rw [T_odd (by omega)]; omega
    have h10 : T (247040 + 708588 * s) = 123520 + 354294 * s := by
      rw [T_even (by omega)]; omega
    have h11 : T (123520 + 354294 * s) = 61760 + 177147 * s := by
      rw [T_even (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]
    rfl
  · show T^[ 12] (2 + 729 * (1428 + 4096 * s)) = 61760 + 177147 * s
    have hstart : (2 + 729 * (1428 + 4096 * s)) = 1041014 + 2985984 * s := by ring
    rw [hstart]
    have h0 : T (1041014 + 2985984 * s) = 520507 + 1492992 * s := by
      rw [T_even (by omega)]; omega
    have h1 : T (520507 + 1492992 * s) = 780761 + 2239488 * s := by
      rw [T_odd (by omega)]; omega
    have h2 : T (780761 + 2239488 * s) = 1171142 + 3359232 * s := by
      rw [T_odd (by omega)]; omega
    have h3 : T (1171142 + 3359232 * s) = 585571 + 1679616 * s := by
      rw [T_even (by omega)]; omega
    have h4 : T (585571 + 1679616 * s) = 878357 + 2519424 * s := by
      rw [T_odd (by omega)]; omega
    have h5 : T (878357 + 2519424 * s) = 1317536 + 3779136 * s := by
      rw [T_odd (by omega)]; omega
    have h6 : T (1317536 + 3779136 * s) = 658768 + 1889568 * s := by
      rw [T_even (by omega)]; omega
    have h7 : T (658768 + 1889568 * s) = 329384 + 944784 * s := by
      rw [T_even (by omega)]; omega
    have h8 : T (329384 + 944784 * s) = 164692 + 472392 * s := by
      rw [T_even (by omega)]; omega
    have h9 : T (164692 + 472392 * s) = 82346 + 236196 * s := by
      rw [T_even (by omega)]; omega
    have h10 : T (82346 + 236196 * s) = 41173 + 118098 * s := by
      rw [T_even (by omega)]; omega
    have h11 : T (41173 + 118098 * s) = 61760 + 177147 * s := by
      rw [T_odd (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]
    rfl

/-- Merger class `u = 1495 mod 4096`, meeting at clock 12. -/
theorem merger6_u1495 (s : ℕ) :
    T^[ 12] (1 + 243 * (1495 + 4096 * s)) = 64658 + 177147 * s ∧
    T^[ 12] (2 + 729 * (1495 + 4096 * s)) = 64658 + 177147 * s := by
  constructor
  · show T^[ 12] (1 + 243 * (1495 + 4096 * s)) = 64658 + 177147 * s
    have hstart : (1 + 243 * (1495 + 4096 * s)) = 363286 + 995328 * s := by ring
    rw [hstart]
    have h0 : T (363286 + 995328 * s) = 181643 + 497664 * s := by
      rw [T_even (by omega)]; omega
    have h1 : T (181643 + 497664 * s) = 272465 + 746496 * s := by
      rw [T_odd (by omega)]; omega
    have h2 : T (272465 + 746496 * s) = 408698 + 1119744 * s := by
      rw [T_odd (by omega)]; omega
    have h3 : T (408698 + 1119744 * s) = 204349 + 559872 * s := by
      rw [T_even (by omega)]; omega
    have h4 : T (204349 + 559872 * s) = 306524 + 839808 * s := by
      rw [T_odd (by omega)]; omega
    have h5 : T (306524 + 839808 * s) = 153262 + 419904 * s := by
      rw [T_even (by omega)]; omega
    have h6 : T (153262 + 419904 * s) = 76631 + 209952 * s := by
      rw [T_even (by omega)]; omega
    have h7 : T (76631 + 209952 * s) = 114947 + 314928 * s := by
      rw [T_odd (by omega)]; omega
    have h8 : T (114947 + 314928 * s) = 172421 + 472392 * s := by
      rw [T_odd (by omega)]; omega
    have h9 : T (172421 + 472392 * s) = 258632 + 708588 * s := by
      rw [T_odd (by omega)]; omega
    have h10 : T (258632 + 708588 * s) = 129316 + 354294 * s := by
      rw [T_even (by omega)]; omega
    have h11 : T (129316 + 354294 * s) = 64658 + 177147 * s := by
      rw [T_even (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]
    rfl
  · show T^[ 12] (2 + 729 * (1495 + 4096 * s)) = 64658 + 177147 * s
    have hstart : (2 + 729 * (1495 + 4096 * s)) = 1089857 + 2985984 * s := by ring
    rw [hstart]
    have h0 : T (1089857 + 2985984 * s) = 1634786 + 4478976 * s := by
      rw [T_odd (by omega)]; omega
    have h1 : T (1634786 + 4478976 * s) = 817393 + 2239488 * s := by
      rw [T_even (by omega)]; omega
    have h2 : T (817393 + 2239488 * s) = 1226090 + 3359232 * s := by
      rw [T_odd (by omega)]; omega
    have h3 : T (1226090 + 3359232 * s) = 613045 + 1679616 * s := by
      rw [T_even (by omega)]; omega
    have h4 : T (613045 + 1679616 * s) = 919568 + 2519424 * s := by
      rw [T_odd (by omega)]; omega
    have h5 : T (919568 + 2519424 * s) = 459784 + 1259712 * s := by
      rw [T_even (by omega)]; omega
    have h6 : T (459784 + 1259712 * s) = 229892 + 629856 * s := by
      rw [T_even (by omega)]; omega
    have h7 : T (229892 + 629856 * s) = 114946 + 314928 * s := by
      rw [T_even (by omega)]; omega
    have h8 : T (114946 + 314928 * s) = 57473 + 157464 * s := by
      rw [T_even (by omega)]; omega
    have h9 : T (57473 + 157464 * s) = 86210 + 236196 * s := by
      rw [T_odd (by omega)]; omega
    have h10 : T (86210 + 236196 * s) = 43105 + 118098 * s := by
      rw [T_even (by omega)]; omega
    have h11 : T (43105 + 118098 * s) = 64658 + 177147 * s := by
      rw [T_odd (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]
    rfl

/-- Merger class `u = 1536 mod 4096`, meeting at clock 12. -/
theorem merger6_u1536 (s : ℕ) :
    T^[ 12] (1 + 243 * (1536 + 4096 * s)) = 66431 + 177147 * s ∧
    T^[ 12] (2 + 729 * (1536 + 4096 * s)) = 66431 + 177147 * s := by
  constructor
  · show T^[ 12] (1 + 243 * (1536 + 4096 * s)) = 66431 + 177147 * s
    have hstart : (1 + 243 * (1536 + 4096 * s)) = 373249 + 995328 * s := by ring
    rw [hstart]
    have h0 : T (373249 + 995328 * s) = 559874 + 1492992 * s := by
      rw [T_odd (by omega)]; omega
    have h1 : T (559874 + 1492992 * s) = 279937 + 746496 * s := by
      rw [T_even (by omega)]; omega
    have h2 : T (279937 + 746496 * s) = 419906 + 1119744 * s := by
      rw [T_odd (by omega)]; omega
    have h3 : T (419906 + 1119744 * s) = 209953 + 559872 * s := by
      rw [T_even (by omega)]; omega
    have h4 : T (209953 + 559872 * s) = 314930 + 839808 * s := by
      rw [T_odd (by omega)]; omega
    have h5 : T (314930 + 839808 * s) = 157465 + 419904 * s := by
      rw [T_even (by omega)]; omega
    have h6 : T (157465 + 419904 * s) = 236198 + 629856 * s := by
      rw [T_odd (by omega)]; omega
    have h7 : T (236198 + 629856 * s) = 118099 + 314928 * s := by
      rw [T_even (by omega)]; omega
    have h8 : T (118099 + 314928 * s) = 177149 + 472392 * s := by
      rw [T_odd (by omega)]; omega
    have h9 : T (177149 + 472392 * s) = 265724 + 708588 * s := by
      rw [T_odd (by omega)]; omega
    have h10 : T (265724 + 708588 * s) = 132862 + 354294 * s := by
      rw [T_even (by omega)]; omega
    have h11 : T (132862 + 354294 * s) = 66431 + 177147 * s := by
      rw [T_even (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]
    rfl
  · show T^[ 12] (2 + 729 * (1536 + 4096 * s)) = 66431 + 177147 * s
    have hstart : (2 + 729 * (1536 + 4096 * s)) = 1119746 + 2985984 * s := by ring
    rw [hstart]
    have h0 : T (1119746 + 2985984 * s) = 559873 + 1492992 * s := by
      rw [T_even (by omega)]; omega
    have h1 : T (559873 + 1492992 * s) = 839810 + 2239488 * s := by
      rw [T_odd (by omega)]; omega
    have h2 : T (839810 + 2239488 * s) = 419905 + 1119744 * s := by
      rw [T_even (by omega)]; omega
    have h3 : T (419905 + 1119744 * s) = 629858 + 1679616 * s := by
      rw [T_odd (by omega)]; omega
    have h4 : T (629858 + 1679616 * s) = 314929 + 839808 * s := by
      rw [T_even (by omega)]; omega
    have h5 : T (314929 + 839808 * s) = 472394 + 1259712 * s := by
      rw [T_odd (by omega)]; omega
    have h6 : T (472394 + 1259712 * s) = 236197 + 629856 * s := by
      rw [T_even (by omega)]; omega
    have h7 : T (236197 + 629856 * s) = 354296 + 944784 * s := by
      rw [T_odd (by omega)]; omega
    have h8 : T (354296 + 944784 * s) = 177148 + 472392 * s := by
      rw [T_even (by omega)]; omega
    have h9 : T (177148 + 472392 * s) = 88574 + 236196 * s := by
      rw [T_even (by omega)]; omega
    have h10 : T (88574 + 236196 * s) = 44287 + 118098 * s := by
      rw [T_even (by omega)]; omega
    have h11 : T (44287 + 118098 * s) = 66431 + 177147 * s := by
      rw [T_odd (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]
    rfl

/-- Merger class `u = 1716 mod 4096`, meeting at clock 12. -/
theorem merger6_u1716 (s : ℕ) :
    T^[ 12] (1 + 243 * (1716 + 4096 * s)) = 74216 + 177147 * s ∧
    T^[ 12] (2 + 729 * (1716 + 4096 * s)) = 74216 + 177147 * s := by
  constructor
  · show T^[ 12] (1 + 243 * (1716 + 4096 * s)) = 74216 + 177147 * s
    have hstart : (1 + 243 * (1716 + 4096 * s)) = 416989 + 995328 * s := by ring
    rw [hstart]
    have h0 : T (416989 + 995328 * s) = 625484 + 1492992 * s := by
      rw [T_odd (by omega)]; omega
    have h1 : T (625484 + 1492992 * s) = 312742 + 746496 * s := by
      rw [T_even (by omega)]; omega
    have h2 : T (312742 + 746496 * s) = 156371 + 373248 * s := by
      rw [T_even (by omega)]; omega
    have h3 : T (156371 + 373248 * s) = 234557 + 559872 * s := by
      rw [T_odd (by omega)]; omega
    have h4 : T (234557 + 559872 * s) = 351836 + 839808 * s := by
      rw [T_odd (by omega)]; omega
    have h5 : T (351836 + 839808 * s) = 175918 + 419904 * s := by
      rw [T_even (by omega)]; omega
    have h6 : T (175918 + 419904 * s) = 87959 + 209952 * s := by
      rw [T_even (by omega)]; omega
    have h7 : T (87959 + 209952 * s) = 131939 + 314928 * s := by
      rw [T_odd (by omega)]; omega
    have h8 : T (131939 + 314928 * s) = 197909 + 472392 * s := by
      rw [T_odd (by omega)]; omega
    have h9 : T (197909 + 472392 * s) = 296864 + 708588 * s := by
      rw [T_odd (by omega)]; omega
    have h10 : T (296864 + 708588 * s) = 148432 + 354294 * s := by
      rw [T_even (by omega)]; omega
    have h11 : T (148432 + 354294 * s) = 74216 + 177147 * s := by
      rw [T_even (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]
    rfl
  · show T^[ 12] (2 + 729 * (1716 + 4096 * s)) = 74216 + 177147 * s
    have hstart : (2 + 729 * (1716 + 4096 * s)) = 1250966 + 2985984 * s := by ring
    rw [hstart]
    have h0 : T (1250966 + 2985984 * s) = 625483 + 1492992 * s := by
      rw [T_even (by omega)]; omega
    have h1 : T (625483 + 1492992 * s) = 938225 + 2239488 * s := by
      rw [T_odd (by omega)]; omega
    have h2 : T (938225 + 2239488 * s) = 1407338 + 3359232 * s := by
      rw [T_odd (by omega)]; omega
    have h3 : T (1407338 + 3359232 * s) = 703669 + 1679616 * s := by
      rw [T_even (by omega)]; omega
    have h4 : T (703669 + 1679616 * s) = 1055504 + 2519424 * s := by
      rw [T_odd (by omega)]; omega
    have h5 : T (1055504 + 2519424 * s) = 527752 + 1259712 * s := by
      rw [T_even (by omega)]; omega
    have h6 : T (527752 + 1259712 * s) = 263876 + 629856 * s := by
      rw [T_even (by omega)]; omega
    have h7 : T (263876 + 629856 * s) = 131938 + 314928 * s := by
      rw [T_even (by omega)]; omega
    have h8 : T (131938 + 314928 * s) = 65969 + 157464 * s := by
      rw [T_even (by omega)]; omega
    have h9 : T (65969 + 157464 * s) = 98954 + 236196 * s := by
      rw [T_odd (by omega)]; omega
    have h10 : T (98954 + 236196 * s) = 49477 + 118098 * s := by
      rw [T_even (by omega)]; omega
    have h11 : T (49477 + 118098 * s) = 74216 + 177147 * s := by
      rw [T_odd (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]
    rfl

/-- Merger class `u = 1952 mod 4096`, meeting at clock 12. -/
theorem merger6_u1952 (s : ℕ) :
    T^[ 12] (1 + 243 * (1952 + 4096 * s)) = 759800 + 1594323 * s ∧
    T^[ 12] (2 + 729 * (1952 + 4096 * s)) = 759800 + 1594323 * s := by
  constructor
  · show T^[ 12] (1 + 243 * (1952 + 4096 * s)) = 759800 + 1594323 * s
    have hstart : (1 + 243 * (1952 + 4096 * s)) = 474337 + 995328 * s := by ring
    rw [hstart]
    have h0 : T (474337 + 995328 * s) = 711506 + 1492992 * s := by
      rw [T_odd (by omega)]; omega
    have h1 : T (711506 + 1492992 * s) = 355753 + 746496 * s := by
      rw [T_even (by omega)]; omega
    have h2 : T (355753 + 746496 * s) = 533630 + 1119744 * s := by
      rw [T_odd (by omega)]; omega
    have h3 : T (533630 + 1119744 * s) = 266815 + 559872 * s := by
      rw [T_even (by omega)]; omega
    have h4 : T (266815 + 559872 * s) = 400223 + 839808 * s := by
      rw [T_odd (by omega)]; omega
    have h5 : T (400223 + 839808 * s) = 600335 + 1259712 * s := by
      rw [T_odd (by omega)]; omega
    have h6 : T (600335 + 1259712 * s) = 900503 + 1889568 * s := by
      rw [T_odd (by omega)]; omega
    have h7 : T (900503 + 1889568 * s) = 1350755 + 2834352 * s := by
      rw [T_odd (by omega)]; omega
    have h8 : T (1350755 + 2834352 * s) = 2026133 + 4251528 * s := by
      rw [T_odd (by omega)]; omega
    have h9 : T (2026133 + 4251528 * s) = 3039200 + 6377292 * s := by
      rw [T_odd (by omega)]; omega
    have h10 : T (3039200 + 6377292 * s) = 1519600 + 3188646 * s := by
      rw [T_even (by omega)]; omega
    have h11 : T (1519600 + 3188646 * s) = 759800 + 1594323 * s := by
      rw [T_even (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]
    rfl
  · show T^[ 12] (2 + 729 * (1952 + 4096 * s)) = 759800 + 1594323 * s
    have hstart : (2 + 729 * (1952 + 4096 * s)) = 1423010 + 2985984 * s := by ring
    rw [hstart]
    have h0 : T (1423010 + 2985984 * s) = 711505 + 1492992 * s := by
      rw [T_even (by omega)]; omega
    have h1 : T (711505 + 1492992 * s) = 1067258 + 2239488 * s := by
      rw [T_odd (by omega)]; omega
    have h2 : T (1067258 + 2239488 * s) = 533629 + 1119744 * s := by
      rw [T_even (by omega)]; omega
    have h3 : T (533629 + 1119744 * s) = 800444 + 1679616 * s := by
      rw [T_odd (by omega)]; omega
    have h4 : T (800444 + 1679616 * s) = 400222 + 839808 * s := by
      rw [T_even (by omega)]; omega
    have h5 : T (400222 + 839808 * s) = 200111 + 419904 * s := by
      rw [T_even (by omega)]; omega
    have h6 : T (200111 + 419904 * s) = 300167 + 629856 * s := by
      rw [T_odd (by omega)]; omega
    have h7 : T (300167 + 629856 * s) = 450251 + 944784 * s := by
      rw [T_odd (by omega)]; omega
    have h8 : T (450251 + 944784 * s) = 675377 + 1417176 * s := by
      rw [T_odd (by omega)]; omega
    have h9 : T (675377 + 1417176 * s) = 1013066 + 2125764 * s := by
      rw [T_odd (by omega)]; omega
    have h10 : T (1013066 + 2125764 * s) = 506533 + 1062882 * s := by
      rw [T_even (by omega)]; omega
    have h11 : T (506533 + 1062882 * s) = 759800 + 1594323 * s := by
      rw [T_odd (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]
    rfl

/-- Merger class `u = 2232 mod 4096`, meeting at clock 12. -/
theorem merger6_u2232 (s : ℕ) :
    T^[ 12] (1 + 243 * (2232 + 4096 * s)) = 2606357 + 4782969 * s ∧
    T^[ 12] (2 + 729 * (2232 + 4096 * s)) = 2606357 + 4782969 * s := by
  constructor
  · show T^[ 12] (1 + 243 * (2232 + 4096 * s)) = 2606357 + 4782969 * s
    have hstart : (1 + 243 * (2232 + 4096 * s)) = 542377 + 995328 * s := by ring
    rw [hstart]
    have h0 : T (542377 + 995328 * s) = 813566 + 1492992 * s := by
      rw [T_odd (by omega)]; omega
    have h1 : T (813566 + 1492992 * s) = 406783 + 746496 * s := by
      rw [T_even (by omega)]; omega
    have h2 : T (406783 + 746496 * s) = 610175 + 1119744 * s := by
      rw [T_odd (by omega)]; omega
    have h3 : T (610175 + 1119744 * s) = 915263 + 1679616 * s := by
      rw [T_odd (by omega)]; omega
    have h4 : T (915263 + 1679616 * s) = 1372895 + 2519424 * s := by
      rw [T_odd (by omega)]; omega
    have h5 : T (1372895 + 2519424 * s) = 2059343 + 3779136 * s := by
      rw [T_odd (by omega)]; omega
    have h6 : T (2059343 + 3779136 * s) = 3089015 + 5668704 * s := by
      rw [T_odd (by omega)]; omega
    have h7 : T (3089015 + 5668704 * s) = 4633523 + 8503056 * s := by
      rw [T_odd (by omega)]; omega
    have h8 : T (4633523 + 8503056 * s) = 6950285 + 12754584 * s := by
      rw [T_odd (by omega)]; omega
    have h9 : T (6950285 + 12754584 * s) = 10425428 + 19131876 * s := by
      rw [T_odd (by omega)]; omega
    have h10 : T (10425428 + 19131876 * s) = 5212714 + 9565938 * s := by
      rw [T_even (by omega)]; omega
    have h11 : T (5212714 + 9565938 * s) = 2606357 + 4782969 * s := by
      rw [T_even (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]
    rfl
  · show T^[ 12] (2 + 729 * (2232 + 4096 * s)) = 2606357 + 4782969 * s
    have hstart : (2 + 729 * (2232 + 4096 * s)) = 1627130 + 2985984 * s := by ring
    rw [hstart]
    have h0 : T (1627130 + 2985984 * s) = 813565 + 1492992 * s := by
      rw [T_even (by omega)]; omega
    have h1 : T (813565 + 1492992 * s) = 1220348 + 2239488 * s := by
      rw [T_odd (by omega)]; omega
    have h2 : T (1220348 + 2239488 * s) = 610174 + 1119744 * s := by
      rw [T_even (by omega)]; omega
    have h3 : T (610174 + 1119744 * s) = 305087 + 559872 * s := by
      rw [T_even (by omega)]; omega
    have h4 : T (305087 + 559872 * s) = 457631 + 839808 * s := by
      rw [T_odd (by omega)]; omega
    have h5 : T (457631 + 839808 * s) = 686447 + 1259712 * s := by
      rw [T_odd (by omega)]; omega
    have h6 : T (686447 + 1259712 * s) = 1029671 + 1889568 * s := by
      rw [T_odd (by omega)]; omega
    have h7 : T (1029671 + 1889568 * s) = 1544507 + 2834352 * s := by
      rw [T_odd (by omega)]; omega
    have h8 : T (1544507 + 2834352 * s) = 2316761 + 4251528 * s := by
      rw [T_odd (by omega)]; omega
    have h9 : T (2316761 + 4251528 * s) = 3475142 + 6377292 * s := by
      rw [T_odd (by omega)]; omega
    have h10 : T (3475142 + 6377292 * s) = 1737571 + 3188646 * s := by
      rw [T_even (by omega)]; omega
    have h11 : T (1737571 + 3188646 * s) = 2606357 + 4782969 * s := by
      rw [T_odd (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]
    rfl

/-- Merger class `u = 2408 mod 4096`, meeting at clock 12. -/
theorem merger6_u2408 (s : ℕ) :
    T^[ 12] (1 + 243 * (2408 + 4096 * s)) = 34715 + 59049 * s ∧
    T^[ 12] (2 + 729 * (2408 + 4096 * s)) = 34715 + 59049 * s := by
  constructor
  · show T^[ 12] (1 + 243 * (2408 + 4096 * s)) = 34715 + 59049 * s
    have hstart : (1 + 243 * (2408 + 4096 * s)) = 585145 + 995328 * s := by ring
    rw [hstart]
    have h0 : T (585145 + 995328 * s) = 877718 + 1492992 * s := by
      rw [T_odd (by omega)]; omega
    have h1 : T (877718 + 1492992 * s) = 438859 + 746496 * s := by
      rw [T_even (by omega)]; omega
    have h2 : T (438859 + 746496 * s) = 658289 + 1119744 * s := by
      rw [T_odd (by omega)]; omega
    have h3 : T (658289 + 1119744 * s) = 987434 + 1679616 * s := by
      rw [T_odd (by omega)]; omega
    have h4 : T (987434 + 1679616 * s) = 493717 + 839808 * s := by
      rw [T_even (by omega)]; omega
    have h5 : T (493717 + 839808 * s) = 740576 + 1259712 * s := by
      rw [T_odd (by omega)]; omega
    have h6 : T (740576 + 1259712 * s) = 370288 + 629856 * s := by
      rw [T_even (by omega)]; omega
    have h7 : T (370288 + 629856 * s) = 185144 + 314928 * s := by
      rw [T_even (by omega)]; omega
    have h8 : T (185144 + 314928 * s) = 92572 + 157464 * s := by
      rw [T_even (by omega)]; omega
    have h9 : T (92572 + 157464 * s) = 46286 + 78732 * s := by
      rw [T_even (by omega)]; omega
    have h10 : T (46286 + 78732 * s) = 23143 + 39366 * s := by
      rw [T_even (by omega)]; omega
    have h11 : T (23143 + 39366 * s) = 34715 + 59049 * s := by
      rw [T_odd (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]
    rfl
  · show T^[ 12] (2 + 729 * (2408 + 4096 * s)) = 34715 + 59049 * s
    have hstart : (2 + 729 * (2408 + 4096 * s)) = 1755434 + 2985984 * s := by ring
    rw [hstart]
    have h0 : T (1755434 + 2985984 * s) = 877717 + 1492992 * s := by
      rw [T_even (by omega)]; omega
    have h1 : T (877717 + 1492992 * s) = 1316576 + 2239488 * s := by
      rw [T_odd (by omega)]; omega
    have h2 : T (1316576 + 2239488 * s) = 658288 + 1119744 * s := by
      rw [T_even (by omega)]; omega
    have h3 : T (658288 + 1119744 * s) = 329144 + 559872 * s := by
      rw [T_even (by omega)]; omega
    have h4 : T (329144 + 559872 * s) = 164572 + 279936 * s := by
      rw [T_even (by omega)]; omega
    have h5 : T (164572 + 279936 * s) = 82286 + 139968 * s := by
      rw [T_even (by omega)]; omega
    have h6 : T (82286 + 139968 * s) = 41143 + 69984 * s := by
      rw [T_even (by omega)]; omega
    have h7 : T (41143 + 69984 * s) = 61715 + 104976 * s := by
      rw [T_odd (by omega)]; omega
    have h8 : T (61715 + 104976 * s) = 92573 + 157464 * s := by
      rw [T_odd (by omega)]; omega
    have h9 : T (92573 + 157464 * s) = 138860 + 236196 * s := by
      rw [T_odd (by omega)]; omega
    have h10 : T (138860 + 236196 * s) = 69430 + 118098 * s := by
      rw [T_even (by omega)]; omega
    have h11 : T (69430 + 118098 * s) = 34715 + 59049 * s := by
      rw [T_even (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]
    rfl

/-- Merger class `u = 2713 mod 4096`, meeting at clock 12. -/
theorem merger6_u2713 (s : ℕ) :
    T^[ 12] (1 + 243 * (2713 + 4096 * s)) = 117335 + 177147 * s ∧
    T^[ 12] (2 + 729 * (2713 + 4096 * s)) = 117335 + 177147 * s := by
  constructor
  · show T^[ 12] (1 + 243 * (2713 + 4096 * s)) = 117335 + 177147 * s
    have hstart : (1 + 243 * (2713 + 4096 * s)) = 659260 + 995328 * s := by ring
    rw [hstart]
    have h0 : T (659260 + 995328 * s) = 329630 + 497664 * s := by
      rw [T_even (by omega)]; omega
    have h1 : T (329630 + 497664 * s) = 164815 + 248832 * s := by
      rw [T_even (by omega)]; omega
    have h2 : T (164815 + 248832 * s) = 247223 + 373248 * s := by
      rw [T_odd (by omega)]; omega
    have h3 : T (247223 + 373248 * s) = 370835 + 559872 * s := by
      rw [T_odd (by omega)]; omega
    have h4 : T (370835 + 559872 * s) = 556253 + 839808 * s := by
      rw [T_odd (by omega)]; omega
    have h5 : T (556253 + 839808 * s) = 834380 + 1259712 * s := by
      rw [T_odd (by omega)]; omega
    have h6 : T (834380 + 1259712 * s) = 417190 + 629856 * s := by
      rw [T_even (by omega)]; omega
    have h7 : T (417190 + 629856 * s) = 208595 + 314928 * s := by
      rw [T_even (by omega)]; omega
    have h8 : T (208595 + 314928 * s) = 312893 + 472392 * s := by
      rw [T_odd (by omega)]; omega
    have h9 : T (312893 + 472392 * s) = 469340 + 708588 * s := by
      rw [T_odd (by omega)]; omega
    have h10 : T (469340 + 708588 * s) = 234670 + 354294 * s := by
      rw [T_even (by omega)]; omega
    have h11 : T (234670 + 354294 * s) = 117335 + 177147 * s := by
      rw [T_even (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]
    rfl
  · show T^[ 12] (2 + 729 * (2713 + 4096 * s)) = 117335 + 177147 * s
    have hstart : (2 + 729 * (2713 + 4096 * s)) = 1977779 + 2985984 * s := by ring
    rw [hstart]
    have h0 : T (1977779 + 2985984 * s) = 2966669 + 4478976 * s := by
      rw [T_odd (by omega)]; omega
    have h1 : T (2966669 + 4478976 * s) = 4450004 + 6718464 * s := by
      rw [T_odd (by omega)]; omega
    have h2 : T (4450004 + 6718464 * s) = 2225002 + 3359232 * s := by
      rw [T_even (by omega)]; omega
    have h3 : T (2225002 + 3359232 * s) = 1112501 + 1679616 * s := by
      rw [T_even (by omega)]; omega
    have h4 : T (1112501 + 1679616 * s) = 1668752 + 2519424 * s := by
      rw [T_odd (by omega)]; omega
    have h5 : T (1668752 + 2519424 * s) = 834376 + 1259712 * s := by
      rw [T_even (by omega)]; omega
    have h6 : T (834376 + 1259712 * s) = 417188 + 629856 * s := by
      rw [T_even (by omega)]; omega
    have h7 : T (417188 + 629856 * s) = 208594 + 314928 * s := by
      rw [T_even (by omega)]; omega
    have h8 : T (208594 + 314928 * s) = 104297 + 157464 * s := by
      rw [T_even (by omega)]; omega
    have h9 : T (104297 + 157464 * s) = 156446 + 236196 * s := by
      rw [T_odd (by omega)]; omega
    have h10 : T (156446 + 236196 * s) = 78223 + 118098 * s := by
      rw [T_even (by omega)]; omega
    have h11 : T (78223 + 118098 * s) = 117335 + 177147 * s := by
      rw [T_odd (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]
    rfl

/-- Merger class `u = 2754 mod 4096`, meeting at clock 12. -/
theorem merger6_u2754 (s : ℕ) :
    T^[ 12] (1 + 243 * (2754 + 4096 * s)) = 119108 + 177147 * s ∧
    T^[ 12] (2 + 729 * (2754 + 4096 * s)) = 119108 + 177147 * s := by
  constructor
  · show T^[ 12] (1 + 243 * (2754 + 4096 * s)) = 119108 + 177147 * s
    have hstart : (1 + 243 * (2754 + 4096 * s)) = 669223 + 995328 * s := by ring
    rw [hstart]
    have h0 : T (669223 + 995328 * s) = 1003835 + 1492992 * s := by
      rw [T_odd (by omega)]; omega
    have h1 : T (1003835 + 1492992 * s) = 1505753 + 2239488 * s := by
      rw [T_odd (by omega)]; omega
    have h2 : T (1505753 + 2239488 * s) = 2258630 + 3359232 * s := by
      rw [T_odd (by omega)]; omega
    have h3 : T (2258630 + 3359232 * s) = 1129315 + 1679616 * s := by
      rw [T_even (by omega)]; omega
    have h4 : T (1129315 + 1679616 * s) = 1693973 + 2519424 * s := by
      rw [T_odd (by omega)]; omega
    have h5 : T (1693973 + 2519424 * s) = 2540960 + 3779136 * s := by
      rw [T_odd (by omega)]; omega
    have h6 : T (2540960 + 3779136 * s) = 1270480 + 1889568 * s := by
      rw [T_even (by omega)]; omega
    have h7 : T (1270480 + 1889568 * s) = 635240 + 944784 * s := by
      rw [T_even (by omega)]; omega
    have h8 : T (635240 + 944784 * s) = 317620 + 472392 * s := by
      rw [T_even (by omega)]; omega
    have h9 : T (317620 + 472392 * s) = 158810 + 236196 * s := by
      rw [T_even (by omega)]; omega
    have h10 : T (158810 + 236196 * s) = 79405 + 118098 * s := by
      rw [T_even (by omega)]; omega
    have h11 : T (79405 + 118098 * s) = 119108 + 177147 * s := by
      rw [T_odd (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]
    rfl
  · show T^[ 12] (2 + 729 * (2754 + 4096 * s)) = 119108 + 177147 * s
    have hstart : (2 + 729 * (2754 + 4096 * s)) = 2007668 + 2985984 * s := by ring
    rw [hstart]
    have h0 : T (2007668 + 2985984 * s) = 1003834 + 1492992 * s := by
      rw [T_even (by omega)]; omega
    have h1 : T (1003834 + 1492992 * s) = 501917 + 746496 * s := by
      rw [T_even (by omega)]; omega
    have h2 : T (501917 + 746496 * s) = 752876 + 1119744 * s := by
      rw [T_odd (by omega)]; omega
    have h3 : T (752876 + 1119744 * s) = 376438 + 559872 * s := by
      rw [T_even (by omega)]; omega
    have h4 : T (376438 + 559872 * s) = 188219 + 279936 * s := by
      rw [T_even (by omega)]; omega
    have h5 : T (188219 + 279936 * s) = 282329 + 419904 * s := by
      rw [T_odd (by omega)]; omega
    have h6 : T (282329 + 419904 * s) = 423494 + 629856 * s := by
      rw [T_odd (by omega)]; omega
    have h7 : T (423494 + 629856 * s) = 211747 + 314928 * s := by
      rw [T_even (by omega)]; omega
    have h8 : T (211747 + 314928 * s) = 317621 + 472392 * s := by
      rw [T_odd (by omega)]; omega
    have h9 : T (317621 + 472392 * s) = 476432 + 708588 * s := by
      rw [T_odd (by omega)]; omega
    have h10 : T (476432 + 708588 * s) = 238216 + 354294 * s := by
      rw [T_even (by omega)]; omega
    have h11 : T (238216 + 354294 * s) = 119108 + 177147 * s := by
      rw [T_even (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]
    rfl

/-- Merger class `u = 2855 mod 4096`, meeting at clock 12. -/
theorem merger6_u2855 (s : ℕ) :
    T^[ 12] (1 + 243 * (2855 + 4096 * s)) = 41159 + 59049 * s ∧
    T^[ 12] (2 + 729 * (2855 + 4096 * s)) = 41159 + 59049 * s := by
  constructor
  · show T^[ 12] (1 + 243 * (2855 + 4096 * s)) = 41159 + 59049 * s
    have hstart : (1 + 243 * (2855 + 4096 * s)) = 693766 + 995328 * s := by ring
    rw [hstart]
    have h0 : T (693766 + 995328 * s) = 346883 + 497664 * s := by
      rw [T_even (by omega)]; omega
    have h1 : T (346883 + 497664 * s) = 520325 + 746496 * s := by
      rw [T_odd (by omega)]; omega
    have h2 : T (520325 + 746496 * s) = 780488 + 1119744 * s := by
      rw [T_odd (by omega)]; omega
    have h3 : T (780488 + 1119744 * s) = 390244 + 559872 * s := by
      rw [T_even (by omega)]; omega
    have h4 : T (390244 + 559872 * s) = 195122 + 279936 * s := by
      rw [T_even (by omega)]; omega
    have h5 : T (195122 + 279936 * s) = 97561 + 139968 * s := by
      rw [T_even (by omega)]; omega
    have h6 : T (97561 + 139968 * s) = 146342 + 209952 * s := by
      rw [T_odd (by omega)]; omega
    have h7 : T (146342 + 209952 * s) = 73171 + 104976 * s := by
      rw [T_even (by omega)]; omega
    have h8 : T (73171 + 104976 * s) = 109757 + 157464 * s := by
      rw [T_odd (by omega)]; omega
    have h9 : T (109757 + 157464 * s) = 164636 + 236196 * s := by
      rw [T_odd (by omega)]; omega
    have h10 : T (164636 + 236196 * s) = 82318 + 118098 * s := by
      rw [T_even (by omega)]; omega
    have h11 : T (82318 + 118098 * s) = 41159 + 59049 * s := by
      rw [T_even (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]
    rfl
  · show T^[ 12] (2 + 729 * (2855 + 4096 * s)) = 41159 + 59049 * s
    have hstart : (2 + 729 * (2855 + 4096 * s)) = 2081297 + 2985984 * s := by ring
    rw [hstart]
    have h0 : T (2081297 + 2985984 * s) = 3121946 + 4478976 * s := by
      rw [T_odd (by omega)]; omega
    have h1 : T (3121946 + 4478976 * s) = 1560973 + 2239488 * s := by
      rw [T_even (by omega)]; omega
    have h2 : T (1560973 + 2239488 * s) = 2341460 + 3359232 * s := by
      rw [T_odd (by omega)]; omega
    have h3 : T (2341460 + 3359232 * s) = 1170730 + 1679616 * s := by
      rw [T_even (by omega)]; omega
    have h4 : T (1170730 + 1679616 * s) = 585365 + 839808 * s := by
      rw [T_even (by omega)]; omega
    have h5 : T (585365 + 839808 * s) = 878048 + 1259712 * s := by
      rw [T_odd (by omega)]; omega
    have h6 : T (878048 + 1259712 * s) = 439024 + 629856 * s := by
      rw [T_even (by omega)]; omega
    have h7 : T (439024 + 629856 * s) = 219512 + 314928 * s := by
      rw [T_even (by omega)]; omega
    have h8 : T (219512 + 314928 * s) = 109756 + 157464 * s := by
      rw [T_even (by omega)]; omega
    have h9 : T (109756 + 157464 * s) = 54878 + 78732 * s := by
      rw [T_even (by omega)]; omega
    have h10 : T (54878 + 78732 * s) = 27439 + 39366 * s := by
      rw [T_even (by omega)]; omega
    have h11 : T (27439 + 39366 * s) = 41159 + 59049 * s := by
      rw [T_odd (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]
    rfl

/-- Merger class `u = 2954 mod 4096`, meeting at clock 12. -/
theorem merger6_u2954 (s : ℕ) :
    T^[ 12] (1 + 243 * (2954 + 4096 * s)) = 10348337 + 14348907 * s ∧
    T^[ 12] (2 + 729 * (2954 + 4096 * s)) = 10348337 + 14348907 * s := by
  constructor
  · show T^[ 12] (1 + 243 * (2954 + 4096 * s)) = 10348337 + 14348907 * s
    have hstart : (1 + 243 * (2954 + 4096 * s)) = 717823 + 995328 * s := by ring
    rw [hstart]
    have h0 : T (717823 + 995328 * s) = 1076735 + 1492992 * s := by
      rw [T_odd (by omega)]; omega
    have h1 : T (1076735 + 1492992 * s) = 1615103 + 2239488 * s := by
      rw [T_odd (by omega)]; omega
    have h2 : T (1615103 + 2239488 * s) = 2422655 + 3359232 * s := by
      rw [T_odd (by omega)]; omega
    have h3 : T (2422655 + 3359232 * s) = 3633983 + 5038848 * s := by
      rw [T_odd (by omega)]; omega
    have h4 : T (3633983 + 5038848 * s) = 5450975 + 7558272 * s := by
      rw [T_odd (by omega)]; omega
    have h5 : T (5450975 + 7558272 * s) = 8176463 + 11337408 * s := by
      rw [T_odd (by omega)]; omega
    have h6 : T (8176463 + 11337408 * s) = 12264695 + 17006112 * s := by
      rw [T_odd (by omega)]; omega
    have h7 : T (12264695 + 17006112 * s) = 18397043 + 25509168 * s := by
      rw [T_odd (by omega)]; omega
    have h8 : T (18397043 + 25509168 * s) = 27595565 + 38263752 * s := by
      rw [T_odd (by omega)]; omega
    have h9 : T (27595565 + 38263752 * s) = 41393348 + 57395628 * s := by
      rw [T_odd (by omega)]; omega
    have h10 : T (41393348 + 57395628 * s) = 20696674 + 28697814 * s := by
      rw [T_even (by omega)]; omega
    have h11 : T (20696674 + 28697814 * s) = 10348337 + 14348907 * s := by
      rw [T_even (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]
    rfl
  · show T^[ 12] (2 + 729 * (2954 + 4096 * s)) = 10348337 + 14348907 * s
    have hstart : (2 + 729 * (2954 + 4096 * s)) = 2153468 + 2985984 * s := by ring
    rw [hstart]
    have h0 : T (2153468 + 2985984 * s) = 1076734 + 1492992 * s := by
      rw [T_even (by omega)]; omega
    have h1 : T (1076734 + 1492992 * s) = 538367 + 746496 * s := by
      rw [T_even (by omega)]; omega
    have h2 : T (538367 + 746496 * s) = 807551 + 1119744 * s := by
      rw [T_odd (by omega)]; omega
    have h3 : T (807551 + 1119744 * s) = 1211327 + 1679616 * s := by
      rw [T_odd (by omega)]; omega
    have h4 : T (1211327 + 1679616 * s) = 1816991 + 2519424 * s := by
      rw [T_odd (by omega)]; omega
    have h5 : T (1816991 + 2519424 * s) = 2725487 + 3779136 * s := by
      rw [T_odd (by omega)]; omega
    have h6 : T (2725487 + 3779136 * s) = 4088231 + 5668704 * s := by
      rw [T_odd (by omega)]; omega
    have h7 : T (4088231 + 5668704 * s) = 6132347 + 8503056 * s := by
      rw [T_odd (by omega)]; omega
    have h8 : T (6132347 + 8503056 * s) = 9198521 + 12754584 * s := by
      rw [T_odd (by omega)]; omega
    have h9 : T (9198521 + 12754584 * s) = 13797782 + 19131876 * s := by
      rw [T_odd (by omega)]; omega
    have h10 : T (13797782 + 19131876 * s) = 6898891 + 9565938 * s := by
      rw [T_even (by omega)]; omega
    have h11 : T (6898891 + 9565938 * s) = 10348337 + 14348907 * s := by
      rw [T_odd (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]
    rfl

/-- Merger class `u = 2958 mod 4096`, meeting at clock 12. -/
theorem merger6_u2958 (s : ℕ) :
    T^[ 12] (1 + 243 * (2958 + 4096 * s)) = 42644 + 59049 * s ∧
    T^[ 12] (2 + 729 * (2958 + 4096 * s)) = 42644 + 59049 * s := by
  constructor
  · show T^[ 12] (1 + 243 * (2958 + 4096 * s)) = 42644 + 59049 * s
    have hstart : (1 + 243 * (2958 + 4096 * s)) = 718795 + 995328 * s := by ring
    rw [hstart]
    have h0 : T (718795 + 995328 * s) = 1078193 + 1492992 * s := by
      rw [T_odd (by omega)]; omega
    have h1 : T (1078193 + 1492992 * s) = 1617290 + 2239488 * s := by
      rw [T_odd (by omega)]; omega
    have h2 : T (1617290 + 2239488 * s) = 808645 + 1119744 * s := by
      rw [T_even (by omega)]; omega
    have h3 : T (808645 + 1119744 * s) = 1212968 + 1679616 * s := by
      rw [T_odd (by omega)]; omega
    have h4 : T (1212968 + 1679616 * s) = 606484 + 839808 * s := by
      rw [T_even (by omega)]; omega
    have h5 : T (606484 + 839808 * s) = 303242 + 419904 * s := by
      rw [T_even (by omega)]; omega
    have h6 : T (303242 + 419904 * s) = 151621 + 209952 * s := by
      rw [T_even (by omega)]; omega
    have h7 : T (151621 + 209952 * s) = 227432 + 314928 * s := by
      rw [T_odd (by omega)]; omega
    have h8 : T (227432 + 314928 * s) = 113716 + 157464 * s := by
      rw [T_even (by omega)]; omega
    have h9 : T (113716 + 157464 * s) = 56858 + 78732 * s := by
      rw [T_even (by omega)]; omega
    have h10 : T (56858 + 78732 * s) = 28429 + 39366 * s := by
      rw [T_even (by omega)]; omega
    have h11 : T (28429 + 39366 * s) = 42644 + 59049 * s := by
      rw [T_odd (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]
    rfl
  · show T^[ 12] (2 + 729 * (2958 + 4096 * s)) = 42644 + 59049 * s
    have hstart : (2 + 729 * (2958 + 4096 * s)) = 2156384 + 2985984 * s := by ring
    rw [hstart]
    have h0 : T (2156384 + 2985984 * s) = 1078192 + 1492992 * s := by
      rw [T_even (by omega)]; omega
    have h1 : T (1078192 + 1492992 * s) = 539096 + 746496 * s := by
      rw [T_even (by omega)]; omega
    have h2 : T (539096 + 746496 * s) = 269548 + 373248 * s := by
      rw [T_even (by omega)]; omega
    have h3 : T (269548 + 373248 * s) = 134774 + 186624 * s := by
      rw [T_even (by omega)]; omega
    have h4 : T (134774 + 186624 * s) = 67387 + 93312 * s := by
      rw [T_even (by omega)]; omega
    have h5 : T (67387 + 93312 * s) = 101081 + 139968 * s := by
      rw [T_odd (by omega)]; omega
    have h6 : T (101081 + 139968 * s) = 151622 + 209952 * s := by
      rw [T_odd (by omega)]; omega
    have h7 : T (151622 + 209952 * s) = 75811 + 104976 * s := by
      rw [T_even (by omega)]; omega
    have h8 : T (75811 + 104976 * s) = 113717 + 157464 * s := by
      rw [T_odd (by omega)]; omega
    have h9 : T (113717 + 157464 * s) = 170576 + 236196 * s := by
      rw [T_odd (by omega)]; omega
    have h10 : T (170576 + 236196 * s) = 85288 + 118098 * s := by
      rw [T_even (by omega)]; omega
    have h11 : T (85288 + 118098 * s) = 42644 + 59049 * s := by
      rw [T_even (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]
    rfl

/-- Merger class `u = 3042 mod 4096`, meeting at clock 12. -/
theorem merger6_u3042 (s : ℕ) :
    T^[ 12] (1 + 243 * (3042 + 4096 * s)) = 131564 + 177147 * s ∧
    T^[ 12] (2 + 729 * (3042 + 4096 * s)) = 131564 + 177147 * s := by
  constructor
  · show T^[ 12] (1 + 243 * (3042 + 4096 * s)) = 131564 + 177147 * s
    have hstart : (1 + 243 * (3042 + 4096 * s)) = 739207 + 995328 * s := by ring
    rw [hstart]
    have h0 : T (739207 + 995328 * s) = 1108811 + 1492992 * s := by
      rw [T_odd (by omega)]; omega
    have h1 : T (1108811 + 1492992 * s) = 1663217 + 2239488 * s := by
      rw [T_odd (by omega)]; omega
    have h2 : T (1663217 + 2239488 * s) = 2494826 + 3359232 * s := by
      rw [T_odd (by omega)]; omega
    have h3 : T (2494826 + 3359232 * s) = 1247413 + 1679616 * s := by
      rw [T_even (by omega)]; omega
    have h4 : T (1247413 + 1679616 * s) = 1871120 + 2519424 * s := by
      rw [T_odd (by omega)]; omega
    have h5 : T (1871120 + 2519424 * s) = 935560 + 1259712 * s := by
      rw [T_even (by omega)]; omega
    have h6 : T (935560 + 1259712 * s) = 467780 + 629856 * s := by
      rw [T_even (by omega)]; omega
    have h7 : T (467780 + 629856 * s) = 233890 + 314928 * s := by
      rw [T_even (by omega)]; omega
    have h8 : T (233890 + 314928 * s) = 116945 + 157464 * s := by
      rw [T_even (by omega)]; omega
    have h9 : T (116945 + 157464 * s) = 175418 + 236196 * s := by
      rw [T_odd (by omega)]; omega
    have h10 : T (175418 + 236196 * s) = 87709 + 118098 * s := by
      rw [T_even (by omega)]; omega
    have h11 : T (87709 + 118098 * s) = 131564 + 177147 * s := by
      rw [T_odd (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]
    rfl
  · show T^[ 12] (2 + 729 * (3042 + 4096 * s)) = 131564 + 177147 * s
    have hstart : (2 + 729 * (3042 + 4096 * s)) = 2217620 + 2985984 * s := by ring
    rw [hstart]
    have h0 : T (2217620 + 2985984 * s) = 1108810 + 1492992 * s := by
      rw [T_even (by omega)]; omega
    have h1 : T (1108810 + 1492992 * s) = 554405 + 746496 * s := by
      rw [T_even (by omega)]; omega
    have h2 : T (554405 + 746496 * s) = 831608 + 1119744 * s := by
      rw [T_odd (by omega)]; omega
    have h3 : T (831608 + 1119744 * s) = 415804 + 559872 * s := by
      rw [T_even (by omega)]; omega
    have h4 : T (415804 + 559872 * s) = 207902 + 279936 * s := by
      rw [T_even (by omega)]; omega
    have h5 : T (207902 + 279936 * s) = 103951 + 139968 * s := by
      rw [T_even (by omega)]; omega
    have h6 : T (103951 + 139968 * s) = 155927 + 209952 * s := by
      rw [T_odd (by omega)]; omega
    have h7 : T (155927 + 209952 * s) = 233891 + 314928 * s := by
      rw [T_odd (by omega)]; omega
    have h8 : T (233891 + 314928 * s) = 350837 + 472392 * s := by
      rw [T_odd (by omega)]; omega
    have h9 : T (350837 + 472392 * s) = 526256 + 708588 * s := by
      rw [T_odd (by omega)]; omega
    have h10 : T (526256 + 708588 * s) = 263128 + 354294 * s := by
      rw [T_even (by omega)]; omega
    have h11 : T (263128 + 354294 * s) = 131564 + 177147 * s := by
      rw [T_even (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]
    rfl

/-- Merger class `u = 3076 mod 4096`, meeting at clock 12. -/
theorem merger6_u3076 (s : ℕ) :
    T^[ 12] (1 + 243 * (3076 + 4096 * s)) = 44345 + 59049 * s ∧
    T^[ 12] (2 + 729 * (3076 + 4096 * s)) = 44345 + 59049 * s := by
  constructor
  · show T^[ 12] (1 + 243 * (3076 + 4096 * s)) = 44345 + 59049 * s
    have hstart : (1 + 243 * (3076 + 4096 * s)) = 747469 + 995328 * s := by ring
    rw [hstart]
    have h0 : T (747469 + 995328 * s) = 1121204 + 1492992 * s := by
      rw [T_odd (by omega)]; omega
    have h1 : T (1121204 + 1492992 * s) = 560602 + 746496 * s := by
      rw [T_even (by omega)]; omega
    have h2 : T (560602 + 746496 * s) = 280301 + 373248 * s := by
      rw [T_even (by omega)]; omega
    have h3 : T (280301 + 373248 * s) = 420452 + 559872 * s := by
      rw [T_odd (by omega)]; omega
    have h4 : T (420452 + 559872 * s) = 210226 + 279936 * s := by
      rw [T_even (by omega)]; omega
    have h5 : T (210226 + 279936 * s) = 105113 + 139968 * s := by
      rw [T_even (by omega)]; omega
    have h6 : T (105113 + 139968 * s) = 157670 + 209952 * s := by
      rw [T_odd (by omega)]; omega
    have h7 : T (157670 + 209952 * s) = 78835 + 104976 * s := by
      rw [T_even (by omega)]; omega
    have h8 : T (78835 + 104976 * s) = 118253 + 157464 * s := by
      rw [T_odd (by omega)]; omega
    have h9 : T (118253 + 157464 * s) = 177380 + 236196 * s := by
      rw [T_odd (by omega)]; omega
    have h10 : T (177380 + 236196 * s) = 88690 + 118098 * s := by
      rw [T_even (by omega)]; omega
    have h11 : T (88690 + 118098 * s) = 44345 + 59049 * s := by
      rw [T_even (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]
    rfl
  · show T^[ 12] (2 + 729 * (3076 + 4096 * s)) = 44345 + 59049 * s
    have hstart : (2 + 729 * (3076 + 4096 * s)) = 2242406 + 2985984 * s := by ring
    rw [hstart]
    have h0 : T (2242406 + 2985984 * s) = 1121203 + 1492992 * s := by
      rw [T_even (by omega)]; omega
    have h1 : T (1121203 + 1492992 * s) = 1681805 + 2239488 * s := by
      rw [T_odd (by omega)]; omega
    have h2 : T (1681805 + 2239488 * s) = 2522708 + 3359232 * s := by
      rw [T_odd (by omega)]; omega
    have h3 : T (2522708 + 3359232 * s) = 1261354 + 1679616 * s := by
      rw [T_even (by omega)]; omega
    have h4 : T (1261354 + 1679616 * s) = 630677 + 839808 * s := by
      rw [T_even (by omega)]; omega
    have h5 : T (630677 + 839808 * s) = 946016 + 1259712 * s := by
      rw [T_odd (by omega)]; omega
    have h6 : T (946016 + 1259712 * s) = 473008 + 629856 * s := by
      rw [T_even (by omega)]; omega
    have h7 : T (473008 + 629856 * s) = 236504 + 314928 * s := by
      rw [T_even (by omega)]; omega
    have h8 : T (236504 + 314928 * s) = 118252 + 157464 * s := by
      rw [T_even (by omega)]; omega
    have h9 : T (118252 + 157464 * s) = 59126 + 78732 * s := by
      rw [T_even (by omega)]; omega
    have h10 : T (59126 + 78732 * s) = 29563 + 39366 * s := by
      rw [T_even (by omega)]; omega
    have h11 : T (29563 + 39366 * s) = 44345 + 59049 * s := by
      rw [T_odd (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]
    rfl

/-- Merger class `u = 3145 mod 4096`, meeting at clock 12. -/
theorem merger6_u3145 (s : ℕ) :
    T^[ 12] (1 + 243 * (3145 + 4096 * s)) = 136019 + 177147 * s ∧
    T^[ 12] (2 + 729 * (3145 + 4096 * s)) = 136019 + 177147 * s := by
  constructor
  · show T^[ 12] (1 + 243 * (3145 + 4096 * s)) = 136019 + 177147 * s
    have hstart : (1 + 243 * (3145 + 4096 * s)) = 764236 + 995328 * s := by ring
    rw [hstart]
    have h0 : T (764236 + 995328 * s) = 382118 + 497664 * s := by
      rw [T_even (by omega)]; omega
    have h1 : T (382118 + 497664 * s) = 191059 + 248832 * s := by
      rw [T_even (by omega)]; omega
    have h2 : T (191059 + 248832 * s) = 286589 + 373248 * s := by
      rw [T_odd (by omega)]; omega
    have h3 : T (286589 + 373248 * s) = 429884 + 559872 * s := by
      rw [T_odd (by omega)]; omega
    have h4 : T (429884 + 559872 * s) = 214942 + 279936 * s := by
      rw [T_even (by omega)]; omega
    have h5 : T (214942 + 279936 * s) = 107471 + 139968 * s := by
      rw [T_even (by omega)]; omega
    have h6 : T (107471 + 139968 * s) = 161207 + 209952 * s := by
      rw [T_odd (by omega)]; omega
    have h7 : T (161207 + 209952 * s) = 241811 + 314928 * s := by
      rw [T_odd (by omega)]; omega
    have h8 : T (241811 + 314928 * s) = 362717 + 472392 * s := by
      rw [T_odd (by omega)]; omega
    have h9 : T (362717 + 472392 * s) = 544076 + 708588 * s := by
      rw [T_odd (by omega)]; omega
    have h10 : T (544076 + 708588 * s) = 272038 + 354294 * s := by
      rw [T_even (by omega)]; omega
    have h11 : T (272038 + 354294 * s) = 136019 + 177147 * s := by
      rw [T_even (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]
    rfl
  · show T^[ 12] (2 + 729 * (3145 + 4096 * s)) = 136019 + 177147 * s
    have hstart : (2 + 729 * (3145 + 4096 * s)) = 2292707 + 2985984 * s := by ring
    rw [hstart]
    have h0 : T (2292707 + 2985984 * s) = 3439061 + 4478976 * s := by
      rw [T_odd (by omega)]; omega
    have h1 : T (3439061 + 4478976 * s) = 5158592 + 6718464 * s := by
      rw [T_odd (by omega)]; omega
    have h2 : T (5158592 + 6718464 * s) = 2579296 + 3359232 * s := by
      rw [T_even (by omega)]; omega
    have h3 : T (2579296 + 3359232 * s) = 1289648 + 1679616 * s := by
      rw [T_even (by omega)]; omega
    have h4 : T (1289648 + 1679616 * s) = 644824 + 839808 * s := by
      rw [T_even (by omega)]; omega
    have h5 : T (644824 + 839808 * s) = 322412 + 419904 * s := by
      rw [T_even (by omega)]; omega
    have h6 : T (322412 + 419904 * s) = 161206 + 209952 * s := by
      rw [T_even (by omega)]; omega
    have h7 : T (161206 + 209952 * s) = 80603 + 104976 * s := by
      rw [T_even (by omega)]; omega
    have h8 : T (80603 + 104976 * s) = 120905 + 157464 * s := by
      rw [T_odd (by omega)]; omega
    have h9 : T (120905 + 157464 * s) = 181358 + 236196 * s := by
      rw [T_odd (by omega)]; omega
    have h10 : T (181358 + 236196 * s) = 90679 + 118098 * s := by
      rw [T_even (by omega)]; omega
    have h11 : T (90679 + 118098 * s) = 136019 + 177147 * s := by
      rw [T_odd (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]
    rfl

/-- Merger class `u = 3376 mod 4096`, meeting at clock 12. -/
theorem merger6_u3376 (s : ℕ) :
    T^[ 12] (1 + 243 * (3376 + 4096 * s)) = 146009 + 177147 * s ∧
    T^[ 12] (2 + 729 * (3376 + 4096 * s)) = 146009 + 177147 * s := by
  constructor
  · show T^[ 12] (1 + 243 * (3376 + 4096 * s)) = 146009 + 177147 * s
    have hstart : (1 + 243 * (3376 + 4096 * s)) = 820369 + 995328 * s := by ring
    rw [hstart]
    have h0 : T (820369 + 995328 * s) = 1230554 + 1492992 * s := by
      rw [T_odd (by omega)]; omega
    have h1 : T (1230554 + 1492992 * s) = 615277 + 746496 * s := by
      rw [T_even (by omega)]; omega
    have h2 : T (615277 + 746496 * s) = 922916 + 1119744 * s := by
      rw [T_odd (by omega)]; omega
    have h3 : T (922916 + 1119744 * s) = 461458 + 559872 * s := by
      rw [T_even (by omega)]; omega
    have h4 : T (461458 + 559872 * s) = 230729 + 279936 * s := by
      rw [T_even (by omega)]; omega
    have h5 : T (230729 + 279936 * s) = 346094 + 419904 * s := by
      rw [T_odd (by omega)]; omega
    have h6 : T (346094 + 419904 * s) = 173047 + 209952 * s := by
      rw [T_even (by omega)]; omega
    have h7 : T (173047 + 209952 * s) = 259571 + 314928 * s := by
      rw [T_odd (by omega)]; omega
    have h8 : T (259571 + 314928 * s) = 389357 + 472392 * s := by
      rw [T_odd (by omega)]; omega
    have h9 : T (389357 + 472392 * s) = 584036 + 708588 * s := by
      rw [T_odd (by omega)]; omega
    have h10 : T (584036 + 708588 * s) = 292018 + 354294 * s := by
      rw [T_even (by omega)]; omega
    have h11 : T (292018 + 354294 * s) = 146009 + 177147 * s := by
      rw [T_even (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]
    rfl
  · show T^[ 12] (2 + 729 * (3376 + 4096 * s)) = 146009 + 177147 * s
    have hstart : (2 + 729 * (3376 + 4096 * s)) = 2461106 + 2985984 * s := by ring
    rw [hstart]
    have h0 : T (2461106 + 2985984 * s) = 1230553 + 1492992 * s := by
      rw [T_even (by omega)]; omega
    have h1 : T (1230553 + 1492992 * s) = 1845830 + 2239488 * s := by
      rw [T_odd (by omega)]; omega
    have h2 : T (1845830 + 2239488 * s) = 922915 + 1119744 * s := by
      rw [T_even (by omega)]; omega
    have h3 : T (922915 + 1119744 * s) = 1384373 + 1679616 * s := by
      rw [T_odd (by omega)]; omega
    have h4 : T (1384373 + 1679616 * s) = 2076560 + 2519424 * s := by
      rw [T_odd (by omega)]; omega
    have h5 : T (2076560 + 2519424 * s) = 1038280 + 1259712 * s := by
      rw [T_even (by omega)]; omega
    have h6 : T (1038280 + 1259712 * s) = 519140 + 629856 * s := by
      rw [T_even (by omega)]; omega
    have h7 : T (519140 + 629856 * s) = 259570 + 314928 * s := by
      rw [T_even (by omega)]; omega
    have h8 : T (259570 + 314928 * s) = 129785 + 157464 * s := by
      rw [T_even (by omega)]; omega
    have h9 : T (129785 + 157464 * s) = 194678 + 236196 * s := by
      rw [T_odd (by omega)]; omega
    have h10 : T (194678 + 236196 * s) = 97339 + 118098 * s := by
      rw [T_even (by omega)]; omega
    have h11 : T (97339 + 118098 * s) = 146009 + 177147 * s := by
      rw [T_odd (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]
    rfl

/-- Merger class `u = 3499 mod 4096`, meeting at clock 12. -/
theorem merger6_u3499 (s : ℕ) :
    T^[ 12] (1 + 243 * (3499 + 4096 * s)) = 1361954 + 1594323 * s ∧
    T^[ 12] (2 + 729 * (3499 + 4096 * s)) = 1361954 + 1594323 * s := by
  constructor
  · show T^[ 12] (1 + 243 * (3499 + 4096 * s)) = 1361954 + 1594323 * s
    have hstart : (1 + 243 * (3499 + 4096 * s)) = 850258 + 995328 * s := by ring
    rw [hstart]
    have h0 : T (850258 + 995328 * s) = 425129 + 497664 * s := by
      rw [T_even (by omega)]; omega
    have h1 : T (425129 + 497664 * s) = 637694 + 746496 * s := by
      rw [T_odd (by omega)]; omega
    have h2 : T (637694 + 746496 * s) = 318847 + 373248 * s := by
      rw [T_even (by omega)]; omega
    have h3 : T (318847 + 373248 * s) = 478271 + 559872 * s := by
      rw [T_odd (by omega)]; omega
    have h4 : T (478271 + 559872 * s) = 717407 + 839808 * s := by
      rw [T_odd (by omega)]; omega
    have h5 : T (717407 + 839808 * s) = 1076111 + 1259712 * s := by
      rw [T_odd (by omega)]; omega
    have h6 : T (1076111 + 1259712 * s) = 1614167 + 1889568 * s := by
      rw [T_odd (by omega)]; omega
    have h7 : T (1614167 + 1889568 * s) = 2421251 + 2834352 * s := by
      rw [T_odd (by omega)]; omega
    have h8 : T (2421251 + 2834352 * s) = 3631877 + 4251528 * s := by
      rw [T_odd (by omega)]; omega
    have h9 : T (3631877 + 4251528 * s) = 5447816 + 6377292 * s := by
      rw [T_odd (by omega)]; omega
    have h10 : T (5447816 + 6377292 * s) = 2723908 + 3188646 * s := by
      rw [T_even (by omega)]; omega
    have h11 : T (2723908 + 3188646 * s) = 1361954 + 1594323 * s := by
      rw [T_even (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]
    rfl
  · show T^[ 12] (2 + 729 * (3499 + 4096 * s)) = 1361954 + 1594323 * s
    have hstart : (2 + 729 * (3499 + 4096 * s)) = 2550773 + 2985984 * s := by ring
    rw [hstart]
    have h0 : T (2550773 + 2985984 * s) = 3826160 + 4478976 * s := by
      rw [T_odd (by omega)]; omega
    have h1 : T (3826160 + 4478976 * s) = 1913080 + 2239488 * s := by
      rw [T_even (by omega)]; omega
    have h2 : T (1913080 + 2239488 * s) = 956540 + 1119744 * s := by
      rw [T_even (by omega)]; omega
    have h3 : T (956540 + 1119744 * s) = 478270 + 559872 * s := by
      rw [T_even (by omega)]; omega
    have h4 : T (478270 + 559872 * s) = 239135 + 279936 * s := by
      rw [T_even (by omega)]; omega
    have h5 : T (239135 + 279936 * s) = 358703 + 419904 * s := by
      rw [T_odd (by omega)]; omega
    have h6 : T (358703 + 419904 * s) = 538055 + 629856 * s := by
      rw [T_odd (by omega)]; omega
    have h7 : T (538055 + 629856 * s) = 807083 + 944784 * s := by
      rw [T_odd (by omega)]; omega
    have h8 : T (807083 + 944784 * s) = 1210625 + 1417176 * s := by
      rw [T_odd (by omega)]; omega
    have h9 : T (1210625 + 1417176 * s) = 1815938 + 2125764 * s := by
      rw [T_odd (by omega)]; omega
    have h10 : T (1815938 + 2125764 * s) = 907969 + 1062882 * s := by
      rw [T_even (by omega)]; omega
    have h11 : T (907969 + 1062882 * s) = 1361954 + 1594323 * s := by
      rw [T_odd (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]
    rfl

/-- Merger class `u = 3587 mod 4096`, meeting at clock 12. -/
theorem merger6_u3587 (s : ℕ) :
    T^[ 12] (1 + 243 * (3587 + 4096 * s)) = 155135 + 177147 * s ∧
    T^[ 12] (2 + 729 * (3587 + 4096 * s)) = 155135 + 177147 * s := by
  constructor
  · show T^[ 12] (1 + 243 * (3587 + 4096 * s)) = 155135 + 177147 * s
    have hstart : (1 + 243 * (3587 + 4096 * s)) = 871642 + 995328 * s := by ring
    rw [hstart]
    have h0 : T (871642 + 995328 * s) = 435821 + 497664 * s := by
      rw [T_even (by omega)]; omega
    have h1 : T (435821 + 497664 * s) = 653732 + 746496 * s := by
      rw [T_odd (by omega)]; omega
    have h2 : T (653732 + 746496 * s) = 326866 + 373248 * s := by
      rw [T_even (by omega)]; omega
    have h3 : T (326866 + 373248 * s) = 163433 + 186624 * s := by
      rw [T_even (by omega)]; omega
    have h4 : T (163433 + 186624 * s) = 245150 + 279936 * s := by
      rw [T_odd (by omega)]; omega
    have h5 : T (245150 + 279936 * s) = 122575 + 139968 * s := by
      rw [T_even (by omega)]; omega
    have h6 : T (122575 + 139968 * s) = 183863 + 209952 * s := by
      rw [T_odd (by omega)]; omega
    have h7 : T (183863 + 209952 * s) = 275795 + 314928 * s := by
      rw [T_odd (by omega)]; omega
    have h8 : T (275795 + 314928 * s) = 413693 + 472392 * s := by
      rw [T_odd (by omega)]; omega
    have h9 : T (413693 + 472392 * s) = 620540 + 708588 * s := by
      rw [T_odd (by omega)]; omega
    have h10 : T (620540 + 708588 * s) = 310270 + 354294 * s := by
      rw [T_even (by omega)]; omega
    have h11 : T (310270 + 354294 * s) = 155135 + 177147 * s := by
      rw [T_even (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]
    rfl
  · show T^[ 12] (2 + 729 * (3587 + 4096 * s)) = 155135 + 177147 * s
    have hstart : (2 + 729 * (3587 + 4096 * s)) = 2614925 + 2985984 * s := by ring
    rw [hstart]
    have h0 : T (2614925 + 2985984 * s) = 3922388 + 4478976 * s := by
      rw [T_odd (by omega)]; omega
    have h1 : T (3922388 + 4478976 * s) = 1961194 + 2239488 * s := by
      rw [T_even (by omega)]; omega
    have h2 : T (1961194 + 2239488 * s) = 980597 + 1119744 * s := by
      rw [T_even (by omega)]; omega
    have h3 : T (980597 + 1119744 * s) = 1470896 + 1679616 * s := by
      rw [T_odd (by omega)]; omega
    have h4 : T (1470896 + 1679616 * s) = 735448 + 839808 * s := by
      rw [T_even (by omega)]; omega
    have h5 : T (735448 + 839808 * s) = 367724 + 419904 * s := by
      rw [T_even (by omega)]; omega
    have h6 : T (367724 + 419904 * s) = 183862 + 209952 * s := by
      rw [T_even (by omega)]; omega
    have h7 : T (183862 + 209952 * s) = 91931 + 104976 * s := by
      rw [T_even (by omega)]; omega
    have h8 : T (91931 + 104976 * s) = 137897 + 157464 * s := by
      rw [T_odd (by omega)]; omega
    have h9 : T (137897 + 157464 * s) = 206846 + 236196 * s := by
      rw [T_odd (by omega)]; omega
    have h10 : T (206846 + 236196 * s) = 103423 + 118098 * s := by
      rw [T_even (by omega)]; omega
    have h11 : T (103423 + 118098 * s) = 155135 + 177147 * s := by
      rw [T_odd (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]
    rfl

/-- Merger class `u = 3739 mod 4096`, meeting at clock 12. -/
theorem merger6_u3739 (s : ℕ) :
    T^[ 12] (1 + 243 * (3739 + 4096 * s)) = 53903 + 59049 * s ∧
    T^[ 12] (2 + 729 * (3739 + 4096 * s)) = 53903 + 59049 * s := by
  constructor
  · show T^[ 12] (1 + 243 * (3739 + 4096 * s)) = 53903 + 59049 * s
    have hstart : (1 + 243 * (3739 + 4096 * s)) = 908578 + 995328 * s := by ring
    rw [hstart]
    have h0 : T (908578 + 995328 * s) = 454289 + 497664 * s := by
      rw [T_even (by omega)]; omega
    have h1 : T (454289 + 497664 * s) = 681434 + 746496 * s := by
      rw [T_odd (by omega)]; omega
    have h2 : T (681434 + 746496 * s) = 340717 + 373248 * s := by
      rw [T_even (by omega)]; omega
    have h3 : T (340717 + 373248 * s) = 511076 + 559872 * s := by
      rw [T_odd (by omega)]; omega
    have h4 : T (511076 + 559872 * s) = 255538 + 279936 * s := by
      rw [T_even (by omega)]; omega
    have h5 : T (255538 + 279936 * s) = 127769 + 139968 * s := by
      rw [T_even (by omega)]; omega
    have h6 : T (127769 + 139968 * s) = 191654 + 209952 * s := by
      rw [T_odd (by omega)]; omega
    have h7 : T (191654 + 209952 * s) = 95827 + 104976 * s := by
      rw [T_even (by omega)]; omega
    have h8 : T (95827 + 104976 * s) = 143741 + 157464 * s := by
      rw [T_odd (by omega)]; omega
    have h9 : T (143741 + 157464 * s) = 215612 + 236196 * s := by
      rw [T_odd (by omega)]; omega
    have h10 : T (215612 + 236196 * s) = 107806 + 118098 * s := by
      rw [T_even (by omega)]; omega
    have h11 : T (107806 + 118098 * s) = 53903 + 59049 * s := by
      rw [T_even (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]
    rfl
  · show T^[ 12] (2 + 729 * (3739 + 4096 * s)) = 53903 + 59049 * s
    have hstart : (2 + 729 * (3739 + 4096 * s)) = 2725733 + 2985984 * s := by ring
    rw [hstart]
    have h0 : T (2725733 + 2985984 * s) = 4088600 + 4478976 * s := by
      rw [T_odd (by omega)]; omega
    have h1 : T (4088600 + 4478976 * s) = 2044300 + 2239488 * s := by
      rw [T_even (by omega)]; omega
    have h2 : T (2044300 + 2239488 * s) = 1022150 + 1119744 * s := by
      rw [T_even (by omega)]; omega
    have h3 : T (1022150 + 1119744 * s) = 511075 + 559872 * s := by
      rw [T_even (by omega)]; omega
    have h4 : T (511075 + 559872 * s) = 766613 + 839808 * s := by
      rw [T_odd (by omega)]; omega
    have h5 : T (766613 + 839808 * s) = 1149920 + 1259712 * s := by
      rw [T_odd (by omega)]; omega
    have h6 : T (1149920 + 1259712 * s) = 574960 + 629856 * s := by
      rw [T_even (by omega)]; omega
    have h7 : T (574960 + 629856 * s) = 287480 + 314928 * s := by
      rw [T_even (by omega)]; omega
    have h8 : T (287480 + 314928 * s) = 143740 + 157464 * s := by
      rw [T_even (by omega)]; omega
    have h9 : T (143740 + 157464 * s) = 71870 + 78732 * s := by
      rw [T_even (by omega)]; omega
    have h10 : T (71870 + 78732 * s) = 35935 + 39366 * s := by
      rw [T_even (by omega)]; omega
    have h11 : T (35935 + 39366 * s) = 53903 + 59049 * s := by
      rw [T_odd (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]
    rfl

/-- Merger class `u = 3852 mod 4096`, meeting at clock 12. -/
theorem merger6_u3852 (s : ℕ) :
    T^[ 12] (1 + 243 * (3852 + 4096 * s)) = 55532 + 59049 * s ∧
    T^[ 12] (2 + 729 * (3852 + 4096 * s)) = 55532 + 59049 * s := by
  constructor
  · show T^[ 12] (1 + 243 * (3852 + 4096 * s)) = 55532 + 59049 * s
    have hstart : (1 + 243 * (3852 + 4096 * s)) = 936037 + 995328 * s := by ring
    rw [hstart]
    have h0 : T (936037 + 995328 * s) = 1404056 + 1492992 * s := by
      rw [T_odd (by omega)]; omega
    have h1 : T (1404056 + 1492992 * s) = 702028 + 746496 * s := by
      rw [T_even (by omega)]; omega
    have h2 : T (702028 + 746496 * s) = 351014 + 373248 * s := by
      rw [T_even (by omega)]; omega
    have h3 : T (351014 + 373248 * s) = 175507 + 186624 * s := by
      rw [T_even (by omega)]; omega
    have h4 : T (175507 + 186624 * s) = 263261 + 279936 * s := by
      rw [T_odd (by omega)]; omega
    have h5 : T (263261 + 279936 * s) = 394892 + 419904 * s := by
      rw [T_odd (by omega)]; omega
    have h6 : T (394892 + 419904 * s) = 197446 + 209952 * s := by
      rw [T_even (by omega)]; omega
    have h7 : T (197446 + 209952 * s) = 98723 + 104976 * s := by
      rw [T_even (by omega)]; omega
    have h8 : T (98723 + 104976 * s) = 148085 + 157464 * s := by
      rw [T_odd (by omega)]; omega
    have h9 : T (148085 + 157464 * s) = 222128 + 236196 * s := by
      rw [T_odd (by omega)]; omega
    have h10 : T (222128 + 236196 * s) = 111064 + 118098 * s := by
      rw [T_even (by omega)]; omega
    have h11 : T (111064 + 118098 * s) = 55532 + 59049 * s := by
      rw [T_even (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]
    rfl
  · show T^[ 12] (2 + 729 * (3852 + 4096 * s)) = 55532 + 59049 * s
    have hstart : (2 + 729 * (3852 + 4096 * s)) = 2808110 + 2985984 * s := by ring
    rw [hstart]
    have h0 : T (2808110 + 2985984 * s) = 1404055 + 1492992 * s := by
      rw [T_even (by omega)]; omega
    have h1 : T (1404055 + 1492992 * s) = 2106083 + 2239488 * s := by
      rw [T_odd (by omega)]; omega
    have h2 : T (2106083 + 2239488 * s) = 3159125 + 3359232 * s := by
      rw [T_odd (by omega)]; omega
    have h3 : T (3159125 + 3359232 * s) = 4738688 + 5038848 * s := by
      rw [T_odd (by omega)]; omega
    have h4 : T (4738688 + 5038848 * s) = 2369344 + 2519424 * s := by
      rw [T_even (by omega)]; omega
    have h5 : T (2369344 + 2519424 * s) = 1184672 + 1259712 * s := by
      rw [T_even (by omega)]; omega
    have h6 : T (1184672 + 1259712 * s) = 592336 + 629856 * s := by
      rw [T_even (by omega)]; omega
    have h7 : T (592336 + 629856 * s) = 296168 + 314928 * s := by
      rw [T_even (by omega)]; omega
    have h8 : T (296168 + 314928 * s) = 148084 + 157464 * s := by
      rw [T_even (by omega)]; omega
    have h9 : T (148084 + 157464 * s) = 74042 + 78732 * s := by
      rw [T_even (by omega)]; omega
    have h10 : T (74042 + 78732 * s) = 37021 + 39366 * s := by
      rw [T_even (by omega)]; omega
    have h11 : T (37021 + 39366 * s) = 55532 + 59049 * s := by
      rw [T_odd (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]
    rfl

/-- Merger class `u = 3887 mod 4096`, meeting at clock 12. -/
theorem merger6_u3887 (s : ℕ) :
    T^[ 12] (1 + 243 * (3887 + 4096 * s)) = 504326 + 531441 * s ∧
    T^[ 12] (2 + 729 * (3887 + 4096 * s)) = 504326 + 531441 * s := by
  constructor
  · show T^[ 12] (1 + 243 * (3887 + 4096 * s)) = 504326 + 531441 * s
    have hstart : (1 + 243 * (3887 + 4096 * s)) = 944542 + 995328 * s := by ring
    rw [hstart]
    have h0 : T (944542 + 995328 * s) = 472271 + 497664 * s := by
      rw [T_even (by omega)]; omega
    have h1 : T (472271 + 497664 * s) = 708407 + 746496 * s := by
      rw [T_odd (by omega)]; omega
    have h2 : T (708407 + 746496 * s) = 1062611 + 1119744 * s := by
      rw [T_odd (by omega)]; omega
    have h3 : T (1062611 + 1119744 * s) = 1593917 + 1679616 * s := by
      rw [T_odd (by omega)]; omega
    have h4 : T (1593917 + 1679616 * s) = 2390876 + 2519424 * s := by
      rw [T_odd (by omega)]; omega
    have h5 : T (2390876 + 2519424 * s) = 1195438 + 1259712 * s := by
      rw [T_even (by omega)]; omega
    have h6 : T (1195438 + 1259712 * s) = 597719 + 629856 * s := by
      rw [T_even (by omega)]; omega
    have h7 : T (597719 + 629856 * s) = 896579 + 944784 * s := by
      rw [T_odd (by omega)]; omega
    have h8 : T (896579 + 944784 * s) = 1344869 + 1417176 * s := by
      rw [T_odd (by omega)]; omega
    have h9 : T (1344869 + 1417176 * s) = 2017304 + 2125764 * s := by
      rw [T_odd (by omega)]; omega
    have h10 : T (2017304 + 2125764 * s) = 1008652 + 1062882 * s := by
      rw [T_even (by omega)]; omega
    have h11 : T (1008652 + 1062882 * s) = 504326 + 531441 * s := by
      rw [T_even (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]
    rfl
  · show T^[ 12] (2 + 729 * (3887 + 4096 * s)) = 504326 + 531441 * s
    have hstart : (2 + 729 * (3887 + 4096 * s)) = 2833625 + 2985984 * s := by ring
    rw [hstart]
    have h0 : T (2833625 + 2985984 * s) = 4250438 + 4478976 * s := by
      rw [T_odd (by omega)]; omega
    have h1 : T (4250438 + 4478976 * s) = 2125219 + 2239488 * s := by
      rw [T_even (by omega)]; omega
    have h2 : T (2125219 + 2239488 * s) = 3187829 + 3359232 * s := by
      rw [T_odd (by omega)]; omega
    have h3 : T (3187829 + 3359232 * s) = 4781744 + 5038848 * s := by
      rw [T_odd (by omega)]; omega
    have h4 : T (4781744 + 5038848 * s) = 2390872 + 2519424 * s := by
      rw [T_even (by omega)]; omega
    have h5 : T (2390872 + 2519424 * s) = 1195436 + 1259712 * s := by
      rw [T_even (by omega)]; omega
    have h6 : T (1195436 + 1259712 * s) = 597718 + 629856 * s := by
      rw [T_even (by omega)]; omega
    have h7 : T (597718 + 629856 * s) = 298859 + 314928 * s := by
      rw [T_even (by omega)]; omega
    have h8 : T (298859 + 314928 * s) = 448289 + 472392 * s := by
      rw [T_odd (by omega)]; omega
    have h9 : T (448289 + 472392 * s) = 672434 + 708588 * s := by
      rw [T_odd (by omega)]; omega
    have h10 : T (672434 + 708588 * s) = 336217 + 354294 * s := by
      rw [T_even (by omega)]; omega
    have h11 : T (336217 + 354294 * s) = 504326 + 531441 * s := by
      rw [T_odd (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]
    rfl

/-- Merger class `u = 4039 mod 4096`, meeting at clock 12. -/
theorem merger6_u4039 (s : ℕ) :
    T^[ 12] (1 + 243 * (4039 + 4096 * s)) = 174683 + 177147 * s ∧
    T^[ 12] (2 + 729 * (4039 + 4096 * s)) = 174683 + 177147 * s := by
  constructor
  · show T^[ 12] (1 + 243 * (4039 + 4096 * s)) = 174683 + 177147 * s
    have hstart : (1 + 243 * (4039 + 4096 * s)) = 981478 + 995328 * s := by ring
    rw [hstart]
    have h0 : T (981478 + 995328 * s) = 490739 + 497664 * s := by
      rw [T_even (by omega)]; omega
    have h1 : T (490739 + 497664 * s) = 736109 + 746496 * s := by
      rw [T_odd (by omega)]; omega
    have h2 : T (736109 + 746496 * s) = 1104164 + 1119744 * s := by
      rw [T_odd (by omega)]; omega
    have h3 : T (1104164 + 1119744 * s) = 552082 + 559872 * s := by
      rw [T_even (by omega)]; omega
    have h4 : T (552082 + 559872 * s) = 276041 + 279936 * s := by
      rw [T_even (by omega)]; omega
    have h5 : T (276041 + 279936 * s) = 414062 + 419904 * s := by
      rw [T_odd (by omega)]; omega
    have h6 : T (414062 + 419904 * s) = 207031 + 209952 * s := by
      rw [T_even (by omega)]; omega
    have h7 : T (207031 + 209952 * s) = 310547 + 314928 * s := by
      rw [T_odd (by omega)]; omega
    have h8 : T (310547 + 314928 * s) = 465821 + 472392 * s := by
      rw [T_odd (by omega)]; omega
    have h9 : T (465821 + 472392 * s) = 698732 + 708588 * s := by
      rw [T_odd (by omega)]; omega
    have h10 : T (698732 + 708588 * s) = 349366 + 354294 * s := by
      rw [T_even (by omega)]; omega
    have h11 : T (349366 + 354294 * s) = 174683 + 177147 * s := by
      rw [T_even (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]
    rfl
  · show T^[ 12] (2 + 729 * (4039 + 4096 * s)) = 174683 + 177147 * s
    have hstart : (2 + 729 * (4039 + 4096 * s)) = 2944433 + 2985984 * s := by ring
    rw [hstart]
    have h0 : T (2944433 + 2985984 * s) = 4416650 + 4478976 * s := by
      rw [T_odd (by omega)]; omega
    have h1 : T (4416650 + 4478976 * s) = 2208325 + 2239488 * s := by
      rw [T_even (by omega)]; omega
    have h2 : T (2208325 + 2239488 * s) = 3312488 + 3359232 * s := by
      rw [T_odd (by omega)]; omega
    have h3 : T (3312488 + 3359232 * s) = 1656244 + 1679616 * s := by
      rw [T_even (by omega)]; omega
    have h4 : T (1656244 + 1679616 * s) = 828122 + 839808 * s := by
      rw [T_even (by omega)]; omega
    have h5 : T (828122 + 839808 * s) = 414061 + 419904 * s := by
      rw [T_even (by omega)]; omega
    have h6 : T (414061 + 419904 * s) = 621092 + 629856 * s := by
      rw [T_odd (by omega)]; omega
    have h7 : T (621092 + 629856 * s) = 310546 + 314928 * s := by
      rw [T_even (by omega)]; omega
    have h8 : T (310546 + 314928 * s) = 155273 + 157464 * s := by
      rw [T_even (by omega)]; omega
    have h9 : T (155273 + 157464 * s) = 232910 + 236196 * s := by
      rw [T_odd (by omega)]; omega
    have h10 : T (232910 + 236196 * s) = 116455 + 118098 * s := by
      rw [T_even (by omega)]; omega
    have h11 : T (116455 + 118098 * s) = 174683 + 177147 * s := by
      rw [T_odd (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]
    rfl

/-- Merger class `u = 4073 mod 4096`, meeting at clock 12. -/
theorem merger6_u4073 (s : ℕ) :
    T^[ 12] (1 + 243 * (4073 + 4096 * s)) = 58718 + 59049 * s ∧
    T^[ 12] (2 + 729 * (4073 + 4096 * s)) = 58718 + 59049 * s := by
  constructor
  · show T^[ 12] (1 + 243 * (4073 + 4096 * s)) = 58718 + 59049 * s
    have hstart : (1 + 243 * (4073 + 4096 * s)) = 989740 + 995328 * s := by ring
    rw [hstart]
    have h0 : T (989740 + 995328 * s) = 494870 + 497664 * s := by
      rw [T_even (by omega)]; omega
    have h1 : T (494870 + 497664 * s) = 247435 + 248832 * s := by
      rw [T_even (by omega)]; omega
    have h2 : T (247435 + 248832 * s) = 371153 + 373248 * s := by
      rw [T_odd (by omega)]; omega
    have h3 : T (371153 + 373248 * s) = 556730 + 559872 * s := by
      rw [T_odd (by omega)]; omega
    have h4 : T (556730 + 559872 * s) = 278365 + 279936 * s := by
      rw [T_even (by omega)]; omega
    have h5 : T (278365 + 279936 * s) = 417548 + 419904 * s := by
      rw [T_odd (by omega)]; omega
    have h6 : T (417548 + 419904 * s) = 208774 + 209952 * s := by
      rw [T_even (by omega)]; omega
    have h7 : T (208774 + 209952 * s) = 104387 + 104976 * s := by
      rw [T_even (by omega)]; omega
    have h8 : T (104387 + 104976 * s) = 156581 + 157464 * s := by
      rw [T_odd (by omega)]; omega
    have h9 : T (156581 + 157464 * s) = 234872 + 236196 * s := by
      rw [T_odd (by omega)]; omega
    have h10 : T (234872 + 236196 * s) = 117436 + 118098 * s := by
      rw [T_even (by omega)]; omega
    have h11 : T (117436 + 118098 * s) = 58718 + 59049 * s := by
      rw [T_even (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]
    rfl
  · show T^[ 12] (2 + 729 * (4073 + 4096 * s)) = 58718 + 59049 * s
    have hstart : (2 + 729 * (4073 + 4096 * s)) = 2969219 + 2985984 * s := by ring
    rw [hstart]
    have h0 : T (2969219 + 2985984 * s) = 4453829 + 4478976 * s := by
      rw [T_odd (by omega)]; omega
    have h1 : T (4453829 + 4478976 * s) = 6680744 + 6718464 * s := by
      rw [T_odd (by omega)]; omega
    have h2 : T (6680744 + 6718464 * s) = 3340372 + 3359232 * s := by
      rw [T_even (by omega)]; omega
    have h3 : T (3340372 + 3359232 * s) = 1670186 + 1679616 * s := by
      rw [T_even (by omega)]; omega
    have h4 : T (1670186 + 1679616 * s) = 835093 + 839808 * s := by
      rw [T_even (by omega)]; omega
    have h5 : T (835093 + 839808 * s) = 1252640 + 1259712 * s := by
      rw [T_odd (by omega)]; omega
    have h6 : T (1252640 + 1259712 * s) = 626320 + 629856 * s := by
      rw [T_even (by omega)]; omega
    have h7 : T (626320 + 629856 * s) = 313160 + 314928 * s := by
      rw [T_even (by omega)]; omega
    have h8 : T (313160 + 314928 * s) = 156580 + 157464 * s := by
      rw [T_even (by omega)]; omega
    have h9 : T (156580 + 157464 * s) = 78290 + 78732 * s := by
      rw [T_even (by omega)]; omega
    have h10 : T (78290 + 78732 * s) = 39145 + 39366 * s := by
      rw [T_even (by omega)]; omega
    have h11 : T (39145 + 39366 * s) = 58718 + 59049 * s := by
      rw [T_odd (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]
    rfl

end CollatzConjecture.SelectorThreeMergers
