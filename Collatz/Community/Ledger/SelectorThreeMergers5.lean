import Collatz.Community.Ledger.SelectorThreeMergers4

/- Selector-three branch mergers, mod-4096 extension
   batch 2 (lean-514e535195a4). Twenty-five further
   clock-11/12 merger classes for (1 + 243u, 2 + 729u),
   exact-verified, beyond SelectorThreeMergers4. NOT
   established: depth-20 coverage, support_iff
   composition, tariff/fee bounds, NewPurchase source
   exclusion. Collatz is not proved; remainder released
   open. -/

namespace CollatzConjecture.SelectorThreeMergers

/-- Merger class `u = 2744 mod 4096`, meeting at clock 11. -/
theorem merger5_u2744 (s : ℕ) :
    T^[ 11] (1 + 243 * (2744 + 4096 * s)) = 2136152 + 3188646 * s ∧
    T^[ 11] (2 + 729 * (2744 + 4096 * s)) = 2136152 + 3188646 * s := by
  constructor
  · show T^[ 11] (1 + 243 * (2744 + 4096 * s)) = 2136152 + 3188646 * s
    have hstart : (1 + 243 * (2744 + 4096 * s)) = 666793 + 995328 * s := by ring
    rw [hstart]
    have h0 : T (666793 + 995328 * s) = 1000190 + 1492992 * s := by
      rw [T_odd (by omega)]; omega
    have h1 : T (1000190 + 1492992 * s) = 500095 + 746496 * s := by
      rw [T_even (by omega)]; omega
    have h2 : T (500095 + 746496 * s) = 750143 + 1119744 * s := by
      rw [T_odd (by omega)]; omega
    have h3 : T (750143 + 1119744 * s) = 1125215 + 1679616 * s := by
      rw [T_odd (by omega)]; omega
    have h4 : T (1125215 + 1679616 * s) = 1687823 + 2519424 * s := by
      rw [T_odd (by omega)]; omega
    have h5 : T (1687823 + 2519424 * s) = 2531735 + 3779136 * s := by
      rw [T_odd (by omega)]; omega
    have h6 : T (2531735 + 3779136 * s) = 3797603 + 5668704 * s := by
      rw [T_odd (by omega)]; omega
    have h7 : T (3797603 + 5668704 * s) = 5696405 + 8503056 * s := by
      rw [T_odd (by omega)]; omega
    have h8 : T (5696405 + 8503056 * s) = 8544608 + 12754584 * s := by
      rw [T_odd (by omega)]; omega
    have h9 : T (8544608 + 12754584 * s) = 4272304 + 6377292 * s := by
      rw [T_even (by omega)]; omega
    have h10 : T (4272304 + 6377292 * s) = 2136152 + 3188646 * s := by
      rw [T_even (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
    rfl
  · show T^[ 11] (2 + 729 * (2744 + 4096 * s)) = 2136152 + 3188646 * s
    have hstart : (2 + 729 * (2744 + 4096 * s)) = 2000378 + 2985984 * s := by ring
    rw [hstart]
    have h0 : T (2000378 + 2985984 * s) = 1000189 + 1492992 * s := by
      rw [T_even (by omega)]; omega
    have h1 : T (1000189 + 1492992 * s) = 1500284 + 2239488 * s := by
      rw [T_odd (by omega)]; omega
    have h2 : T (1500284 + 2239488 * s) = 750142 + 1119744 * s := by
      rw [T_even (by omega)]; omega
    have h3 : T (750142 + 1119744 * s) = 375071 + 559872 * s := by
      rw [T_even (by omega)]; omega
    have h4 : T (375071 + 559872 * s) = 562607 + 839808 * s := by
      rw [T_odd (by omega)]; omega
    have h5 : T (562607 + 839808 * s) = 843911 + 1259712 * s := by
      rw [T_odd (by omega)]; omega
    have h6 : T (843911 + 1259712 * s) = 1265867 + 1889568 * s := by
      rw [T_odd (by omega)]; omega
    have h7 : T (1265867 + 1889568 * s) = 1898801 + 2834352 * s := by
      rw [T_odd (by omega)]; omega
    have h8 : T (1898801 + 2834352 * s) = 2848202 + 4251528 * s := by
      rw [T_odd (by omega)]; omega
    have h9 : T (2848202 + 4251528 * s) = 1424101 + 2125764 * s := by
      rw [T_even (by omega)]; omega
    have h10 : T (1424101 + 2125764 * s) = 2136152 + 3188646 * s := by
      rw [T_odd (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
    rfl

/-- Merger class `u = 2788 mod 4096`, meeting at clock 11. -/
theorem merger5_u2788 (s : ℕ) :
    T^[ 11] (1 + 243 * (2788 + 4096 * s)) = 241157 + 354294 * s ∧
    T^[ 11] (2 + 729 * (2788 + 4096 * s)) = 241157 + 354294 * s := by
  constructor
  · show T^[ 11] (1 + 243 * (2788 + 4096 * s)) = 241157 + 354294 * s
    have hstart : (1 + 243 * (2788 + 4096 * s)) = 677485 + 995328 * s := by ring
    rw [hstart]
    have h0 : T (677485 + 995328 * s) = 1016228 + 1492992 * s := by
      rw [T_odd (by omega)]; omega
    have h1 : T (1016228 + 1492992 * s) = 508114 + 746496 * s := by
      rw [T_even (by omega)]; omega
    have h2 : T (508114 + 746496 * s) = 254057 + 373248 * s := by
      rw [T_even (by omega)]; omega
    have h3 : T (254057 + 373248 * s) = 381086 + 559872 * s := by
      rw [T_odd (by omega)]; omega
    have h4 : T (381086 + 559872 * s) = 190543 + 279936 * s := by
      rw [T_even (by omega)]; omega
    have h5 : T (190543 + 279936 * s) = 285815 + 419904 * s := by
      rw [T_odd (by omega)]; omega
    have h6 : T (285815 + 419904 * s) = 428723 + 629856 * s := by
      rw [T_odd (by omega)]; omega
    have h7 : T (428723 + 629856 * s) = 643085 + 944784 * s := by
      rw [T_odd (by omega)]; omega
    have h8 : T (643085 + 944784 * s) = 964628 + 1417176 * s := by
      rw [T_odd (by omega)]; omega
    have h9 : T (964628 + 1417176 * s) = 482314 + 708588 * s := by
      rw [T_even (by omega)]; omega
    have h10 : T (482314 + 708588 * s) = 241157 + 354294 * s := by
      rw [T_even (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
    rfl
  · show T^[ 11] (2 + 729 * (2788 + 4096 * s)) = 241157 + 354294 * s
    have hstart : (2 + 729 * (2788 + 4096 * s)) = 2032454 + 2985984 * s := by ring
    rw [hstart]
    have h0 : T (2032454 + 2985984 * s) = 1016227 + 1492992 * s := by
      rw [T_even (by omega)]; omega
    have h1 : T (1016227 + 1492992 * s) = 1524341 + 2239488 * s := by
      rw [T_odd (by omega)]; omega
    have h2 : T (1524341 + 2239488 * s) = 2286512 + 3359232 * s := by
      rw [T_odd (by omega)]; omega
    have h3 : T (2286512 + 3359232 * s) = 1143256 + 1679616 * s := by
      rw [T_even (by omega)]; omega
    have h4 : T (1143256 + 1679616 * s) = 571628 + 839808 * s := by
      rw [T_even (by omega)]; omega
    have h5 : T (571628 + 839808 * s) = 285814 + 419904 * s := by
      rw [T_even (by omega)]; omega
    have h6 : T (285814 + 419904 * s) = 142907 + 209952 * s := by
      rw [T_even (by omega)]; omega
    have h7 : T (142907 + 209952 * s) = 214361 + 314928 * s := by
      rw [T_odd (by omega)]; omega
    have h8 : T (214361 + 314928 * s) = 321542 + 472392 * s := by
      rw [T_odd (by omega)]; omega
    have h9 : T (321542 + 472392 * s) = 160771 + 236196 * s := by
      rw [T_even (by omega)]; omega
    have h10 : T (160771 + 236196 * s) = 241157 + 354294 * s := by
      rw [T_odd (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
    rfl

/-- Merger class `u = 2864 mod 4096`, meeting at clock 11. -/
theorem merger5_u2864 (s : ℕ) :
    T^[ 11] (1 + 243 * (2864 + 4096 * s)) = 82577 + 118098 * s ∧
    T^[ 11] (2 + 729 * (2864 + 4096 * s)) = 82577 + 118098 * s := by
  constructor
  · show T^[ 11] (1 + 243 * (2864 + 4096 * s)) = 82577 + 118098 * s
    have hstart : (1 + 243 * (2864 + 4096 * s)) = 695953 + 995328 * s := by ring
    rw [hstart]
    have h0 : T (695953 + 995328 * s) = 1043930 + 1492992 * s := by
      rw [T_odd (by omega)]; omega
    have h1 : T (1043930 + 1492992 * s) = 521965 + 746496 * s := by
      rw [T_even (by omega)]; omega
    have h2 : T (521965 + 746496 * s) = 782948 + 1119744 * s := by
      rw [T_odd (by omega)]; omega
    have h3 : T (782948 + 1119744 * s) = 391474 + 559872 * s := by
      rw [T_even (by omega)]; omega
    have h4 : T (391474 + 559872 * s) = 195737 + 279936 * s := by
      rw [T_even (by omega)]; omega
    have h5 : T (195737 + 279936 * s) = 293606 + 419904 * s := by
      rw [T_odd (by omega)]; omega
    have h6 : T (293606 + 419904 * s) = 146803 + 209952 * s := by
      rw [T_even (by omega)]; omega
    have h7 : T (146803 + 209952 * s) = 220205 + 314928 * s := by
      rw [T_odd (by omega)]; omega
    have h8 : T (220205 + 314928 * s) = 330308 + 472392 * s := by
      rw [T_odd (by omega)]; omega
    have h9 : T (330308 + 472392 * s) = 165154 + 236196 * s := by
      rw [T_even (by omega)]; omega
    have h10 : T (165154 + 236196 * s) = 82577 + 118098 * s := by
      rw [T_even (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
    rfl
  · show T^[ 11] (2 + 729 * (2864 + 4096 * s)) = 82577 + 118098 * s
    have hstart : (2 + 729 * (2864 + 4096 * s)) = 2087858 + 2985984 * s := by ring
    rw [hstart]
    have h0 : T (2087858 + 2985984 * s) = 1043929 + 1492992 * s := by
      rw [T_even (by omega)]; omega
    have h1 : T (1043929 + 1492992 * s) = 1565894 + 2239488 * s := by
      rw [T_odd (by omega)]; omega
    have h2 : T (1565894 + 2239488 * s) = 782947 + 1119744 * s := by
      rw [T_even (by omega)]; omega
    have h3 : T (782947 + 1119744 * s) = 1174421 + 1679616 * s := by
      rw [T_odd (by omega)]; omega
    have h4 : T (1174421 + 1679616 * s) = 1761632 + 2519424 * s := by
      rw [T_odd (by omega)]; omega
    have h5 : T (1761632 + 2519424 * s) = 880816 + 1259712 * s := by
      rw [T_even (by omega)]; omega
    have h6 : T (880816 + 1259712 * s) = 440408 + 629856 * s := by
      rw [T_even (by omega)]; omega
    have h7 : T (440408 + 629856 * s) = 220204 + 314928 * s := by
      rw [T_even (by omega)]; omega
    have h8 : T (220204 + 314928 * s) = 110102 + 157464 * s := by
      rw [T_even (by omega)]; omega
    have h9 : T (110102 + 157464 * s) = 55051 + 78732 * s := by
      rw [T_even (by omega)]; omega
    have h10 : T (55051 + 78732 * s) = 82577 + 118098 * s := by
      rw [T_odd (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
    rfl

/-- Merger class `u = 2987 mod 4096`, meeting at clock 11. -/
theorem merger5_u2987 (s : ℕ) :
    T^[ 11] (1 + 243 * (2987 + 4096 * s)) = 775109 + 1062882 * s ∧
    T^[ 11] (2 + 729 * (2987 + 4096 * s)) = 775109 + 1062882 * s := by
  constructor
  · show T^[ 11] (1 + 243 * (2987 + 4096 * s)) = 775109 + 1062882 * s
    have hstart : (1 + 243 * (2987 + 4096 * s)) = 725842 + 995328 * s := by ring
    rw [hstart]
    have h0 : T (725842 + 995328 * s) = 362921 + 497664 * s := by
      rw [T_even (by omega)]; omega
    have h1 : T (362921 + 497664 * s) = 544382 + 746496 * s := by
      rw [T_odd (by omega)]; omega
    have h2 : T (544382 + 746496 * s) = 272191 + 373248 * s := by
      rw [T_even (by omega)]; omega
    have h3 : T (272191 + 373248 * s) = 408287 + 559872 * s := by
      rw [T_odd (by omega)]; omega
    have h4 : T (408287 + 559872 * s) = 612431 + 839808 * s := by
      rw [T_odd (by omega)]; omega
    have h5 : T (612431 + 839808 * s) = 918647 + 1259712 * s := by
      rw [T_odd (by omega)]; omega
    have h6 : T (918647 + 1259712 * s) = 1377971 + 1889568 * s := by
      rw [T_odd (by omega)]; omega
    have h7 : T (1377971 + 1889568 * s) = 2066957 + 2834352 * s := by
      rw [T_odd (by omega)]; omega
    have h8 : T (2066957 + 2834352 * s) = 3100436 + 4251528 * s := by
      rw [T_odd (by omega)]; omega
    have h9 : T (3100436 + 4251528 * s) = 1550218 + 2125764 * s := by
      rw [T_even (by omega)]; omega
    have h10 : T (1550218 + 2125764 * s) = 775109 + 1062882 * s := by
      rw [T_even (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
    rfl
  · show T^[ 11] (2 + 729 * (2987 + 4096 * s)) = 775109 + 1062882 * s
    have hstart : (2 + 729 * (2987 + 4096 * s)) = 2177525 + 2985984 * s := by ring
    rw [hstart]
    have h0 : T (2177525 + 2985984 * s) = 3266288 + 4478976 * s := by
      rw [T_odd (by omega)]; omega
    have h1 : T (3266288 + 4478976 * s) = 1633144 + 2239488 * s := by
      rw [T_even (by omega)]; omega
    have h2 : T (1633144 + 2239488 * s) = 816572 + 1119744 * s := by
      rw [T_even (by omega)]; omega
    have h3 : T (816572 + 1119744 * s) = 408286 + 559872 * s := by
      rw [T_even (by omega)]; omega
    have h4 : T (408286 + 559872 * s) = 204143 + 279936 * s := by
      rw [T_even (by omega)]; omega
    have h5 : T (204143 + 279936 * s) = 306215 + 419904 * s := by
      rw [T_odd (by omega)]; omega
    have h6 : T (306215 + 419904 * s) = 459323 + 629856 * s := by
      rw [T_odd (by omega)]; omega
    have h7 : T (459323 + 629856 * s) = 688985 + 944784 * s := by
      rw [T_odd (by omega)]; omega
    have h8 : T (688985 + 944784 * s) = 1033478 + 1417176 * s := by
      rw [T_odd (by omega)]; omega
    have h9 : T (1033478 + 1417176 * s) = 516739 + 708588 * s := by
      rw [T_even (by omega)]; omega
    have h10 : T (516739 + 708588 * s) = 775109 + 1062882 * s := by
      rw [T_odd (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
    rfl

/-- Merger class `u = 3031 mod 4096`, meeting at clock 11. -/
theorem merger5_u3031 (s : ℕ) :
    T^[ 11] (1 + 243 * (3031 + 4096 * s)) = 87392 + 118098 * s ∧
    T^[ 11] (2 + 729 * (3031 + 4096 * s)) = 87392 + 118098 * s := by
  constructor
  · show T^[ 11] (1 + 243 * (3031 + 4096 * s)) = 87392 + 118098 * s
    have hstart : (1 + 243 * (3031 + 4096 * s)) = 736534 + 995328 * s := by ring
    rw [hstart]
    have h0 : T (736534 + 995328 * s) = 368267 + 497664 * s := by
      rw [T_even (by omega)]; omega
    have h1 : T (368267 + 497664 * s) = 552401 + 746496 * s := by
      rw [T_odd (by omega)]; omega
    have h2 : T (552401 + 746496 * s) = 828602 + 1119744 * s := by
      rw [T_odd (by omega)]; omega
    have h3 : T (828602 + 1119744 * s) = 414301 + 559872 * s := by
      rw [T_even (by omega)]; omega
    have h4 : T (414301 + 559872 * s) = 621452 + 839808 * s := by
      rw [T_odd (by omega)]; omega
    have h5 : T (621452 + 839808 * s) = 310726 + 419904 * s := by
      rw [T_even (by omega)]; omega
    have h6 : T (310726 + 419904 * s) = 155363 + 209952 * s := by
      rw [T_even (by omega)]; omega
    have h7 : T (155363 + 209952 * s) = 233045 + 314928 * s := by
      rw [T_odd (by omega)]; omega
    have h8 : T (233045 + 314928 * s) = 349568 + 472392 * s := by
      rw [T_odd (by omega)]; omega
    have h9 : T (349568 + 472392 * s) = 174784 + 236196 * s := by
      rw [T_even (by omega)]; omega
    have h10 : T (174784 + 236196 * s) = 87392 + 118098 * s := by
      rw [T_even (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
    rfl
  · show T^[ 11] (2 + 729 * (3031 + 4096 * s)) = 87392 + 118098 * s
    have hstart : (2 + 729 * (3031 + 4096 * s)) = 2209601 + 2985984 * s := by ring
    rw [hstart]
    have h0 : T (2209601 + 2985984 * s) = 3314402 + 4478976 * s := by
      rw [T_odd (by omega)]; omega
    have h1 : T (3314402 + 4478976 * s) = 1657201 + 2239488 * s := by
      rw [T_even (by omega)]; omega
    have h2 : T (1657201 + 2239488 * s) = 2485802 + 3359232 * s := by
      rw [T_odd (by omega)]; omega
    have h3 : T (2485802 + 3359232 * s) = 1242901 + 1679616 * s := by
      rw [T_even (by omega)]; omega
    have h4 : T (1242901 + 1679616 * s) = 1864352 + 2519424 * s := by
      rw [T_odd (by omega)]; omega
    have h5 : T (1864352 + 2519424 * s) = 932176 + 1259712 * s := by
      rw [T_even (by omega)]; omega
    have h6 : T (932176 + 1259712 * s) = 466088 + 629856 * s := by
      rw [T_even (by omega)]; omega
    have h7 : T (466088 + 629856 * s) = 233044 + 314928 * s := by
      rw [T_even (by omega)]; omega
    have h8 : T (233044 + 314928 * s) = 116522 + 157464 * s := by
      rw [T_even (by omega)]; omega
    have h9 : T (116522 + 157464 * s) = 58261 + 78732 * s := by
      rw [T_even (by omega)]; omega
    have h10 : T (58261 + 78732 * s) = 87392 + 118098 * s := by
      rw [T_odd (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
    rfl

/-- Merger class `u = 3075 mod 4096`, meeting at clock 11. -/
theorem merger5_u3075 (s : ℕ) :
    T^[ 11] (1 + 243 * (3075 + 4096 * s)) = 88661 + 118098 * s ∧
    T^[ 11] (2 + 729 * (3075 + 4096 * s)) = 88661 + 118098 * s := by
  constructor
  · show T^[ 11] (1 + 243 * (3075 + 4096 * s)) = 88661 + 118098 * s
    have hstart : (1 + 243 * (3075 + 4096 * s)) = 747226 + 995328 * s := by ring
    rw [hstart]
    have h0 : T (747226 + 995328 * s) = 373613 + 497664 * s := by
      rw [T_even (by omega)]; omega
    have h1 : T (373613 + 497664 * s) = 560420 + 746496 * s := by
      rw [T_odd (by omega)]; omega
    have h2 : T (560420 + 746496 * s) = 280210 + 373248 * s := by
      rw [T_even (by omega)]; omega
    have h3 : T (280210 + 373248 * s) = 140105 + 186624 * s := by
      rw [T_even (by omega)]; omega
    have h4 : T (140105 + 186624 * s) = 210158 + 279936 * s := by
      rw [T_odd (by omega)]; omega
    have h5 : T (210158 + 279936 * s) = 105079 + 139968 * s := by
      rw [T_even (by omega)]; omega
    have h6 : T (105079 + 139968 * s) = 157619 + 209952 * s := by
      rw [T_odd (by omega)]; omega
    have h7 : T (157619 + 209952 * s) = 236429 + 314928 * s := by
      rw [T_odd (by omega)]; omega
    have h8 : T (236429 + 314928 * s) = 354644 + 472392 * s := by
      rw [T_odd (by omega)]; omega
    have h9 : T (354644 + 472392 * s) = 177322 + 236196 * s := by
      rw [T_even (by omega)]; omega
    have h10 : T (177322 + 236196 * s) = 88661 + 118098 * s := by
      rw [T_even (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
    rfl
  · show T^[ 11] (2 + 729 * (3075 + 4096 * s)) = 88661 + 118098 * s
    have hstart : (2 + 729 * (3075 + 4096 * s)) = 2241677 + 2985984 * s := by ring
    rw [hstart]
    have h0 : T (2241677 + 2985984 * s) = 3362516 + 4478976 * s := by
      rw [T_odd (by omega)]; omega
    have h1 : T (3362516 + 4478976 * s) = 1681258 + 2239488 * s := by
      rw [T_even (by omega)]; omega
    have h2 : T (1681258 + 2239488 * s) = 840629 + 1119744 * s := by
      rw [T_even (by omega)]; omega
    have h3 : T (840629 + 1119744 * s) = 1260944 + 1679616 * s := by
      rw [T_odd (by omega)]; omega
    have h4 : T (1260944 + 1679616 * s) = 630472 + 839808 * s := by
      rw [T_even (by omega)]; omega
    have h5 : T (630472 + 839808 * s) = 315236 + 419904 * s := by
      rw [T_even (by omega)]; omega
    have h6 : T (315236 + 419904 * s) = 157618 + 209952 * s := by
      rw [T_even (by omega)]; omega
    have h7 : T (157618 + 209952 * s) = 78809 + 104976 * s := by
      rw [T_even (by omega)]; omega
    have h8 : T (78809 + 104976 * s) = 118214 + 157464 * s := by
      rw [T_odd (by omega)]; omega
    have h9 : T (118214 + 157464 * s) = 59107 + 78732 * s := by
      rw [T_even (by omega)]; omega
    have h10 : T (59107 + 78732 * s) = 88661 + 118098 * s := by
      rw [T_odd (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
    rfl

/-- Merger class `u = 3252 mod 4096`, meeting at clock 11. -/
theorem merger5_u3252 (s : ℕ) :
    T^[ 11] (1 + 243 * (3252 + 4096 * s)) = 93764 + 118098 * s ∧
    T^[ 11] (2 + 729 * (3252 + 4096 * s)) = 93764 + 118098 * s := by
  constructor
  · show T^[ 11] (1 + 243 * (3252 + 4096 * s)) = 93764 + 118098 * s
    have hstart : (1 + 243 * (3252 + 4096 * s)) = 790237 + 995328 * s := by ring
    rw [hstart]
    have h0 : T (790237 + 995328 * s) = 1185356 + 1492992 * s := by
      rw [T_odd (by omega)]; omega
    have h1 : T (1185356 + 1492992 * s) = 592678 + 746496 * s := by
      rw [T_even (by omega)]; omega
    have h2 : T (592678 + 746496 * s) = 296339 + 373248 * s := by
      rw [T_even (by omega)]; omega
    have h3 : T (296339 + 373248 * s) = 444509 + 559872 * s := by
      rw [T_odd (by omega)]; omega
    have h4 : T (444509 + 559872 * s) = 666764 + 839808 * s := by
      rw [T_odd (by omega)]; omega
    have h5 : T (666764 + 839808 * s) = 333382 + 419904 * s := by
      rw [T_even (by omega)]; omega
    have h6 : T (333382 + 419904 * s) = 166691 + 209952 * s := by
      rw [T_even (by omega)]; omega
    have h7 : T (166691 + 209952 * s) = 250037 + 314928 * s := by
      rw [T_odd (by omega)]; omega
    have h8 : T (250037 + 314928 * s) = 375056 + 472392 * s := by
      rw [T_odd (by omega)]; omega
    have h9 : T (375056 + 472392 * s) = 187528 + 236196 * s := by
      rw [T_even (by omega)]; omega
    have h10 : T (187528 + 236196 * s) = 93764 + 118098 * s := by
      rw [T_even (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
    rfl
  · show T^[ 11] (2 + 729 * (3252 + 4096 * s)) = 93764 + 118098 * s
    have hstart : (2 + 729 * (3252 + 4096 * s)) = 2370710 + 2985984 * s := by ring
    rw [hstart]
    have h0 : T (2370710 + 2985984 * s) = 1185355 + 1492992 * s := by
      rw [T_even (by omega)]; omega
    have h1 : T (1185355 + 1492992 * s) = 1778033 + 2239488 * s := by
      rw [T_odd (by omega)]; omega
    have h2 : T (1778033 + 2239488 * s) = 2667050 + 3359232 * s := by
      rw [T_odd (by omega)]; omega
    have h3 : T (2667050 + 3359232 * s) = 1333525 + 1679616 * s := by
      rw [T_even (by omega)]; omega
    have h4 : T (1333525 + 1679616 * s) = 2000288 + 2519424 * s := by
      rw [T_odd (by omega)]; omega
    have h5 : T (2000288 + 2519424 * s) = 1000144 + 1259712 * s := by
      rw [T_even (by omega)]; omega
    have h6 : T (1000144 + 1259712 * s) = 500072 + 629856 * s := by
      rw [T_even (by omega)]; omega
    have h7 : T (500072 + 629856 * s) = 250036 + 314928 * s := by
      rw [T_even (by omega)]; omega
    have h8 : T (250036 + 314928 * s) = 125018 + 157464 * s := by
      rw [T_even (by omega)]; omega
    have h9 : T (125018 + 157464 * s) = 62509 + 78732 * s := by
      rw [T_even (by omega)]; omega
    have h10 : T (62509 + 78732 * s) = 93764 + 118098 * s := by
      rw [T_odd (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
    rfl

/-- Merger class `u = 3451 mod 4096`, meeting at clock 11. -/
theorem merger5_u3451 (s : ℕ) :
    T^[ 11] (1 + 243 * (3451 + 4096 * s)) = 298505 + 354294 * s ∧
    T^[ 11] (2 + 729 * (3451 + 4096 * s)) = 298505 + 354294 * s := by
  constructor
  · show T^[ 11] (1 + 243 * (3451 + 4096 * s)) = 298505 + 354294 * s
    have hstart : (1 + 243 * (3451 + 4096 * s)) = 838594 + 995328 * s := by ring
    rw [hstart]
    have h0 : T (838594 + 995328 * s) = 419297 + 497664 * s := by
      rw [T_even (by omega)]; omega
    have h1 : T (419297 + 497664 * s) = 628946 + 746496 * s := by
      rw [T_odd (by omega)]; omega
    have h2 : T (628946 + 746496 * s) = 314473 + 373248 * s := by
      rw [T_even (by omega)]; omega
    have h3 : T (314473 + 373248 * s) = 471710 + 559872 * s := by
      rw [T_odd (by omega)]; omega
    have h4 : T (471710 + 559872 * s) = 235855 + 279936 * s := by
      rw [T_even (by omega)]; omega
    have h5 : T (235855 + 279936 * s) = 353783 + 419904 * s := by
      rw [T_odd (by omega)]; omega
    have h6 : T (353783 + 419904 * s) = 530675 + 629856 * s := by
      rw [T_odd (by omega)]; omega
    have h7 : T (530675 + 629856 * s) = 796013 + 944784 * s := by
      rw [T_odd (by omega)]; omega
    have h8 : T (796013 + 944784 * s) = 1194020 + 1417176 * s := by
      rw [T_odd (by omega)]; omega
    have h9 : T (1194020 + 1417176 * s) = 597010 + 708588 * s := by
      rw [T_even (by omega)]; omega
    have h10 : T (597010 + 708588 * s) = 298505 + 354294 * s := by
      rw [T_even (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
    rfl
  · show T^[ 11] (2 + 729 * (3451 + 4096 * s)) = 298505 + 354294 * s
    have hstart : (2 + 729 * (3451 + 4096 * s)) = 2515781 + 2985984 * s := by ring
    rw [hstart]
    have h0 : T (2515781 + 2985984 * s) = 3773672 + 4478976 * s := by
      rw [T_odd (by omega)]; omega
    have h1 : T (3773672 + 4478976 * s) = 1886836 + 2239488 * s := by
      rw [T_even (by omega)]; omega
    have h2 : T (1886836 + 2239488 * s) = 943418 + 1119744 * s := by
      rw [T_even (by omega)]; omega
    have h3 : T (943418 + 1119744 * s) = 471709 + 559872 * s := by
      rw [T_even (by omega)]; omega
    have h4 : T (471709 + 559872 * s) = 707564 + 839808 * s := by
      rw [T_odd (by omega)]; omega
    have h5 : T (707564 + 839808 * s) = 353782 + 419904 * s := by
      rw [T_even (by omega)]; omega
    have h6 : T (353782 + 419904 * s) = 176891 + 209952 * s := by
      rw [T_even (by omega)]; omega
    have h7 : T (176891 + 209952 * s) = 265337 + 314928 * s := by
      rw [T_odd (by omega)]; omega
    have h8 : T (265337 + 314928 * s) = 398006 + 472392 * s := by
      rw [T_odd (by omega)]; omega
    have h9 : T (398006 + 472392 * s) = 199003 + 236196 * s := by
      rw [T_even (by omega)]; omega
    have h10 : T (199003 + 236196 * s) = 298505 + 354294 * s := by
      rw [T_odd (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
    rfl

/-- Merger class `u = 3456 mod 4096`, meeting at clock 11. -/
theorem merger5_u3456 (s : ℕ) :
    T^[ 11] (1 + 243 * (3456 + 4096 * s)) = 298937 + 354294 * s ∧
    T^[ 11] (2 + 729 * (3456 + 4096 * s)) = 298937 + 354294 * s := by
  constructor
  · show T^[ 11] (1 + 243 * (3456 + 4096 * s)) = 298937 + 354294 * s
    have hstart : (1 + 243 * (3456 + 4096 * s)) = 839809 + 995328 * s := by ring
    rw [hstart]
    have h0 : T (839809 + 995328 * s) = 1259714 + 1492992 * s := by
      rw [T_odd (by omega)]; omega
    have h1 : T (1259714 + 1492992 * s) = 629857 + 746496 * s := by
      rw [T_even (by omega)]; omega
    have h2 : T (629857 + 746496 * s) = 944786 + 1119744 * s := by
      rw [T_odd (by omega)]; omega
    have h3 : T (944786 + 1119744 * s) = 472393 + 559872 * s := by
      rw [T_even (by omega)]; omega
    have h4 : T (472393 + 559872 * s) = 708590 + 839808 * s := by
      rw [T_odd (by omega)]; omega
    have h5 : T (708590 + 839808 * s) = 354295 + 419904 * s := by
      rw [T_even (by omega)]; omega
    have h6 : T (354295 + 419904 * s) = 531443 + 629856 * s := by
      rw [T_odd (by omega)]; omega
    have h7 : T (531443 + 629856 * s) = 797165 + 944784 * s := by
      rw [T_odd (by omega)]; omega
    have h8 : T (797165 + 944784 * s) = 1195748 + 1417176 * s := by
      rw [T_odd (by omega)]; omega
    have h9 : T (1195748 + 1417176 * s) = 597874 + 708588 * s := by
      rw [T_even (by omega)]; omega
    have h10 : T (597874 + 708588 * s) = 298937 + 354294 * s := by
      rw [T_even (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
    rfl
  · show T^[ 11] (2 + 729 * (3456 + 4096 * s)) = 298937 + 354294 * s
    have hstart : (2 + 729 * (3456 + 4096 * s)) = 2519426 + 2985984 * s := by ring
    rw [hstart]
    have h0 : T (2519426 + 2985984 * s) = 1259713 + 1492992 * s := by
      rw [T_even (by omega)]; omega
    have h1 : T (1259713 + 1492992 * s) = 1889570 + 2239488 * s := by
      rw [T_odd (by omega)]; omega
    have h2 : T (1889570 + 2239488 * s) = 944785 + 1119744 * s := by
      rw [T_even (by omega)]; omega
    have h3 : T (944785 + 1119744 * s) = 1417178 + 1679616 * s := by
      rw [T_odd (by omega)]; omega
    have h4 : T (1417178 + 1679616 * s) = 708589 + 839808 * s := by
      rw [T_even (by omega)]; omega
    have h5 : T (708589 + 839808 * s) = 1062884 + 1259712 * s := by
      rw [T_odd (by omega)]; omega
    have h6 : T (1062884 + 1259712 * s) = 531442 + 629856 * s := by
      rw [T_even (by omega)]; omega
    have h7 : T (531442 + 629856 * s) = 265721 + 314928 * s := by
      rw [T_even (by omega)]; omega
    have h8 : T (265721 + 314928 * s) = 398582 + 472392 * s := by
      rw [T_odd (by omega)]; omega
    have h9 : T (398582 + 472392 * s) = 199291 + 236196 * s := by
      rw [T_even (by omega)]; omega
    have h10 : T (199291 + 236196 * s) = 298937 + 354294 * s := by
      rw [T_odd (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
    rfl

/-- Merger class `u = 3488 mod 4096`, meeting at clock 11. -/
theorem merger5_u3488 (s : ℕ) :
    T^[ 11] (1 + 243 * (3488 + 4096 * s)) = 905114 + 1062882 * s ∧
    T^[ 11] (2 + 729 * (3488 + 4096 * s)) = 905114 + 1062882 * s := by
  constructor
  · show T^[ 11] (1 + 243 * (3488 + 4096 * s)) = 905114 + 1062882 * s
    have hstart : (1 + 243 * (3488 + 4096 * s)) = 847585 + 995328 * s := by ring
    rw [hstart]
    have h0 : T (847585 + 995328 * s) = 1271378 + 1492992 * s := by
      rw [T_odd (by omega)]; omega
    have h1 : T (1271378 + 1492992 * s) = 635689 + 746496 * s := by
      rw [T_even (by omega)]; omega
    have h2 : T (635689 + 746496 * s) = 953534 + 1119744 * s := by
      rw [T_odd (by omega)]; omega
    have h3 : T (953534 + 1119744 * s) = 476767 + 559872 * s := by
      rw [T_even (by omega)]; omega
    have h4 : T (476767 + 559872 * s) = 715151 + 839808 * s := by
      rw [T_odd (by omega)]; omega
    have h5 : T (715151 + 839808 * s) = 1072727 + 1259712 * s := by
      rw [T_odd (by omega)]; omega
    have h6 : T (1072727 + 1259712 * s) = 1609091 + 1889568 * s := by
      rw [T_odd (by omega)]; omega
    have h7 : T (1609091 + 1889568 * s) = 2413637 + 2834352 * s := by
      rw [T_odd (by omega)]; omega
    have h8 : T (2413637 + 2834352 * s) = 3620456 + 4251528 * s := by
      rw [T_odd (by omega)]; omega
    have h9 : T (3620456 + 4251528 * s) = 1810228 + 2125764 * s := by
      rw [T_even (by omega)]; omega
    have h10 : T (1810228 + 2125764 * s) = 905114 + 1062882 * s := by
      rw [T_even (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
    rfl
  · show T^[ 11] (2 + 729 * (3488 + 4096 * s)) = 905114 + 1062882 * s
    have hstart : (2 + 729 * (3488 + 4096 * s)) = 2542754 + 2985984 * s := by ring
    rw [hstart]
    have h0 : T (2542754 + 2985984 * s) = 1271377 + 1492992 * s := by
      rw [T_even (by omega)]; omega
    have h1 : T (1271377 + 1492992 * s) = 1907066 + 2239488 * s := by
      rw [T_odd (by omega)]; omega
    have h2 : T (1907066 + 2239488 * s) = 953533 + 1119744 * s := by
      rw [T_even (by omega)]; omega
    have h3 : T (953533 + 1119744 * s) = 1430300 + 1679616 * s := by
      rw [T_odd (by omega)]; omega
    have h4 : T (1430300 + 1679616 * s) = 715150 + 839808 * s := by
      rw [T_even (by omega)]; omega
    have h5 : T (715150 + 839808 * s) = 357575 + 419904 * s := by
      rw [T_even (by omega)]; omega
    have h6 : T (357575 + 419904 * s) = 536363 + 629856 * s := by
      rw [T_odd (by omega)]; omega
    have h7 : T (536363 + 629856 * s) = 804545 + 944784 * s := by
      rw [T_odd (by omega)]; omega
    have h8 : T (804545 + 944784 * s) = 1206818 + 1417176 * s := by
      rw [T_odd (by omega)]; omega
    have h9 : T (1206818 + 1417176 * s) = 603409 + 708588 * s := by
      rw [T_even (by omega)]; omega
    have h10 : T (603409 + 708588 * s) = 905114 + 1062882 * s := by
      rw [T_odd (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
    rfl

/-- Merger class `u = 3527 mod 4096`, meeting at clock 11. -/
theorem merger5_u3527 (s : ℕ) :
    T^[ 11] (1 + 243 * (3527 + 4096 * s)) = 101693 + 118098 * s ∧
    T^[ 11] (2 + 729 * (3527 + 4096 * s)) = 101693 + 118098 * s := by
  constructor
  · show T^[ 11] (1 + 243 * (3527 + 4096 * s)) = 101693 + 118098 * s
    have hstart : (1 + 243 * (3527 + 4096 * s)) = 857062 + 995328 * s := by ring
    rw [hstart]
    have h0 : T (857062 + 995328 * s) = 428531 + 497664 * s := by
      rw [T_even (by omega)]; omega
    have h1 : T (428531 + 497664 * s) = 642797 + 746496 * s := by
      rw [T_odd (by omega)]; omega
    have h2 : T (642797 + 746496 * s) = 964196 + 1119744 * s := by
      rw [T_odd (by omega)]; omega
    have h3 : T (964196 + 1119744 * s) = 482098 + 559872 * s := by
      rw [T_even (by omega)]; omega
    have h4 : T (482098 + 559872 * s) = 241049 + 279936 * s := by
      rw [T_even (by omega)]; omega
    have h5 : T (241049 + 279936 * s) = 361574 + 419904 * s := by
      rw [T_odd (by omega)]; omega
    have h6 : T (361574 + 419904 * s) = 180787 + 209952 * s := by
      rw [T_even (by omega)]; omega
    have h7 : T (180787 + 209952 * s) = 271181 + 314928 * s := by
      rw [T_odd (by omega)]; omega
    have h8 : T (271181 + 314928 * s) = 406772 + 472392 * s := by
      rw [T_odd (by omega)]; omega
    have h9 : T (406772 + 472392 * s) = 203386 + 236196 * s := by
      rw [T_even (by omega)]; omega
    have h10 : T (203386 + 236196 * s) = 101693 + 118098 * s := by
      rw [T_even (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
    rfl
  · show T^[ 11] (2 + 729 * (3527 + 4096 * s)) = 101693 + 118098 * s
    have hstart : (2 + 729 * (3527 + 4096 * s)) = 2571185 + 2985984 * s := by ring
    rw [hstart]
    have h0 : T (2571185 + 2985984 * s) = 3856778 + 4478976 * s := by
      rw [T_odd (by omega)]; omega
    have h1 : T (3856778 + 4478976 * s) = 1928389 + 2239488 * s := by
      rw [T_even (by omega)]; omega
    have h2 : T (1928389 + 2239488 * s) = 2892584 + 3359232 * s := by
      rw [T_odd (by omega)]; omega
    have h3 : T (2892584 + 3359232 * s) = 1446292 + 1679616 * s := by
      rw [T_even (by omega)]; omega
    have h4 : T (1446292 + 1679616 * s) = 723146 + 839808 * s := by
      rw [T_even (by omega)]; omega
    have h5 : T (723146 + 839808 * s) = 361573 + 419904 * s := by
      rw [T_even (by omega)]; omega
    have h6 : T (361573 + 419904 * s) = 542360 + 629856 * s := by
      rw [T_odd (by omega)]; omega
    have h7 : T (542360 + 629856 * s) = 271180 + 314928 * s := by
      rw [T_even (by omega)]; omega
    have h8 : T (271180 + 314928 * s) = 135590 + 157464 * s := by
      rw [T_even (by omega)]; omega
    have h9 : T (135590 + 157464 * s) = 67795 + 78732 * s := by
      rw [T_even (by omega)]; omega
    have h10 : T (67795 + 78732 * s) = 101693 + 118098 * s := by
      rw [T_odd (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
    rfl

/-- Merger class `u = 3748 mod 4096`, meeting at clock 11. -/
theorem merger5_u3748 (s : ℕ) :
    T^[ 11] (1 + 243 * (3748 + 4096 * s)) = 108065 + 118098 * s ∧
    T^[ 11] (2 + 729 * (3748 + 4096 * s)) = 108065 + 118098 * s := by
  constructor
  · show T^[ 11] (1 + 243 * (3748 + 4096 * s)) = 108065 + 118098 * s
    have hstart : (1 + 243 * (3748 + 4096 * s)) = 910765 + 995328 * s := by ring
    rw [hstart]
    have h0 : T (910765 + 995328 * s) = 1366148 + 1492992 * s := by
      rw [T_odd (by omega)]; omega
    have h1 : T (1366148 + 1492992 * s) = 683074 + 746496 * s := by
      rw [T_even (by omega)]; omega
    have h2 : T (683074 + 746496 * s) = 341537 + 373248 * s := by
      rw [T_even (by omega)]; omega
    have h3 : T (341537 + 373248 * s) = 512306 + 559872 * s := by
      rw [T_odd (by omega)]; omega
    have h4 : T (512306 + 559872 * s) = 256153 + 279936 * s := by
      rw [T_even (by omega)]; omega
    have h5 : T (256153 + 279936 * s) = 384230 + 419904 * s := by
      rw [T_odd (by omega)]; omega
    have h6 : T (384230 + 419904 * s) = 192115 + 209952 * s := by
      rw [T_even (by omega)]; omega
    have h7 : T (192115 + 209952 * s) = 288173 + 314928 * s := by
      rw [T_odd (by omega)]; omega
    have h8 : T (288173 + 314928 * s) = 432260 + 472392 * s := by
      rw [T_odd (by omega)]; omega
    have h9 : T (432260 + 472392 * s) = 216130 + 236196 * s := by
      rw [T_even (by omega)]; omega
    have h10 : T (216130 + 236196 * s) = 108065 + 118098 * s := by
      rw [T_even (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
    rfl
  · show T^[ 11] (2 + 729 * (3748 + 4096 * s)) = 108065 + 118098 * s
    have hstart : (2 + 729 * (3748 + 4096 * s)) = 2732294 + 2985984 * s := by ring
    rw [hstart]
    have h0 : T (2732294 + 2985984 * s) = 1366147 + 1492992 * s := by
      rw [T_even (by omega)]; omega
    have h1 : T (1366147 + 1492992 * s) = 2049221 + 2239488 * s := by
      rw [T_odd (by omega)]; omega
    have h2 : T (2049221 + 2239488 * s) = 3073832 + 3359232 * s := by
      rw [T_odd (by omega)]; omega
    have h3 : T (3073832 + 3359232 * s) = 1536916 + 1679616 * s := by
      rw [T_even (by omega)]; omega
    have h4 : T (1536916 + 1679616 * s) = 768458 + 839808 * s := by
      rw [T_even (by omega)]; omega
    have h5 : T (768458 + 839808 * s) = 384229 + 419904 * s := by
      rw [T_even (by omega)]; omega
    have h6 : T (384229 + 419904 * s) = 576344 + 629856 * s := by
      rw [T_odd (by omega)]; omega
    have h7 : T (576344 + 629856 * s) = 288172 + 314928 * s := by
      rw [T_even (by omega)]; omega
    have h8 : T (288172 + 314928 * s) = 144086 + 157464 * s := by
      rw [T_even (by omega)]; omega
    have h9 : T (144086 + 157464 * s) = 72043 + 78732 * s := by
      rw [T_even (by omega)]; omega
    have h10 : T (72043 + 78732 * s) = 108065 + 118098 * s := by
      rw [T_odd (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
    rfl

/-- Merger class `u = 7 mod 4096`, meeting at clock 12. -/
theorem merger5_u7 (s : ℕ) :
    T^[ 12] (1 + 243 * (7 + 4096 * s)) = 911 + 531441 * s ∧
    T^[ 12] (2 + 729 * (7 + 4096 * s)) = 911 + 531441 * s := by
  constructor
  · show T^[ 12] (1 + 243 * (7 + 4096 * s)) = 911 + 531441 * s
    have hstart : (1 + 243 * (7 + 4096 * s)) = 1702 + 995328 * s := by ring
    rw [hstart]
    have h0 : T (1702 + 995328 * s) = 851 + 497664 * s := by
      rw [T_even (by omega)]; omega
    have h1 : T (851 + 497664 * s) = 1277 + 746496 * s := by
      rw [T_odd (by omega)]; omega
    have h2 : T (1277 + 746496 * s) = 1916 + 1119744 * s := by
      rw [T_odd (by omega)]; omega
    have h3 : T (1916 + 1119744 * s) = 958 + 559872 * s := by
      rw [T_even (by omega)]; omega
    have h4 : T (958 + 559872 * s) = 479 + 279936 * s := by
      rw [T_even (by omega)]; omega
    have h5 : T (479 + 279936 * s) = 719 + 419904 * s := by
      rw [T_odd (by omega)]; omega
    have h6 : T (719 + 419904 * s) = 1079 + 629856 * s := by
      rw [T_odd (by omega)]; omega
    have h7 : T (1079 + 629856 * s) = 1619 + 944784 * s := by
      rw [T_odd (by omega)]; omega
    have h8 : T (1619 + 944784 * s) = 2429 + 1417176 * s := by
      rw [T_odd (by omega)]; omega
    have h9 : T (2429 + 1417176 * s) = 3644 + 2125764 * s := by
      rw [T_odd (by omega)]; omega
    have h10 : T (3644 + 2125764 * s) = 1822 + 1062882 * s := by
      rw [T_even (by omega)]; omega
    have h11 : T (1822 + 1062882 * s) = 911 + 531441 * s := by
      rw [T_even (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]
    rfl
  · show T^[ 12] (2 + 729 * (7 + 4096 * s)) = 911 + 531441 * s
    have hstart : (2 + 729 * (7 + 4096 * s)) = 5105 + 2985984 * s := by ring
    rw [hstart]
    have h0 : T (5105 + 2985984 * s) = 7658 + 4478976 * s := by
      rw [T_odd (by omega)]; omega
    have h1 : T (7658 + 4478976 * s) = 3829 + 2239488 * s := by
      rw [T_even (by omega)]; omega
    have h2 : T (3829 + 2239488 * s) = 5744 + 3359232 * s := by
      rw [T_odd (by omega)]; omega
    have h3 : T (5744 + 3359232 * s) = 2872 + 1679616 * s := by
      rw [T_even (by omega)]; omega
    have h4 : T (2872 + 1679616 * s) = 1436 + 839808 * s := by
      rw [T_even (by omega)]; omega
    have h5 : T (1436 + 839808 * s) = 718 + 419904 * s := by
      rw [T_even (by omega)]; omega
    have h6 : T (718 + 419904 * s) = 359 + 209952 * s := by
      rw [T_even (by omega)]; omega
    have h7 : T (359 + 209952 * s) = 539 + 314928 * s := by
      rw [T_odd (by omega)]; omega
    have h8 : T (539 + 314928 * s) = 809 + 472392 * s := by
      rw [T_odd (by omega)]; omega
    have h9 : T (809 + 472392 * s) = 1214 + 708588 * s := by
      rw [T_odd (by omega)]; omega
    have h10 : T (1214 + 708588 * s) = 607 + 354294 * s := by
      rw [T_even (by omega)]; omega
    have h11 : T (607 + 354294 * s) = 911 + 531441 * s := by
      rw [T_odd (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]
    rfl

/-- Merger class `u = 164 mod 4096`, meeting at clock 12. -/
theorem merger5_u164 (s : ℕ) :
    T^[ 12] (1 + 243 * (164 + 4096 * s)) = 7094 + 177147 * s ∧
    T^[ 12] (2 + 729 * (164 + 4096 * s)) = 7094 + 177147 * s := by
  constructor
  · show T^[ 12] (1 + 243 * (164 + 4096 * s)) = 7094 + 177147 * s
    have hstart : (1 + 243 * (164 + 4096 * s)) = 39853 + 995328 * s := by ring
    rw [hstart]
    have h0 : T (39853 + 995328 * s) = 59780 + 1492992 * s := by
      rw [T_odd (by omega)]; omega
    have h1 : T (59780 + 1492992 * s) = 29890 + 746496 * s := by
      rw [T_even (by omega)]; omega
    have h2 : T (29890 + 746496 * s) = 14945 + 373248 * s := by
      rw [T_even (by omega)]; omega
    have h3 : T (14945 + 373248 * s) = 22418 + 559872 * s := by
      rw [T_odd (by omega)]; omega
    have h4 : T (22418 + 559872 * s) = 11209 + 279936 * s := by
      rw [T_even (by omega)]; omega
    have h5 : T (11209 + 279936 * s) = 16814 + 419904 * s := by
      rw [T_odd (by omega)]; omega
    have h6 : T (16814 + 419904 * s) = 8407 + 209952 * s := by
      rw [T_even (by omega)]; omega
    have h7 : T (8407 + 209952 * s) = 12611 + 314928 * s := by
      rw [T_odd (by omega)]; omega
    have h8 : T (12611 + 314928 * s) = 18917 + 472392 * s := by
      rw [T_odd (by omega)]; omega
    have h9 : T (18917 + 472392 * s) = 28376 + 708588 * s := by
      rw [T_odd (by omega)]; omega
    have h10 : T (28376 + 708588 * s) = 14188 + 354294 * s := by
      rw [T_even (by omega)]; omega
    have h11 : T (14188 + 354294 * s) = 7094 + 177147 * s := by
      rw [T_even (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]
    rfl
  · show T^[ 12] (2 + 729 * (164 + 4096 * s)) = 7094 + 177147 * s
    have hstart : (2 + 729 * (164 + 4096 * s)) = 119558 + 2985984 * s := by ring
    rw [hstart]
    have h0 : T (119558 + 2985984 * s) = 59779 + 1492992 * s := by
      rw [T_even (by omega)]; omega
    have h1 : T (59779 + 1492992 * s) = 89669 + 2239488 * s := by
      rw [T_odd (by omega)]; omega
    have h2 : T (89669 + 2239488 * s) = 134504 + 3359232 * s := by
      rw [T_odd (by omega)]; omega
    have h3 : T (134504 + 3359232 * s) = 67252 + 1679616 * s := by
      rw [T_even (by omega)]; omega
    have h4 : T (67252 + 1679616 * s) = 33626 + 839808 * s := by
      rw [T_even (by omega)]; omega
    have h5 : T (33626 + 839808 * s) = 16813 + 419904 * s := by
      rw [T_even (by omega)]; omega
    have h6 : T (16813 + 419904 * s) = 25220 + 629856 * s := by
      rw [T_odd (by omega)]; omega
    have h7 : T (25220 + 629856 * s) = 12610 + 314928 * s := by
      rw [T_even (by omega)]; omega
    have h8 : T (12610 + 314928 * s) = 6305 + 157464 * s := by
      rw [T_even (by omega)]; omega
    have h9 : T (6305 + 157464 * s) = 9458 + 236196 * s := by
      rw [T_odd (by omega)]; omega
    have h10 : T (9458 + 236196 * s) = 4729 + 118098 * s := by
      rw [T_even (by omega)]; omega
    have h11 : T (4729 + 118098 * s) = 7094 + 177147 * s := by
      rw [T_odd (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]
    rfl

/-- Merger class `u = 228 mod 4096`, meeting at clock 12. -/
theorem merger5_u228 (s : ℕ) :
    T^[ 12] (1 + 243 * (228 + 4096 * s)) = 29585 + 531441 * s ∧
    T^[ 12] (2 + 729 * (228 + 4096 * s)) = 29585 + 531441 * s := by
  constructor
  · show T^[ 12] (1 + 243 * (228 + 4096 * s)) = 29585 + 531441 * s
    have hstart : (1 + 243 * (228 + 4096 * s)) = 55405 + 995328 * s := by ring
    rw [hstart]
    have h0 : T (55405 + 995328 * s) = 83108 + 1492992 * s := by
      rw [T_odd (by omega)]; omega
    have h1 : T (83108 + 1492992 * s) = 41554 + 746496 * s := by
      rw [T_even (by omega)]; omega
    have h2 : T (41554 + 746496 * s) = 20777 + 373248 * s := by
      rw [T_even (by omega)]; omega
    have h3 : T (20777 + 373248 * s) = 31166 + 559872 * s := by
      rw [T_odd (by omega)]; omega
    have h4 : T (31166 + 559872 * s) = 15583 + 279936 * s := by
      rw [T_even (by omega)]; omega
    have h5 : T (15583 + 279936 * s) = 23375 + 419904 * s := by
      rw [T_odd (by omega)]; omega
    have h6 : T (23375 + 419904 * s) = 35063 + 629856 * s := by
      rw [T_odd (by omega)]; omega
    have h7 : T (35063 + 629856 * s) = 52595 + 944784 * s := by
      rw [T_odd (by omega)]; omega
    have h8 : T (52595 + 944784 * s) = 78893 + 1417176 * s := by
      rw [T_odd (by omega)]; omega
    have h9 : T (78893 + 1417176 * s) = 118340 + 2125764 * s := by
      rw [T_odd (by omega)]; omega
    have h10 : T (118340 + 2125764 * s) = 59170 + 1062882 * s := by
      rw [T_even (by omega)]; omega
    have h11 : T (59170 + 1062882 * s) = 29585 + 531441 * s := by
      rw [T_even (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]
    rfl
  · show T^[ 12] (2 + 729 * (228 + 4096 * s)) = 29585 + 531441 * s
    have hstart : (2 + 729 * (228 + 4096 * s)) = 166214 + 2985984 * s := by ring
    rw [hstart]
    have h0 : T (166214 + 2985984 * s) = 83107 + 1492992 * s := by
      rw [T_even (by omega)]; omega
    have h1 : T (83107 + 1492992 * s) = 124661 + 2239488 * s := by
      rw [T_odd (by omega)]; omega
    have h2 : T (124661 + 2239488 * s) = 186992 + 3359232 * s := by
      rw [T_odd (by omega)]; omega
    have h3 : T (186992 + 3359232 * s) = 93496 + 1679616 * s := by
      rw [T_even (by omega)]; omega
    have h4 : T (93496 + 1679616 * s) = 46748 + 839808 * s := by
      rw [T_even (by omega)]; omega
    have h5 : T (46748 + 839808 * s) = 23374 + 419904 * s := by
      rw [T_even (by omega)]; omega
    have h6 : T (23374 + 419904 * s) = 11687 + 209952 * s := by
      rw [T_even (by omega)]; omega
    have h7 : T (11687 + 209952 * s) = 17531 + 314928 * s := by
      rw [T_odd (by omega)]; omega
    have h8 : T (17531 + 314928 * s) = 26297 + 472392 * s := by
      rw [T_odd (by omega)]; omega
    have h9 : T (26297 + 472392 * s) = 39446 + 708588 * s := by
      rw [T_odd (by omega)]; omega
    have h10 : T (39446 + 708588 * s) = 19723 + 354294 * s := by
      rw [T_even (by omega)]; omega
    have h11 : T (19723 + 354294 * s) = 29585 + 531441 * s := by
      rw [T_odd (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]
    rfl

/-- Merger class `u = 282 mod 4096`, meeting at clock 12. -/
theorem merger5_u282 (s : ℕ) :
    T^[ 12] (1 + 243 * (282 + 4096 * s)) = 12197 + 177147 * s ∧
    T^[ 12] (2 + 729 * (282 + 4096 * s)) = 12197 + 177147 * s := by
  constructor
  · show T^[ 12] (1 + 243 * (282 + 4096 * s)) = 12197 + 177147 * s
    have hstart : (1 + 243 * (282 + 4096 * s)) = 68527 + 995328 * s := by ring
    rw [hstart]
    have h0 : T (68527 + 995328 * s) = 102791 + 1492992 * s := by
      rw [T_odd (by omega)]; omega
    have h1 : T (102791 + 1492992 * s) = 154187 + 2239488 * s := by
      rw [T_odd (by omega)]; omega
    have h2 : T (154187 + 2239488 * s) = 231281 + 3359232 * s := by
      rw [T_odd (by omega)]; omega
    have h3 : T (231281 + 3359232 * s) = 346922 + 5038848 * s := by
      rw [T_odd (by omega)]; omega
    have h4 : T (346922 + 5038848 * s) = 173461 + 2519424 * s := by
      rw [T_even (by omega)]; omega
    have h5 : T (173461 + 2519424 * s) = 260192 + 3779136 * s := by
      rw [T_odd (by omega)]; omega
    have h6 : T (260192 + 3779136 * s) = 130096 + 1889568 * s := by
      rw [T_even (by omega)]; omega
    have h7 : T (130096 + 1889568 * s) = 65048 + 944784 * s := by
      rw [T_even (by omega)]; omega
    have h8 : T (65048 + 944784 * s) = 32524 + 472392 * s := by
      rw [T_even (by omega)]; omega
    have h9 : T (32524 + 472392 * s) = 16262 + 236196 * s := by
      rw [T_even (by omega)]; omega
    have h10 : T (16262 + 236196 * s) = 8131 + 118098 * s := by
      rw [T_even (by omega)]; omega
    have h11 : T (8131 + 118098 * s) = 12197 + 177147 * s := by
      rw [T_odd (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]
    rfl
  · show T^[ 12] (2 + 729 * (282 + 4096 * s)) = 12197 + 177147 * s
    have hstart : (2 + 729 * (282 + 4096 * s)) = 205580 + 2985984 * s := by ring
    rw [hstart]
    have h0 : T (205580 + 2985984 * s) = 102790 + 1492992 * s := by
      rw [T_even (by omega)]; omega
    have h1 : T (102790 + 1492992 * s) = 51395 + 746496 * s := by
      rw [T_even (by omega)]; omega
    have h2 : T (51395 + 746496 * s) = 77093 + 1119744 * s := by
      rw [T_odd (by omega)]; omega
    have h3 : T (77093 + 1119744 * s) = 115640 + 1679616 * s := by
      rw [T_odd (by omega)]; omega
    have h4 : T (115640 + 1679616 * s) = 57820 + 839808 * s := by
      rw [T_even (by omega)]; omega
    have h5 : T (57820 + 839808 * s) = 28910 + 419904 * s := by
      rw [T_even (by omega)]; omega
    have h6 : T (28910 + 419904 * s) = 14455 + 209952 * s := by
      rw [T_even (by omega)]; omega
    have h7 : T (14455 + 209952 * s) = 21683 + 314928 * s := by
      rw [T_odd (by omega)]; omega
    have h8 : T (21683 + 314928 * s) = 32525 + 472392 * s := by
      rw [T_odd (by omega)]; omega
    have h9 : T (32525 + 472392 * s) = 48788 + 708588 * s := by
      rw [T_odd (by omega)]; omega
    have h10 : T (48788 + 708588 * s) = 24394 + 354294 * s := by
      rw [T_even (by omega)]; omega
    have h11 : T (24394 + 354294 * s) = 12197 + 177147 * s := by
      rw [T_even (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]
    rfl

/-- Merger class `u = 419 mod 4096`, meeting at clock 12. -/
theorem merger5_u419 (s : ℕ) :
    T^[ 12] (1 + 243 * (419 + 4096 * s)) = 6041 + 59049 * s ∧
    T^[ 12] (2 + 729 * (419 + 4096 * s)) = 6041 + 59049 * s := by
  constructor
  · show T^[ 12] (1 + 243 * (419 + 4096 * s)) = 6041 + 59049 * s
    have hstart : (1 + 243 * (419 + 4096 * s)) = 101818 + 995328 * s := by ring
    rw [hstart]
    have h0 : T (101818 + 995328 * s) = 50909 + 497664 * s := by
      rw [T_even (by omega)]; omega
    have h1 : T (50909 + 497664 * s) = 76364 + 746496 * s := by
      rw [T_odd (by omega)]; omega
    have h2 : T (76364 + 746496 * s) = 38182 + 373248 * s := by
      rw [T_even (by omega)]; omega
    have h3 : T (38182 + 373248 * s) = 19091 + 186624 * s := by
      rw [T_even (by omega)]; omega
    have h4 : T (19091 + 186624 * s) = 28637 + 279936 * s := by
      rw [T_odd (by omega)]; omega
    have h5 : T (28637 + 279936 * s) = 42956 + 419904 * s := by
      rw [T_odd (by omega)]; omega
    have h6 : T (42956 + 419904 * s) = 21478 + 209952 * s := by
      rw [T_even (by omega)]; omega
    have h7 : T (21478 + 209952 * s) = 10739 + 104976 * s := by
      rw [T_even (by omega)]; omega
    have h8 : T (10739 + 104976 * s) = 16109 + 157464 * s := by
      rw [T_odd (by omega)]; omega
    have h9 : T (16109 + 157464 * s) = 24164 + 236196 * s := by
      rw [T_odd (by omega)]; omega
    have h10 : T (24164 + 236196 * s) = 12082 + 118098 * s := by
      rw [T_even (by omega)]; omega
    have h11 : T (12082 + 118098 * s) = 6041 + 59049 * s := by
      rw [T_even (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]
    rfl
  · show T^[ 12] (2 + 729 * (419 + 4096 * s)) = 6041 + 59049 * s
    have hstart : (2 + 729 * (419 + 4096 * s)) = 305453 + 2985984 * s := by ring
    rw [hstart]
    have h0 : T (305453 + 2985984 * s) = 458180 + 4478976 * s := by
      rw [T_odd (by omega)]; omega
    have h1 : T (458180 + 4478976 * s) = 229090 + 2239488 * s := by
      rw [T_even (by omega)]; omega
    have h2 : T (229090 + 2239488 * s) = 114545 + 1119744 * s := by
      rw [T_even (by omega)]; omega
    have h3 : T (114545 + 1119744 * s) = 171818 + 1679616 * s := by
      rw [T_odd (by omega)]; omega
    have h4 : T (171818 + 1679616 * s) = 85909 + 839808 * s := by
      rw [T_even (by omega)]; omega
    have h5 : T (85909 + 839808 * s) = 128864 + 1259712 * s := by
      rw [T_odd (by omega)]; omega
    have h6 : T (128864 + 1259712 * s) = 64432 + 629856 * s := by
      rw [T_even (by omega)]; omega
    have h7 : T (64432 + 629856 * s) = 32216 + 314928 * s := by
      rw [T_even (by omega)]; omega
    have h8 : T (32216 + 314928 * s) = 16108 + 157464 * s := by
      rw [T_even (by omega)]; omega
    have h9 : T (16108 + 157464 * s) = 8054 + 78732 * s := by
      rw [T_even (by omega)]; omega
    have h10 : T (8054 + 78732 * s) = 4027 + 39366 * s := by
      rw [T_even (by omega)]; omega
    have h11 : T (4027 + 39366 * s) = 6041 + 59049 * s := by
      rw [T_odd (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]
    rfl

/-- Merger class `u = 431 mod 4096`, meeting at clock 12. -/
theorem merger5_u431 (s : ℕ) :
    T^[ 12] (1 + 243 * (431 + 4096 * s)) = 18641 + 177147 * s ∧
    T^[ 12] (2 + 729 * (431 + 4096 * s)) = 18641 + 177147 * s := by
  constructor
  · show T^[ 12] (1 + 243 * (431 + 4096 * s)) = 18641 + 177147 * s
    have hstart : (1 + 243 * (431 + 4096 * s)) = 104734 + 995328 * s := by ring
    rw [hstart]
    have h0 : T (104734 + 995328 * s) = 52367 + 497664 * s := by
      rw [T_even (by omega)]; omega
    have h1 : T (52367 + 497664 * s) = 78551 + 746496 * s := by
      rw [T_odd (by omega)]; omega
    have h2 : T (78551 + 746496 * s) = 117827 + 1119744 * s := by
      rw [T_odd (by omega)]; omega
    have h3 : T (117827 + 1119744 * s) = 176741 + 1679616 * s := by
      rw [T_odd (by omega)]; omega
    have h4 : T (176741 + 1679616 * s) = 265112 + 2519424 * s := by
      rw [T_odd (by omega)]; omega
    have h5 : T (265112 + 2519424 * s) = 132556 + 1259712 * s := by
      rw [T_even (by omega)]; omega
    have h6 : T (132556 + 1259712 * s) = 66278 + 629856 * s := by
      rw [T_even (by omega)]; omega
    have h7 : T (66278 + 629856 * s) = 33139 + 314928 * s := by
      rw [T_even (by omega)]; omega
    have h8 : T (33139 + 314928 * s) = 49709 + 472392 * s := by
      rw [T_odd (by omega)]; omega
    have h9 : T (49709 + 472392 * s) = 74564 + 708588 * s := by
      rw [T_odd (by omega)]; omega
    have h10 : T (74564 + 708588 * s) = 37282 + 354294 * s := by
      rw [T_even (by omega)]; omega
    have h11 : T (37282 + 354294 * s) = 18641 + 177147 * s := by
      rw [T_even (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]
    rfl
  · show T^[ 12] (2 + 729 * (431 + 4096 * s)) = 18641 + 177147 * s
    have hstart : (2 + 729 * (431 + 4096 * s)) = 314201 + 2985984 * s := by ring
    rw [hstart]
    have h0 : T (314201 + 2985984 * s) = 471302 + 4478976 * s := by
      rw [T_odd (by omega)]; omega
    have h1 : T (471302 + 4478976 * s) = 235651 + 2239488 * s := by
      rw [T_even (by omega)]; omega
    have h2 : T (235651 + 2239488 * s) = 353477 + 3359232 * s := by
      rw [T_odd (by omega)]; omega
    have h3 : T (353477 + 3359232 * s) = 530216 + 5038848 * s := by
      rw [T_odd (by omega)]; omega
    have h4 : T (530216 + 5038848 * s) = 265108 + 2519424 * s := by
      rw [T_even (by omega)]; omega
    have h5 : T (265108 + 2519424 * s) = 132554 + 1259712 * s := by
      rw [T_even (by omega)]; omega
    have h6 : T (132554 + 1259712 * s) = 66277 + 629856 * s := by
      rw [T_even (by omega)]; omega
    have h7 : T (66277 + 629856 * s) = 99416 + 944784 * s := by
      rw [T_odd (by omega)]; omega
    have h8 : T (99416 + 944784 * s) = 49708 + 472392 * s := by
      rw [T_even (by omega)]; omega
    have h9 : T (49708 + 472392 * s) = 24854 + 236196 * s := by
      rw [T_even (by omega)]; omega
    have h10 : T (24854 + 236196 * s) = 12427 + 118098 * s := by
      rw [T_even (by omega)]; omega
    have h11 : T (12427 + 118098 * s) = 18641 + 177147 * s := by
      rw [T_odd (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]
    rfl

/-- Merger class `u = 606 mod 4096`, meeting at clock 12. -/
theorem merger5_u606 (s : ℕ) :
    T^[ 12] (1 + 243 * (606 + 4096 * s)) = 26210 + 177147 * s ∧
    T^[ 12] (2 + 729 * (606 + 4096 * s)) = 26210 + 177147 * s := by
  constructor
  · show T^[ 12] (1 + 243 * (606 + 4096 * s)) = 26210 + 177147 * s
    have hstart : (1 + 243 * (606 + 4096 * s)) = 147259 + 995328 * s := by ring
    rw [hstart]
    have h0 : T (147259 + 995328 * s) = 220889 + 1492992 * s := by
      rw [T_odd (by omega)]; omega
    have h1 : T (220889 + 1492992 * s) = 331334 + 2239488 * s := by
      rw [T_odd (by omega)]; omega
    have h2 : T (331334 + 2239488 * s) = 165667 + 1119744 * s := by
      rw [T_even (by omega)]; omega
    have h3 : T (165667 + 1119744 * s) = 248501 + 1679616 * s := by
      rw [T_odd (by omega)]; omega
    have h4 : T (248501 + 1679616 * s) = 372752 + 2519424 * s := by
      rw [T_odd (by omega)]; omega
    have h5 : T (372752 + 2519424 * s) = 186376 + 1259712 * s := by
      rw [T_even (by omega)]; omega
    have h6 : T (186376 + 1259712 * s) = 93188 + 629856 * s := by
      rw [T_even (by omega)]; omega
    have h7 : T (93188 + 629856 * s) = 46594 + 314928 * s := by
      rw [T_even (by omega)]; omega
    have h8 : T (46594 + 314928 * s) = 23297 + 157464 * s := by
      rw [T_even (by omega)]; omega
    have h9 : T (23297 + 157464 * s) = 34946 + 236196 * s := by
      rw [T_odd (by omega)]; omega
    have h10 : T (34946 + 236196 * s) = 17473 + 118098 * s := by
      rw [T_even (by omega)]; omega
    have h11 : T (17473 + 118098 * s) = 26210 + 177147 * s := by
      rw [T_odd (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]
    rfl
  · show T^[ 12] (2 + 729 * (606 + 4096 * s)) = 26210 + 177147 * s
    have hstart : (2 + 729 * (606 + 4096 * s)) = 441776 + 2985984 * s := by ring
    rw [hstart]
    have h0 : T (441776 + 2985984 * s) = 220888 + 1492992 * s := by
      rw [T_even (by omega)]; omega
    have h1 : T (220888 + 1492992 * s) = 110444 + 746496 * s := by
      rw [T_even (by omega)]; omega
    have h2 : T (110444 + 746496 * s) = 55222 + 373248 * s := by
      rw [T_even (by omega)]; omega
    have h3 : T (55222 + 373248 * s) = 27611 + 186624 * s := by
      rw [T_even (by omega)]; omega
    have h4 : T (27611 + 186624 * s) = 41417 + 279936 * s := by
      rw [T_odd (by omega)]; omega
    have h5 : T (41417 + 279936 * s) = 62126 + 419904 * s := by
      rw [T_odd (by omega)]; omega
    have h6 : T (62126 + 419904 * s) = 31063 + 209952 * s := by
      rw [T_even (by omega)]; omega
    have h7 : T (31063 + 209952 * s) = 46595 + 314928 * s := by
      rw [T_odd (by omega)]; omega
    have h8 : T (46595 + 314928 * s) = 69893 + 472392 * s := by
      rw [T_odd (by omega)]; omega
    have h9 : T (69893 + 472392 * s) = 104840 + 708588 * s := by
      rw [T_odd (by omega)]; omega
    have h10 : T (104840 + 708588 * s) = 52420 + 354294 * s := by
      rw [T_even (by omega)]; omega
    have h11 : T (52420 + 354294 * s) = 26210 + 177147 * s := by
      rw [T_even (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]
    rfl

/-- Merger class `u = 827 mod 4096`, meeting at clock 12. -/
theorem merger5_u827 (s : ℕ) :
    T^[ 12] (1 + 243 * (827 + 4096 * s)) = 35768 + 177147 * s ∧
    T^[ 12] (2 + 729 * (827 + 4096 * s)) = 35768 + 177147 * s := by
  constructor
  · show T^[ 12] (1 + 243 * (827 + 4096 * s)) = 35768 + 177147 * s
    have hstart : (1 + 243 * (827 + 4096 * s)) = 200962 + 995328 * s := by ring
    rw [hstart]
    have h0 : T (200962 + 995328 * s) = 100481 + 497664 * s := by
      rw [T_even (by omega)]; omega
    have h1 : T (100481 + 497664 * s) = 150722 + 746496 * s := by
      rw [T_odd (by omega)]; omega
    have h2 : T (150722 + 746496 * s) = 75361 + 373248 * s := by
      rw [T_even (by omega)]; omega
    have h3 : T (75361 + 373248 * s) = 113042 + 559872 * s := by
      rw [T_odd (by omega)]; omega
    have h4 : T (113042 + 559872 * s) = 56521 + 279936 * s := by
      rw [T_even (by omega)]; omega
    have h5 : T (56521 + 279936 * s) = 84782 + 419904 * s := by
      rw [T_odd (by omega)]; omega
    have h6 : T (84782 + 419904 * s) = 42391 + 209952 * s := by
      rw [T_even (by omega)]; omega
    have h7 : T (42391 + 209952 * s) = 63587 + 314928 * s := by
      rw [T_odd (by omega)]; omega
    have h8 : T (63587 + 314928 * s) = 95381 + 472392 * s := by
      rw [T_odd (by omega)]; omega
    have h9 : T (95381 + 472392 * s) = 143072 + 708588 * s := by
      rw [T_odd (by omega)]; omega
    have h10 : T (143072 + 708588 * s) = 71536 + 354294 * s := by
      rw [T_even (by omega)]; omega
    have h11 : T (71536 + 354294 * s) = 35768 + 177147 * s := by
      rw [T_even (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]
    rfl
  · show T^[ 12] (2 + 729 * (827 + 4096 * s)) = 35768 + 177147 * s
    have hstart : (2 + 729 * (827 + 4096 * s)) = 602885 + 2985984 * s := by ring
    rw [hstart]
    have h0 : T (602885 + 2985984 * s) = 904328 + 4478976 * s := by
      rw [T_odd (by omega)]; omega
    have h1 : T (904328 + 4478976 * s) = 452164 + 2239488 * s := by
      rw [T_even (by omega)]; omega
    have h2 : T (452164 + 2239488 * s) = 226082 + 1119744 * s := by
      rw [T_even (by omega)]; omega
    have h3 : T (226082 + 1119744 * s) = 113041 + 559872 * s := by
      rw [T_even (by omega)]; omega
    have h4 : T (113041 + 559872 * s) = 169562 + 839808 * s := by
      rw [T_odd (by omega)]; omega
    have h5 : T (169562 + 839808 * s) = 84781 + 419904 * s := by
      rw [T_even (by omega)]; omega
    have h6 : T (84781 + 419904 * s) = 127172 + 629856 * s := by
      rw [T_odd (by omega)]; omega
    have h7 : T (127172 + 629856 * s) = 63586 + 314928 * s := by
      rw [T_even (by omega)]; omega
    have h8 : T (63586 + 314928 * s) = 31793 + 157464 * s := by
      rw [T_even (by omega)]; omega
    have h9 : T (31793 + 157464 * s) = 47690 + 236196 * s := by
      rw [T_odd (by omega)]; omega
    have h10 : T (47690 + 236196 * s) = 23845 + 118098 * s := by
      rw [T_even (by omega)]; omega
    have h11 : T (23845 + 118098 * s) = 35768 + 177147 * s := by
      rw [T_odd (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]
    rfl

/-- Merger class `u = 891 mod 4096`, meeting at clock 12. -/
theorem merger5_u891 (s : ℕ) :
    T^[ 12] (1 + 243 * (891 + 4096 * s)) = 115607 + 531441 * s ∧
    T^[ 12] (2 + 729 * (891 + 4096 * s)) = 115607 + 531441 * s := by
  constructor
  · show T^[ 12] (1 + 243 * (891 + 4096 * s)) = 115607 + 531441 * s
    have hstart : (1 + 243 * (891 + 4096 * s)) = 216514 + 995328 * s := by ring
    rw [hstart]
    have h0 : T (216514 + 995328 * s) = 108257 + 497664 * s := by
      rw [T_even (by omega)]; omega
    have h1 : T (108257 + 497664 * s) = 162386 + 746496 * s := by
      rw [T_odd (by omega)]; omega
    have h2 : T (162386 + 746496 * s) = 81193 + 373248 * s := by
      rw [T_even (by omega)]; omega
    have h3 : T (81193 + 373248 * s) = 121790 + 559872 * s := by
      rw [T_odd (by omega)]; omega
    have h4 : T (121790 + 559872 * s) = 60895 + 279936 * s := by
      rw [T_even (by omega)]; omega
    have h5 : T (60895 + 279936 * s) = 91343 + 419904 * s := by
      rw [T_odd (by omega)]; omega
    have h6 : T (91343 + 419904 * s) = 137015 + 629856 * s := by
      rw [T_odd (by omega)]; omega
    have h7 : T (137015 + 629856 * s) = 205523 + 944784 * s := by
      rw [T_odd (by omega)]; omega
    have h8 : T (205523 + 944784 * s) = 308285 + 1417176 * s := by
      rw [T_odd (by omega)]; omega
    have h9 : T (308285 + 1417176 * s) = 462428 + 2125764 * s := by
      rw [T_odd (by omega)]; omega
    have h10 : T (462428 + 2125764 * s) = 231214 + 1062882 * s := by
      rw [T_even (by omega)]; omega
    have h11 : T (231214 + 1062882 * s) = 115607 + 531441 * s := by
      rw [T_even (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]
    rfl
  · show T^[ 12] (2 + 729 * (891 + 4096 * s)) = 115607 + 531441 * s
    have hstart : (2 + 729 * (891 + 4096 * s)) = 649541 + 2985984 * s := by ring
    rw [hstart]
    have h0 : T (649541 + 2985984 * s) = 974312 + 4478976 * s := by
      rw [T_odd (by omega)]; omega
    have h1 : T (974312 + 4478976 * s) = 487156 + 2239488 * s := by
      rw [T_even (by omega)]; omega
    have h2 : T (487156 + 2239488 * s) = 243578 + 1119744 * s := by
      rw [T_even (by omega)]; omega
    have h3 : T (243578 + 1119744 * s) = 121789 + 559872 * s := by
      rw [T_even (by omega)]; omega
    have h4 : T (121789 + 559872 * s) = 182684 + 839808 * s := by
      rw [T_odd (by omega)]; omega
    have h5 : T (182684 + 839808 * s) = 91342 + 419904 * s := by
      rw [T_even (by omega)]; omega
    have h6 : T (91342 + 419904 * s) = 45671 + 209952 * s := by
      rw [T_even (by omega)]; omega
    have h7 : T (45671 + 209952 * s) = 68507 + 314928 * s := by
      rw [T_odd (by omega)]; omega
    have h8 : T (68507 + 314928 * s) = 102761 + 472392 * s := by
      rw [T_odd (by omega)]; omega
    have h9 : T (102761 + 472392 * s) = 154142 + 708588 * s := by
      rw [T_odd (by omega)]; omega
    have h10 : T (154142 + 708588 * s) = 77071 + 354294 * s := by
      rw [T_even (by omega)]; omega
    have h11 : T (77071 + 354294 * s) = 115607 + 531441 * s := by
      rw [T_odd (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]
    rfl

/-- Merger class `u = 896 mod 4096`, meeting at clock 12. -/
theorem merger5_u896 (s : ℕ) :
    T^[ 12] (1 + 243 * (896 + 4096 * s)) = 116255 + 531441 * s ∧
    T^[ 12] (2 + 729 * (896 + 4096 * s)) = 116255 + 531441 * s := by
  constructor
  · show T^[ 12] (1 + 243 * (896 + 4096 * s)) = 116255 + 531441 * s
    have hstart : (1 + 243 * (896 + 4096 * s)) = 217729 + 995328 * s := by ring
    rw [hstart]
    have h0 : T (217729 + 995328 * s) = 326594 + 1492992 * s := by
      rw [T_odd (by omega)]; omega
    have h1 : T (326594 + 1492992 * s) = 163297 + 746496 * s := by
      rw [T_even (by omega)]; omega
    have h2 : T (163297 + 746496 * s) = 244946 + 1119744 * s := by
      rw [T_odd (by omega)]; omega
    have h3 : T (244946 + 1119744 * s) = 122473 + 559872 * s := by
      rw [T_even (by omega)]; omega
    have h4 : T (122473 + 559872 * s) = 183710 + 839808 * s := by
      rw [T_odd (by omega)]; omega
    have h5 : T (183710 + 839808 * s) = 91855 + 419904 * s := by
      rw [T_even (by omega)]; omega
    have h6 : T (91855 + 419904 * s) = 137783 + 629856 * s := by
      rw [T_odd (by omega)]; omega
    have h7 : T (137783 + 629856 * s) = 206675 + 944784 * s := by
      rw [T_odd (by omega)]; omega
    have h8 : T (206675 + 944784 * s) = 310013 + 1417176 * s := by
      rw [T_odd (by omega)]; omega
    have h9 : T (310013 + 1417176 * s) = 465020 + 2125764 * s := by
      rw [T_odd (by omega)]; omega
    have h10 : T (465020 + 2125764 * s) = 232510 + 1062882 * s := by
      rw [T_even (by omega)]; omega
    have h11 : T (232510 + 1062882 * s) = 116255 + 531441 * s := by
      rw [T_even (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]
    rfl
  · show T^[ 12] (2 + 729 * (896 + 4096 * s)) = 116255 + 531441 * s
    have hstart : (2 + 729 * (896 + 4096 * s)) = 653186 + 2985984 * s := by ring
    rw [hstart]
    have h0 : T (653186 + 2985984 * s) = 326593 + 1492992 * s := by
      rw [T_even (by omega)]; omega
    have h1 : T (326593 + 1492992 * s) = 489890 + 2239488 * s := by
      rw [T_odd (by omega)]; omega
    have h2 : T (489890 + 2239488 * s) = 244945 + 1119744 * s := by
      rw [T_even (by omega)]; omega
    have h3 : T (244945 + 1119744 * s) = 367418 + 1679616 * s := by
      rw [T_odd (by omega)]; omega
    have h4 : T (367418 + 1679616 * s) = 183709 + 839808 * s := by
      rw [T_even (by omega)]; omega
    have h5 : T (183709 + 839808 * s) = 275564 + 1259712 * s := by
      rw [T_odd (by omega)]; omega
    have h6 : T (275564 + 1259712 * s) = 137782 + 629856 * s := by
      rw [T_even (by omega)]; omega
    have h7 : T (137782 + 629856 * s) = 68891 + 314928 * s := by
      rw [T_even (by omega)]; omega
    have h8 : T (68891 + 314928 * s) = 103337 + 472392 * s := by
      rw [T_odd (by omega)]; omega
    have h9 : T (103337 + 472392 * s) = 155006 + 708588 * s := by
      rw [T_odd (by omega)]; omega
    have h10 : T (155006 + 708588 * s) = 77503 + 354294 * s := by
      rw [T_even (by omega)]; omega
    have h11 : T (77503 + 354294 * s) = 116255 + 531441 * s := by
      rw [T_odd (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]
    rfl

/-- Merger class `u = 969 mod 4096`, meeting at clock 12. -/
theorem merger5_u969 (s : ℕ) :
    T^[ 12] (1 + 243 * (969 + 4096 * s)) = 13970 + 59049 * s ∧
    T^[ 12] (2 + 729 * (969 + 4096 * s)) = 13970 + 59049 * s := by
  constructor
  · show T^[ 12] (1 + 243 * (969 + 4096 * s)) = 13970 + 59049 * s
    have hstart : (1 + 243 * (969 + 4096 * s)) = 235468 + 995328 * s := by ring
    rw [hstart]
    have h0 : T (235468 + 995328 * s) = 117734 + 497664 * s := by
      rw [T_even (by omega)]; omega
    have h1 : T (117734 + 497664 * s) = 58867 + 248832 * s := by
      rw [T_even (by omega)]; omega
    have h2 : T (58867 + 248832 * s) = 88301 + 373248 * s := by
      rw [T_odd (by omega)]; omega
    have h3 : T (88301 + 373248 * s) = 132452 + 559872 * s := by
      rw [T_odd (by omega)]; omega
    have h4 : T (132452 + 559872 * s) = 66226 + 279936 * s := by
      rw [T_even (by omega)]; omega
    have h5 : T (66226 + 279936 * s) = 33113 + 139968 * s := by
      rw [T_even (by omega)]; omega
    have h6 : T (33113 + 139968 * s) = 49670 + 209952 * s := by
      rw [T_odd (by omega)]; omega
    have h7 : T (49670 + 209952 * s) = 24835 + 104976 * s := by
      rw [T_even (by omega)]; omega
    have h8 : T (24835 + 104976 * s) = 37253 + 157464 * s := by
      rw [T_odd (by omega)]; omega
    have h9 : T (37253 + 157464 * s) = 55880 + 236196 * s := by
      rw [T_odd (by omega)]; omega
    have h10 : T (55880 + 236196 * s) = 27940 + 118098 * s := by
      rw [T_even (by omega)]; omega
    have h11 : T (27940 + 118098 * s) = 13970 + 59049 * s := by
      rw [T_even (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]
    rfl
  · show T^[ 12] (2 + 729 * (969 + 4096 * s)) = 13970 + 59049 * s
    have hstart : (2 + 729 * (969 + 4096 * s)) = 706403 + 2985984 * s := by ring
    rw [hstart]
    have h0 : T (706403 + 2985984 * s) = 1059605 + 4478976 * s := by
      rw [T_odd (by omega)]; omega
    have h1 : T (1059605 + 4478976 * s) = 1589408 + 6718464 * s := by
      rw [T_odd (by omega)]; omega
    have h2 : T (1589408 + 6718464 * s) = 794704 + 3359232 * s := by
      rw [T_even (by omega)]; omega
    have h3 : T (794704 + 3359232 * s) = 397352 + 1679616 * s := by
      rw [T_even (by omega)]; omega
    have h4 : T (397352 + 1679616 * s) = 198676 + 839808 * s := by
      rw [T_even (by omega)]; omega
    have h5 : T (198676 + 839808 * s) = 99338 + 419904 * s := by
      rw [T_even (by omega)]; omega
    have h6 : T (99338 + 419904 * s) = 49669 + 209952 * s := by
      rw [T_even (by omega)]; omega
    have h7 : T (49669 + 209952 * s) = 74504 + 314928 * s := by
      rw [T_odd (by omega)]; omega
    have h8 : T (74504 + 314928 * s) = 37252 + 157464 * s := by
      rw [T_even (by omega)]; omega
    have h9 : T (37252 + 157464 * s) = 18626 + 78732 * s := by
      rw [T_even (by omega)]; omega
    have h10 : T (18626 + 78732 * s) = 9313 + 39366 * s := by
      rw [T_even (by omega)]; omega
    have h11 : T (9313 + 39366 * s) = 13970 + 59049 * s := by
      rw [T_odd (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]
    rfl

/-- Merger class `u = 1038 mod 4096`, meeting at clock 12. -/
theorem merger5_u1038 (s : ℕ) :
    T^[ 12] (1 + 243 * (1038 + 4096 * s)) = 44894 + 177147 * s ∧
    T^[ 12] (2 + 729 * (1038 + 4096 * s)) = 44894 + 177147 * s := by
  constructor
  · show T^[ 12] (1 + 243 * (1038 + 4096 * s)) = 44894 + 177147 * s
    have hstart : (1 + 243 * (1038 + 4096 * s)) = 252235 + 995328 * s := by ring
    rw [hstart]
    have h0 : T (252235 + 995328 * s) = 378353 + 1492992 * s := by
      rw [T_odd (by omega)]; omega
    have h1 : T (378353 + 1492992 * s) = 567530 + 2239488 * s := by
      rw [T_odd (by omega)]; omega
    have h2 : T (567530 + 2239488 * s) = 283765 + 1119744 * s := by
      rw [T_even (by omega)]; omega
    have h3 : T (283765 + 1119744 * s) = 425648 + 1679616 * s := by
      rw [T_odd (by omega)]; omega
    have h4 : T (425648 + 1679616 * s) = 212824 + 839808 * s := by
      rw [T_even (by omega)]; omega
    have h5 : T (212824 + 839808 * s) = 106412 + 419904 * s := by
      rw [T_even (by omega)]; omega
    have h6 : T (106412 + 419904 * s) = 53206 + 209952 * s := by
      rw [T_even (by omega)]; omega
    have h7 : T (53206 + 209952 * s) = 26603 + 104976 * s := by
      rw [T_even (by omega)]; omega
    have h8 : T (26603 + 104976 * s) = 39905 + 157464 * s := by
      rw [T_odd (by omega)]; omega
    have h9 : T (39905 + 157464 * s) = 59858 + 236196 * s := by
      rw [T_odd (by omega)]; omega
    have h10 : T (59858 + 236196 * s) = 29929 + 118098 * s := by
      rw [T_even (by omega)]; omega
    have h11 : T (29929 + 118098 * s) = 44894 + 177147 * s := by
      rw [T_odd (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]
    rfl
  · show T^[ 12] (2 + 729 * (1038 + 4096 * s)) = 44894 + 177147 * s
    have hstart : (2 + 729 * (1038 + 4096 * s)) = 756704 + 2985984 * s := by ring
    rw [hstart]
    have h0 : T (756704 + 2985984 * s) = 378352 + 1492992 * s := by
      rw [T_even (by omega)]; omega
    have h1 : T (378352 + 1492992 * s) = 189176 + 746496 * s := by
      rw [T_even (by omega)]; omega
    have h2 : T (189176 + 746496 * s) = 94588 + 373248 * s := by
      rw [T_even (by omega)]; omega
    have h3 : T (94588 + 373248 * s) = 47294 + 186624 * s := by
      rw [T_even (by omega)]; omega
    have h4 : T (47294 + 186624 * s) = 23647 + 93312 * s := by
      rw [T_even (by omega)]; omega
    have h5 : T (23647 + 93312 * s) = 35471 + 139968 * s := by
      rw [T_odd (by omega)]; omega
    have h6 : T (35471 + 139968 * s) = 53207 + 209952 * s := by
      rw [T_odd (by omega)]; omega
    have h7 : T (53207 + 209952 * s) = 79811 + 314928 * s := by
      rw [T_odd (by omega)]; omega
    have h8 : T (79811 + 314928 * s) = 119717 + 472392 * s := by
      rw [T_odd (by omega)]; omega
    have h9 : T (119717 + 472392 * s) = 179576 + 708588 * s := by
      rw [T_odd (by omega)]; omega
    have h10 : T (179576 + 708588 * s) = 89788 + 354294 * s := by
      rw [T_even (by omega)]; omega
    have h11 : T (89788 + 354294 * s) = 44894 + 177147 * s := by
      rw [T_even (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]
    rfl

/-- Merger class `u = 1207 mod 4096`, meeting at clock 12. -/
theorem merger5_u1207 (s : ℕ) :
    T^[ 12] (1 + 243 * (1207 + 4096 * s)) = 52202 + 177147 * s ∧
    T^[ 12] (2 + 729 * (1207 + 4096 * s)) = 52202 + 177147 * s := by
  constructor
  · show T^[ 12] (1 + 243 * (1207 + 4096 * s)) = 52202 + 177147 * s
    have hstart : (1 + 243 * (1207 + 4096 * s)) = 293302 + 995328 * s := by ring
    rw [hstart]
    have h0 : T (293302 + 995328 * s) = 146651 + 497664 * s := by
      rw [T_even (by omega)]; omega
    have h1 : T (146651 + 497664 * s) = 219977 + 746496 * s := by
      rw [T_odd (by omega)]; omega
    have h2 : T (219977 + 746496 * s) = 329966 + 1119744 * s := by
      rw [T_odd (by omega)]; omega
    have h3 : T (329966 + 1119744 * s) = 164983 + 559872 * s := by
      rw [T_even (by omega)]; omega
    have h4 : T (164983 + 559872 * s) = 247475 + 839808 * s := by
      rw [T_odd (by omega)]; omega
    have h5 : T (247475 + 839808 * s) = 371213 + 1259712 * s := by
      rw [T_odd (by omega)]; omega
    have h6 : T (371213 + 1259712 * s) = 556820 + 1889568 * s := by
      rw [T_odd (by omega)]; omega
    have h7 : T (556820 + 1889568 * s) = 278410 + 944784 * s := by
      rw [T_even (by omega)]; omega
    have h8 : T (278410 + 944784 * s) = 139205 + 472392 * s := by
      rw [T_even (by omega)]; omega
    have h9 : T (139205 + 472392 * s) = 208808 + 708588 * s := by
      rw [T_odd (by omega)]; omega
    have h10 : T (208808 + 708588 * s) = 104404 + 354294 * s := by
      rw [T_even (by omega)]; omega
    have h11 : T (104404 + 354294 * s) = 52202 + 177147 * s := by
      rw [T_even (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]
    rfl
  · show T^[ 12] (2 + 729 * (1207 + 4096 * s)) = 52202 + 177147 * s
    have hstart : (2 + 729 * (1207 + 4096 * s)) = 879905 + 2985984 * s := by ring
    rw [hstart]
    have h0 : T (879905 + 2985984 * s) = 1319858 + 4478976 * s := by
      rw [T_odd (by omega)]; omega
    have h1 : T (1319858 + 4478976 * s) = 659929 + 2239488 * s := by
      rw [T_even (by omega)]; omega
    have h2 : T (659929 + 2239488 * s) = 989894 + 3359232 * s := by
      rw [T_odd (by omega)]; omega
    have h3 : T (989894 + 3359232 * s) = 494947 + 1679616 * s := by
      rw [T_even (by omega)]; omega
    have h4 : T (494947 + 1679616 * s) = 742421 + 2519424 * s := by
      rw [T_odd (by omega)]; omega
    have h5 : T (742421 + 2519424 * s) = 1113632 + 3779136 * s := by
      rw [T_odd (by omega)]; omega
    have h6 : T (1113632 + 3779136 * s) = 556816 + 1889568 * s := by
      rw [T_even (by omega)]; omega
    have h7 : T (556816 + 1889568 * s) = 278408 + 944784 * s := by
      rw [T_even (by omega)]; omega
    have h8 : T (278408 + 944784 * s) = 139204 + 472392 * s := by
      rw [T_even (by omega)]; omega
    have h9 : T (139204 + 472392 * s) = 69602 + 236196 * s := by
      rw [T_even (by omega)]; omega
    have h10 : T (69602 + 236196 * s) = 34801 + 118098 * s := by
      rw [T_even (by omega)]; omega
    have h11 : T (34801 + 118098 * s) = 52202 + 177147 * s := by
      rw [T_odd (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]
    rfl

end CollatzConjecture.SelectorThreeMergers
