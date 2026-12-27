import Collatz.Community.Ledger.SelectorThreeMergers3

/- Selector-three branch mergers, mod-4096 extension
   batch 1 (lean-514e535195a4). Thirty clock-11 merger
   classes for (1 + 243u, 2 + 729u), exact-verified,
   beyond the mod-1024 classes. NOT established:
   depth-20 coverage, support_iff composition, tariff/fee
   bounds, NewPurchase source exclusion. Collatz is not
   proved; remainder released open. -/

namespace CollatzConjecture.SelectorThreeMergers

/-- Merger class `u = 94 mod 4096`, meeting at clock 11. -/
theorem merger_u94 (s : ℕ) :
    T^[ 11] (1 + 243 * (94 + 4096 * s)) = 2711 + 118098 * s ∧
    T^[ 11] (2 + 729 * (94 + 4096 * s)) = 2711 + 118098 * s := by
  constructor
  · show T^[ 11] (1 + 243 * (94 + 4096 * s)) = 2711 + 118098 * s
    have hstart : (1 + 243 * (94 + 4096 * s)) = 22843 + 995328 * s := by ring
    rw [hstart]
    have h0 : T (22843 + 995328 * s) = 34265 + 1492992 * s := by
      rw [T_odd (by omega)]; omega
    have h1 : T (34265 + 1492992 * s) = 51398 + 2239488 * s := by
      rw [T_odd (by omega)]; omega
    have h2 : T (51398 + 2239488 * s) = 25699 + 1119744 * s := by
      rw [T_even (by omega)]; omega
    have h3 : T (25699 + 1119744 * s) = 38549 + 1679616 * s := by
      rw [T_odd (by omega)]; omega
    have h4 : T (38549 + 1679616 * s) = 57824 + 2519424 * s := by
      rw [T_odd (by omega)]; omega
    have h5 : T (57824 + 2519424 * s) = 28912 + 1259712 * s := by
      rw [T_even (by omega)]; omega
    have h6 : T (28912 + 1259712 * s) = 14456 + 629856 * s := by
      rw [T_even (by omega)]; omega
    have h7 : T (14456 + 629856 * s) = 7228 + 314928 * s := by
      rw [T_even (by omega)]; omega
    have h8 : T (7228 + 314928 * s) = 3614 + 157464 * s := by
      rw [T_even (by omega)]; omega
    have h9 : T (3614 + 157464 * s) = 1807 + 78732 * s := by
      rw [T_even (by omega)]; omega
    have h10 : T (1807 + 78732 * s) = 2711 + 118098 * s := by
      rw [T_odd (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
    rfl
  · show T^[ 11] (2 + 729 * (94 + 4096 * s)) = 2711 + 118098 * s
    have hstart : (2 + 729 * (94 + 4096 * s)) = 68528 + 2985984 * s := by ring
    rw [hstart]
    have h0 : T (68528 + 2985984 * s) = 34264 + 1492992 * s := by
      rw [T_even (by omega)]; omega
    have h1 : T (34264 + 1492992 * s) = 17132 + 746496 * s := by
      rw [T_even (by omega)]; omega
    have h2 : T (17132 + 746496 * s) = 8566 + 373248 * s := by
      rw [T_even (by omega)]; omega
    have h3 : T (8566 + 373248 * s) = 4283 + 186624 * s := by
      rw [T_even (by omega)]; omega
    have h4 : T (4283 + 186624 * s) = 6425 + 279936 * s := by
      rw [T_odd (by omega)]; omega
    have h5 : T (6425 + 279936 * s) = 9638 + 419904 * s := by
      rw [T_odd (by omega)]; omega
    have h6 : T (9638 + 419904 * s) = 4819 + 209952 * s := by
      rw [T_even (by omega)]; omega
    have h7 : T (4819 + 209952 * s) = 7229 + 314928 * s := by
      rw [T_odd (by omega)]; omega
    have h8 : T (7229 + 314928 * s) = 10844 + 472392 * s := by
      rw [T_odd (by omega)]; omega
    have h9 : T (10844 + 472392 * s) = 5422 + 236196 * s := by
      rw [T_even (by omega)]; omega
    have h10 : T (5422 + 236196 * s) = 2711 + 118098 * s := by
      rw [T_even (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
    rfl

/-- Merger class `u = 153 mod 4096`, meeting at clock 11. -/
theorem merger_u153 (s : ℕ) :
    T^[ 11] (1 + 243 * (153 + 4096 * s)) = 4412 + 118098 * s ∧
    T^[ 11] (2 + 729 * (153 + 4096 * s)) = 4412 + 118098 * s := by
  constructor
  · show T^[ 11] (1 + 243 * (153 + 4096 * s)) = 4412 + 118098 * s
    have hstart : (1 + 243 * (153 + 4096 * s)) = 37180 + 995328 * s := by ring
    rw [hstart]
    have h0 : T (37180 + 995328 * s) = 18590 + 497664 * s := by
      rw [T_even (by omega)]; omega
    have h1 : T (18590 + 497664 * s) = 9295 + 248832 * s := by
      rw [T_even (by omega)]; omega
    have h2 : T (9295 + 248832 * s) = 13943 + 373248 * s := by
      rw [T_odd (by omega)]; omega
    have h3 : T (13943 + 373248 * s) = 20915 + 559872 * s := by
      rw [T_odd (by omega)]; omega
    have h4 : T (20915 + 559872 * s) = 31373 + 839808 * s := by
      rw [T_odd (by omega)]; omega
    have h5 : T (31373 + 839808 * s) = 47060 + 1259712 * s := by
      rw [T_odd (by omega)]; omega
    have h6 : T (47060 + 1259712 * s) = 23530 + 629856 * s := by
      rw [T_even (by omega)]; omega
    have h7 : T (23530 + 629856 * s) = 11765 + 314928 * s := by
      rw [T_even (by omega)]; omega
    have h8 : T (11765 + 314928 * s) = 17648 + 472392 * s := by
      rw [T_odd (by omega)]; omega
    have h9 : T (17648 + 472392 * s) = 8824 + 236196 * s := by
      rw [T_even (by omega)]; omega
    have h10 : T (8824 + 236196 * s) = 4412 + 118098 * s := by
      rw [T_even (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
    rfl
  · show T^[ 11] (2 + 729 * (153 + 4096 * s)) = 4412 + 118098 * s
    have hstart : (2 + 729 * (153 + 4096 * s)) = 111539 + 2985984 * s := by ring
    rw [hstart]
    have h0 : T (111539 + 2985984 * s) = 167309 + 4478976 * s := by
      rw [T_odd (by omega)]; omega
    have h1 : T (167309 + 4478976 * s) = 250964 + 6718464 * s := by
      rw [T_odd (by omega)]; omega
    have h2 : T (250964 + 6718464 * s) = 125482 + 3359232 * s := by
      rw [T_even (by omega)]; omega
    have h3 : T (125482 + 3359232 * s) = 62741 + 1679616 * s := by
      rw [T_even (by omega)]; omega
    have h4 : T (62741 + 1679616 * s) = 94112 + 2519424 * s := by
      rw [T_odd (by omega)]; omega
    have h5 : T (94112 + 2519424 * s) = 47056 + 1259712 * s := by
      rw [T_even (by omega)]; omega
    have h6 : T (47056 + 1259712 * s) = 23528 + 629856 * s := by
      rw [T_even (by omega)]; omega
    have h7 : T (23528 + 629856 * s) = 11764 + 314928 * s := by
      rw [T_even (by omega)]; omega
    have h8 : T (11764 + 314928 * s) = 5882 + 157464 * s := by
      rw [T_even (by omega)]; omega
    have h9 : T (5882 + 157464 * s) = 2941 + 78732 * s := by
      rw [T_even (by omega)]; omega
    have h10 : T (2941 + 78732 * s) = 4412 + 118098 * s := by
      rw [T_odd (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
    rfl

/-- Merger class `u = 303 mod 4096`, meeting at clock 11. -/
theorem merger_u303 (s : ℕ) :
    T^[ 11] (1 + 243 * (303 + 4096 * s)) = 26210 + 354294 * s ∧
    T^[ 11] (2 + 729 * (303 + 4096 * s)) = 26210 + 354294 * s := by
  constructor
  · show T^[ 11] (1 + 243 * (303 + 4096 * s)) = 26210 + 354294 * s
    have hstart : (1 + 243 * (303 + 4096 * s)) = 73630 + 995328 * s := by ring
    rw [hstart]
    have h0 : T (73630 + 995328 * s) = 36815 + 497664 * s := by
      rw [T_even (by omega)]; omega
    have h1 : T (36815 + 497664 * s) = 55223 + 746496 * s := by
      rw [T_odd (by omega)]; omega
    have h2 : T (55223 + 746496 * s) = 82835 + 1119744 * s := by
      rw [T_odd (by omega)]; omega
    have h3 : T (82835 + 1119744 * s) = 124253 + 1679616 * s := by
      rw [T_odd (by omega)]; omega
    have h4 : T (124253 + 1679616 * s) = 186380 + 2519424 * s := by
      rw [T_odd (by omega)]; omega
    have h5 : T (186380 + 2519424 * s) = 93190 + 1259712 * s := by
      rw [T_even (by omega)]; omega
    have h6 : T (93190 + 1259712 * s) = 46595 + 629856 * s := by
      rw [T_even (by omega)]; omega
    have h7 : T (46595 + 629856 * s) = 69893 + 944784 * s := by
      rw [T_odd (by omega)]; omega
    have h8 : T (69893 + 944784 * s) = 104840 + 1417176 * s := by
      rw [T_odd (by omega)]; omega
    have h9 : T (104840 + 1417176 * s) = 52420 + 708588 * s := by
      rw [T_even (by omega)]; omega
    have h10 : T (52420 + 708588 * s) = 26210 + 354294 * s := by
      rw [T_even (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
    rfl
  · show T^[ 11] (2 + 729 * (303 + 4096 * s)) = 26210 + 354294 * s
    have hstart : (2 + 729 * (303 + 4096 * s)) = 220889 + 2985984 * s := by ring
    rw [hstart]
    have h0 : T (220889 + 2985984 * s) = 331334 + 4478976 * s := by
      rw [T_odd (by omega)]; omega
    have h1 : T (331334 + 4478976 * s) = 165667 + 2239488 * s := by
      rw [T_even (by omega)]; omega
    have h2 : T (165667 + 2239488 * s) = 248501 + 3359232 * s := by
      rw [T_odd (by omega)]; omega
    have h3 : T (248501 + 3359232 * s) = 372752 + 5038848 * s := by
      rw [T_odd (by omega)]; omega
    have h4 : T (372752 + 5038848 * s) = 186376 + 2519424 * s := by
      rw [T_even (by omega)]; omega
    have h5 : T (186376 + 2519424 * s) = 93188 + 1259712 * s := by
      rw [T_even (by omega)]; omega
    have h6 : T (93188 + 1259712 * s) = 46594 + 629856 * s := by
      rw [T_even (by omega)]; omega
    have h7 : T (46594 + 629856 * s) = 23297 + 314928 * s := by
      rw [T_even (by omega)]; omega
    have h8 : T (23297 + 314928 * s) = 34946 + 472392 * s := by
      rw [T_odd (by omega)]; omega
    have h9 : T (34946 + 472392 * s) = 17473 + 236196 * s := by
      rw [T_even (by omega)]; omega
    have h10 : T (17473 + 236196 * s) = 26210 + 354294 * s := by
      rw [T_odd (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
    rfl

/-- Merger class `u = 315 mod 4096`, meeting at clock 11. -/
theorem merger_u315 (s : ℕ) :
    T^[ 11] (1 + 243 * (315 + 4096 * s)) = 9083 + 118098 * s ∧
    T^[ 11] (2 + 729 * (315 + 4096 * s)) = 9083 + 118098 * s := by
  constructor
  · show T^[ 11] (1 + 243 * (315 + 4096 * s)) = 9083 + 118098 * s
    have hstart : (1 + 243 * (315 + 4096 * s)) = 76546 + 995328 * s := by ring
    rw [hstart]
    have h0 : T (76546 + 995328 * s) = 38273 + 497664 * s := by
      rw [T_even (by omega)]; omega
    have h1 : T (38273 + 497664 * s) = 57410 + 746496 * s := by
      rw [T_odd (by omega)]; omega
    have h2 : T (57410 + 746496 * s) = 28705 + 373248 * s := by
      rw [T_even (by omega)]; omega
    have h3 : T (28705 + 373248 * s) = 43058 + 559872 * s := by
      rw [T_odd (by omega)]; omega
    have h4 : T (43058 + 559872 * s) = 21529 + 279936 * s := by
      rw [T_even (by omega)]; omega
    have h5 : T (21529 + 279936 * s) = 32294 + 419904 * s := by
      rw [T_odd (by omega)]; omega
    have h6 : T (32294 + 419904 * s) = 16147 + 209952 * s := by
      rw [T_even (by omega)]; omega
    have h7 : T (16147 + 209952 * s) = 24221 + 314928 * s := by
      rw [T_odd (by omega)]; omega
    have h8 : T (24221 + 314928 * s) = 36332 + 472392 * s := by
      rw [T_odd (by omega)]; omega
    have h9 : T (36332 + 472392 * s) = 18166 + 236196 * s := by
      rw [T_even (by omega)]; omega
    have h10 : T (18166 + 236196 * s) = 9083 + 118098 * s := by
      rw [T_even (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
    rfl
  · show T^[ 11] (2 + 729 * (315 + 4096 * s)) = 9083 + 118098 * s
    have hstart : (2 + 729 * (315 + 4096 * s)) = 229637 + 2985984 * s := by ring
    rw [hstart]
    have h0 : T (229637 + 2985984 * s) = 344456 + 4478976 * s := by
      rw [T_odd (by omega)]; omega
    have h1 : T (344456 + 4478976 * s) = 172228 + 2239488 * s := by
      rw [T_even (by omega)]; omega
    have h2 : T (172228 + 2239488 * s) = 86114 + 1119744 * s := by
      rw [T_even (by omega)]; omega
    have h3 : T (86114 + 1119744 * s) = 43057 + 559872 * s := by
      rw [T_even (by omega)]; omega
    have h4 : T (43057 + 559872 * s) = 64586 + 839808 * s := by
      rw [T_odd (by omega)]; omega
    have h5 : T (64586 + 839808 * s) = 32293 + 419904 * s := by
      rw [T_even (by omega)]; omega
    have h6 : T (32293 + 419904 * s) = 48440 + 629856 * s := by
      rw [T_odd (by omega)]; omega
    have h7 : T (48440 + 629856 * s) = 24220 + 314928 * s := by
      rw [T_even (by omega)]; omega
    have h8 : T (24220 + 314928 * s) = 12110 + 157464 * s := by
      rw [T_even (by omega)]; omega
    have h9 : T (12110 + 157464 * s) = 6055 + 78732 * s := by
      rw [T_even (by omega)]; omega
    have h10 : T (6055 + 78732 * s) = 9083 + 118098 * s := by
      rw [T_odd (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
    rfl

/-- Merger class `u = 394 mod 4096`, meeting at clock 11. -/
theorem merger_u394 (s : ℕ) :
    T^[ 11] (1 + 243 * (394 + 4096 * s)) = 920180 + 9565938 * s ∧
    T^[ 11] (2 + 729 * (394 + 4096 * s)) = 920180 + 9565938 * s := by
  constructor
  · show T^[ 11] (1 + 243 * (394 + 4096 * s)) = 920180 + 9565938 * s
    have hstart : (1 + 243 * (394 + 4096 * s)) = 95743 + 995328 * s := by ring
    rw [hstart]
    have h0 : T (95743 + 995328 * s) = 143615 + 1492992 * s := by
      rw [T_odd (by omega)]; omega
    have h1 : T (143615 + 1492992 * s) = 215423 + 2239488 * s := by
      rw [T_odd (by omega)]; omega
    have h2 : T (215423 + 2239488 * s) = 323135 + 3359232 * s := by
      rw [T_odd (by omega)]; omega
    have h3 : T (323135 + 3359232 * s) = 484703 + 5038848 * s := by
      rw [T_odd (by omega)]; omega
    have h4 : T (484703 + 5038848 * s) = 727055 + 7558272 * s := by
      rw [T_odd (by omega)]; omega
    have h5 : T (727055 + 7558272 * s) = 1090583 + 11337408 * s := by
      rw [T_odd (by omega)]; omega
    have h6 : T (1090583 + 11337408 * s) = 1635875 + 17006112 * s := by
      rw [T_odd (by omega)]; omega
    have h7 : T (1635875 + 17006112 * s) = 2453813 + 25509168 * s := by
      rw [T_odd (by omega)]; omega
    have h8 : T (2453813 + 25509168 * s) = 3680720 + 38263752 * s := by
      rw [T_odd (by omega)]; omega
    have h9 : T (3680720 + 38263752 * s) = 1840360 + 19131876 * s := by
      rw [T_even (by omega)]; omega
    have h10 : T (1840360 + 19131876 * s) = 920180 + 9565938 * s := by
      rw [T_even (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
    rfl
  · show T^[ 11] (2 + 729 * (394 + 4096 * s)) = 920180 + 9565938 * s
    have hstart : (2 + 729 * (394 + 4096 * s)) = 287228 + 2985984 * s := by ring
    rw [hstart]
    have h0 : T (287228 + 2985984 * s) = 143614 + 1492992 * s := by
      rw [T_even (by omega)]; omega
    have h1 : T (143614 + 1492992 * s) = 71807 + 746496 * s := by
      rw [T_even (by omega)]; omega
    have h2 : T (71807 + 746496 * s) = 107711 + 1119744 * s := by
      rw [T_odd (by omega)]; omega
    have h3 : T (107711 + 1119744 * s) = 161567 + 1679616 * s := by
      rw [T_odd (by omega)]; omega
    have h4 : T (161567 + 1679616 * s) = 242351 + 2519424 * s := by
      rw [T_odd (by omega)]; omega
    have h5 : T (242351 + 2519424 * s) = 363527 + 3779136 * s := by
      rw [T_odd (by omega)]; omega
    have h6 : T (363527 + 3779136 * s) = 545291 + 5668704 * s := by
      rw [T_odd (by omega)]; omega
    have h7 : T (545291 + 5668704 * s) = 817937 + 8503056 * s := by
      rw [T_odd (by omega)]; omega
    have h8 : T (817937 + 8503056 * s) = 1226906 + 12754584 * s := by
      rw [T_odd (by omega)]; omega
    have h9 : T (1226906 + 12754584 * s) = 613453 + 6377292 * s := by
      rw [T_even (by omega)]; omega
    have h10 : T (613453 + 6377292 * s) = 920180 + 9565938 * s := by
      rw [T_odd (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
    rfl

/-- Merger class `u = 482 mod 4096`, meeting at clock 11. -/
theorem merger_u482 (s : ℕ) :
    T^[ 11] (1 + 243 * (482 + 4096 * s)) = 13898 + 118098 * s ∧
    T^[ 11] (2 + 729 * (482 + 4096 * s)) = 13898 + 118098 * s := by
  constructor
  · show T^[ 11] (1 + 243 * (482 + 4096 * s)) = 13898 + 118098 * s
    have hstart : (1 + 243 * (482 + 4096 * s)) = 117127 + 995328 * s := by ring
    rw [hstart]
    have h0 : T (117127 + 995328 * s) = 175691 + 1492992 * s := by
      rw [T_odd (by omega)]; omega
    have h1 : T (175691 + 1492992 * s) = 263537 + 2239488 * s := by
      rw [T_odd (by omega)]; omega
    have h2 : T (263537 + 2239488 * s) = 395306 + 3359232 * s := by
      rw [T_odd (by omega)]; omega
    have h3 : T (395306 + 3359232 * s) = 197653 + 1679616 * s := by
      rw [T_even (by omega)]; omega
    have h4 : T (197653 + 1679616 * s) = 296480 + 2519424 * s := by
      rw [T_odd (by omega)]; omega
    have h5 : T (296480 + 2519424 * s) = 148240 + 1259712 * s := by
      rw [T_even (by omega)]; omega
    have h6 : T (148240 + 1259712 * s) = 74120 + 629856 * s := by
      rw [T_even (by omega)]; omega
    have h7 : T (74120 + 629856 * s) = 37060 + 314928 * s := by
      rw [T_even (by omega)]; omega
    have h8 : T (37060 + 314928 * s) = 18530 + 157464 * s := by
      rw [T_even (by omega)]; omega
    have h9 : T (18530 + 157464 * s) = 9265 + 78732 * s := by
      rw [T_even (by omega)]; omega
    have h10 : T (9265 + 78732 * s) = 13898 + 118098 * s := by
      rw [T_odd (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
    rfl
  · show T^[ 11] (2 + 729 * (482 + 4096 * s)) = 13898 + 118098 * s
    have hstart : (2 + 729 * (482 + 4096 * s)) = 351380 + 2985984 * s := by ring
    rw [hstart]
    have h0 : T (351380 + 2985984 * s) = 175690 + 1492992 * s := by
      rw [T_even (by omega)]; omega
    have h1 : T (175690 + 1492992 * s) = 87845 + 746496 * s := by
      rw [T_even (by omega)]; omega
    have h2 : T (87845 + 746496 * s) = 131768 + 1119744 * s := by
      rw [T_odd (by omega)]; omega
    have h3 : T (131768 + 1119744 * s) = 65884 + 559872 * s := by
      rw [T_even (by omega)]; omega
    have h4 : T (65884 + 559872 * s) = 32942 + 279936 * s := by
      rw [T_even (by omega)]; omega
    have h5 : T (32942 + 279936 * s) = 16471 + 139968 * s := by
      rw [T_even (by omega)]; omega
    have h6 : T (16471 + 139968 * s) = 24707 + 209952 * s := by
      rw [T_odd (by omega)]; omega
    have h7 : T (24707 + 209952 * s) = 37061 + 314928 * s := by
      rw [T_odd (by omega)]; omega
    have h8 : T (37061 + 314928 * s) = 55592 + 472392 * s := by
      rw [T_odd (by omega)]; omega
    have h9 : T (55592 + 472392 * s) = 27796 + 236196 * s := by
      rw [T_even (by omega)]; omega
    have h10 : T (27796 + 236196 * s) = 13898 + 118098 * s := by
      rw [T_even (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
    rfl

/-- Merger class `u = 519 mod 4096`, meeting at clock 11. -/
theorem merger_u519 (s : ℕ) :
    T^[ 11] (1 + 243 * (519 + 4096 * s)) = 44894 + 354294 * s ∧
    T^[ 11] (2 + 729 * (519 + 4096 * s)) = 44894 + 354294 * s := by
  constructor
  · show T^[ 11] (1 + 243 * (519 + 4096 * s)) = 44894 + 354294 * s
    have hstart : (1 + 243 * (519 + 4096 * s)) = 126118 + 995328 * s := by ring
    rw [hstart]
    have h0 : T (126118 + 995328 * s) = 63059 + 497664 * s := by
      rw [T_even (by omega)]; omega
    have h1 : T (63059 + 497664 * s) = 94589 + 746496 * s := by
      rw [T_odd (by omega)]; omega
    have h2 : T (94589 + 746496 * s) = 141884 + 1119744 * s := by
      rw [T_odd (by omega)]; omega
    have h3 : T (141884 + 1119744 * s) = 70942 + 559872 * s := by
      rw [T_even (by omega)]; omega
    have h4 : T (70942 + 559872 * s) = 35471 + 279936 * s := by
      rw [T_even (by omega)]; omega
    have h5 : T (35471 + 279936 * s) = 53207 + 419904 * s := by
      rw [T_odd (by omega)]; omega
    have h6 : T (53207 + 419904 * s) = 79811 + 629856 * s := by
      rw [T_odd (by omega)]; omega
    have h7 : T (79811 + 629856 * s) = 119717 + 944784 * s := by
      rw [T_odd (by omega)]; omega
    have h8 : T (119717 + 944784 * s) = 179576 + 1417176 * s := by
      rw [T_odd (by omega)]; omega
    have h9 : T (179576 + 1417176 * s) = 89788 + 708588 * s := by
      rw [T_even (by omega)]; omega
    have h10 : T (89788 + 708588 * s) = 44894 + 354294 * s := by
      rw [T_even (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
    rfl
  · show T^[ 11] (2 + 729 * (519 + 4096 * s)) = 44894 + 354294 * s
    have hstart : (2 + 729 * (519 + 4096 * s)) = 378353 + 2985984 * s := by ring
    rw [hstart]
    have h0 : T (378353 + 2985984 * s) = 567530 + 4478976 * s := by
      rw [T_odd (by omega)]; omega
    have h1 : T (567530 + 4478976 * s) = 283765 + 2239488 * s := by
      rw [T_even (by omega)]; omega
    have h2 : T (283765 + 2239488 * s) = 425648 + 3359232 * s := by
      rw [T_odd (by omega)]; omega
    have h3 : T (425648 + 3359232 * s) = 212824 + 1679616 * s := by
      rw [T_even (by omega)]; omega
    have h4 : T (212824 + 1679616 * s) = 106412 + 839808 * s := by
      rw [T_even (by omega)]; omega
    have h5 : T (106412 + 839808 * s) = 53206 + 419904 * s := by
      rw [T_even (by omega)]; omega
    have h6 : T (53206 + 419904 * s) = 26603 + 209952 * s := by
      rw [T_even (by omega)]; omega
    have h7 : T (26603 + 209952 * s) = 39905 + 314928 * s := by
      rw [T_odd (by omega)]; omega
    have h8 : T (39905 + 314928 * s) = 59858 + 472392 * s := by
      rw [T_odd (by omega)]; omega
    have h9 : T (59858 + 472392 * s) = 29929 + 236196 * s := by
      rw [T_even (by omega)]; omega
    have h10 : T (29929 + 236196 * s) = 44894 + 354294 * s := by
      rw [T_odd (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
    rfl

/-- Merger class `u = 526 mod 4096`, meeting at clock 11. -/
theorem merger_u526 (s : ℕ) :
    T^[ 11] (1 + 243 * (526 + 4096 * s)) = 15167 + 118098 * s ∧
    T^[ 11] (2 + 729 * (526 + 4096 * s)) = 15167 + 118098 * s := by
  constructor
  · show T^[ 11] (1 + 243 * (526 + 4096 * s)) = 15167 + 118098 * s
    have hstart : (1 + 243 * (526 + 4096 * s)) = 127819 + 995328 * s := by ring
    rw [hstart]
    have h0 : T (127819 + 995328 * s) = 191729 + 1492992 * s := by
      rw [T_odd (by omega)]; omega
    have h1 : T (191729 + 1492992 * s) = 287594 + 2239488 * s := by
      rw [T_odd (by omega)]; omega
    have h2 : T (287594 + 2239488 * s) = 143797 + 1119744 * s := by
      rw [T_even (by omega)]; omega
    have h3 : T (143797 + 1119744 * s) = 215696 + 1679616 * s := by
      rw [T_odd (by omega)]; omega
    have h4 : T (215696 + 1679616 * s) = 107848 + 839808 * s := by
      rw [T_even (by omega)]; omega
    have h5 : T (107848 + 839808 * s) = 53924 + 419904 * s := by
      rw [T_even (by omega)]; omega
    have h6 : T (53924 + 419904 * s) = 26962 + 209952 * s := by
      rw [T_even (by omega)]; omega
    have h7 : T (26962 + 209952 * s) = 13481 + 104976 * s := by
      rw [T_even (by omega)]; omega
    have h8 : T (13481 + 104976 * s) = 20222 + 157464 * s := by
      rw [T_odd (by omega)]; omega
    have h9 : T (20222 + 157464 * s) = 10111 + 78732 * s := by
      rw [T_even (by omega)]; omega
    have h10 : T (10111 + 78732 * s) = 15167 + 118098 * s := by
      rw [T_odd (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
    rfl
  · show T^[ 11] (2 + 729 * (526 + 4096 * s)) = 15167 + 118098 * s
    have hstart : (2 + 729 * (526 + 4096 * s)) = 383456 + 2985984 * s := by ring
    rw [hstart]
    have h0 : T (383456 + 2985984 * s) = 191728 + 1492992 * s := by
      rw [T_even (by omega)]; omega
    have h1 : T (191728 + 1492992 * s) = 95864 + 746496 * s := by
      rw [T_even (by omega)]; omega
    have h2 : T (95864 + 746496 * s) = 47932 + 373248 * s := by
      rw [T_even (by omega)]; omega
    have h3 : T (47932 + 373248 * s) = 23966 + 186624 * s := by
      rw [T_even (by omega)]; omega
    have h4 : T (23966 + 186624 * s) = 11983 + 93312 * s := by
      rw [T_even (by omega)]; omega
    have h5 : T (11983 + 93312 * s) = 17975 + 139968 * s := by
      rw [T_odd (by omega)]; omega
    have h6 : T (17975 + 139968 * s) = 26963 + 209952 * s := by
      rw [T_odd (by omega)]; omega
    have h7 : T (26963 + 209952 * s) = 40445 + 314928 * s := by
      rw [T_odd (by omega)]; omega
    have h8 : T (40445 + 314928 * s) = 60668 + 472392 * s := by
      rw [T_odd (by omega)]; omega
    have h9 : T (60668 + 472392 * s) = 30334 + 236196 * s := by
      rw [T_even (by omega)]; omega
    have h10 : T (30334 + 236196 * s) = 15167 + 118098 * s := by
      rw [T_even (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
    rfl

/-- Merger class `u = 585 mod 4096`, meeting at clock 11. -/
theorem merger_u585 (s : ℕ) :
    T^[ 11] (1 + 243 * (585 + 4096 * s)) = 16868 + 118098 * s ∧
    T^[ 11] (2 + 729 * (585 + 4096 * s)) = 16868 + 118098 * s := by
  constructor
  · show T^[ 11] (1 + 243 * (585 + 4096 * s)) = 16868 + 118098 * s
    have hstart : (1 + 243 * (585 + 4096 * s)) = 142156 + 995328 * s := by ring
    rw [hstart]
    have h0 : T (142156 + 995328 * s) = 71078 + 497664 * s := by
      rw [T_even (by omega)]; omega
    have h1 : T (71078 + 497664 * s) = 35539 + 248832 * s := by
      rw [T_even (by omega)]; omega
    have h2 : T (35539 + 248832 * s) = 53309 + 373248 * s := by
      rw [T_odd (by omega)]; omega
    have h3 : T (53309 + 373248 * s) = 79964 + 559872 * s := by
      rw [T_odd (by omega)]; omega
    have h4 : T (79964 + 559872 * s) = 39982 + 279936 * s := by
      rw [T_even (by omega)]; omega
    have h5 : T (39982 + 279936 * s) = 19991 + 139968 * s := by
      rw [T_even (by omega)]; omega
    have h6 : T (19991 + 139968 * s) = 29987 + 209952 * s := by
      rw [T_odd (by omega)]; omega
    have h7 : T (29987 + 209952 * s) = 44981 + 314928 * s := by
      rw [T_odd (by omega)]; omega
    have h8 : T (44981 + 314928 * s) = 67472 + 472392 * s := by
      rw [T_odd (by omega)]; omega
    have h9 : T (67472 + 472392 * s) = 33736 + 236196 * s := by
      rw [T_even (by omega)]; omega
    have h10 : T (33736 + 236196 * s) = 16868 + 118098 * s := by
      rw [T_even (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
    rfl
  · show T^[ 11] (2 + 729 * (585 + 4096 * s)) = 16868 + 118098 * s
    have hstart : (2 + 729 * (585 + 4096 * s)) = 426467 + 2985984 * s := by ring
    rw [hstart]
    have h0 : T (426467 + 2985984 * s) = 639701 + 4478976 * s := by
      rw [T_odd (by omega)]; omega
    have h1 : T (639701 + 4478976 * s) = 959552 + 6718464 * s := by
      rw [T_odd (by omega)]; omega
    have h2 : T (959552 + 6718464 * s) = 479776 + 3359232 * s := by
      rw [T_even (by omega)]; omega
    have h3 : T (479776 + 3359232 * s) = 239888 + 1679616 * s := by
      rw [T_even (by omega)]; omega
    have h4 : T (239888 + 1679616 * s) = 119944 + 839808 * s := by
      rw [T_even (by omega)]; omega
    have h5 : T (119944 + 839808 * s) = 59972 + 419904 * s := by
      rw [T_even (by omega)]; omega
    have h6 : T (59972 + 419904 * s) = 29986 + 209952 * s := by
      rw [T_even (by omega)]; omega
    have h7 : T (29986 + 209952 * s) = 14993 + 104976 * s := by
      rw [T_even (by omega)]; omega
    have h8 : T (14993 + 104976 * s) = 22490 + 157464 * s := by
      rw [T_odd (by omega)]; omega
    have h9 : T (22490 + 157464 * s) = 11245 + 78732 * s := by
      rw [T_even (by omega)]; omega
    have h10 : T (11245 + 78732 * s) = 16868 + 118098 * s := by
      rw [T_odd (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
    rfl

/-- Merger class `u = 696 mod 4096`, meeting at clock 11. -/
theorem merger_u696 (s : ℕ) :
    T^[ 11] (1 + 243 * (696 + 4096 * s)) = 541829 + 3188646 * s ∧
    T^[ 11] (2 + 729 * (696 + 4096 * s)) = 541829 + 3188646 * s := by
  constructor
  · show T^[ 11] (1 + 243 * (696 + 4096 * s)) = 541829 + 3188646 * s
    have hstart : (1 + 243 * (696 + 4096 * s)) = 169129 + 995328 * s := by ring
    rw [hstart]
    have h0 : T (169129 + 995328 * s) = 253694 + 1492992 * s := by
      rw [T_odd (by omega)]; omega
    have h1 : T (253694 + 1492992 * s) = 126847 + 746496 * s := by
      rw [T_even (by omega)]; omega
    have h2 : T (126847 + 746496 * s) = 190271 + 1119744 * s := by
      rw [T_odd (by omega)]; omega
    have h3 : T (190271 + 1119744 * s) = 285407 + 1679616 * s := by
      rw [T_odd (by omega)]; omega
    have h4 : T (285407 + 1679616 * s) = 428111 + 2519424 * s := by
      rw [T_odd (by omega)]; omega
    have h5 : T (428111 + 2519424 * s) = 642167 + 3779136 * s := by
      rw [T_odd (by omega)]; omega
    have h6 : T (642167 + 3779136 * s) = 963251 + 5668704 * s := by
      rw [T_odd (by omega)]; omega
    have h7 : T (963251 + 5668704 * s) = 1444877 + 8503056 * s := by
      rw [T_odd (by omega)]; omega
    have h8 : T (1444877 + 8503056 * s) = 2167316 + 12754584 * s := by
      rw [T_odd (by omega)]; omega
    have h9 : T (2167316 + 12754584 * s) = 1083658 + 6377292 * s := by
      rw [T_even (by omega)]; omega
    have h10 : T (1083658 + 6377292 * s) = 541829 + 3188646 * s := by
      rw [T_even (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
    rfl
  · show T^[ 11] (2 + 729 * (696 + 4096 * s)) = 541829 + 3188646 * s
    have hstart : (2 + 729 * (696 + 4096 * s)) = 507386 + 2985984 * s := by ring
    rw [hstart]
    have h0 : T (507386 + 2985984 * s) = 253693 + 1492992 * s := by
      rw [T_even (by omega)]; omega
    have h1 : T (253693 + 1492992 * s) = 380540 + 2239488 * s := by
      rw [T_odd (by omega)]; omega
    have h2 : T (380540 + 2239488 * s) = 190270 + 1119744 * s := by
      rw [T_even (by omega)]; omega
    have h3 : T (190270 + 1119744 * s) = 95135 + 559872 * s := by
      rw [T_even (by omega)]; omega
    have h4 : T (95135 + 559872 * s) = 142703 + 839808 * s := by
      rw [T_odd (by omega)]; omega
    have h5 : T (142703 + 839808 * s) = 214055 + 1259712 * s := by
      rw [T_odd (by omega)]; omega
    have h6 : T (214055 + 1259712 * s) = 321083 + 1889568 * s := by
      rw [T_odd (by omega)]; omega
    have h7 : T (321083 + 1889568 * s) = 481625 + 2834352 * s := by
      rw [T_odd (by omega)]; omega
    have h8 : T (481625 + 2834352 * s) = 722438 + 4251528 * s := by
      rw [T_odd (by omega)]; omega
    have h9 : T (722438 + 4251528 * s) = 361219 + 2125764 * s := by
      rw [T_even (by omega)]; omega
    have h10 : T (361219 + 2125764 * s) = 541829 + 3188646 * s := by
      rw [T_odd (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
    rfl

/-- Merger class `u = 740 mod 4096`, meeting at clock 11. -/
theorem merger_u740 (s : ℕ) :
    T^[ 11] (1 + 243 * (740 + 4096 * s)) = 64010 + 354294 * s ∧
    T^[ 11] (2 + 729 * (740 + 4096 * s)) = 64010 + 354294 * s := by
  constructor
  · show T^[ 11] (1 + 243 * (740 + 4096 * s)) = 64010 + 354294 * s
    have hstart : (1 + 243 * (740 + 4096 * s)) = 179821 + 995328 * s := by ring
    rw [hstart]
    have h0 : T (179821 + 995328 * s) = 269732 + 1492992 * s := by
      rw [T_odd (by omega)]; omega
    have h1 : T (269732 + 1492992 * s) = 134866 + 746496 * s := by
      rw [T_even (by omega)]; omega
    have h2 : T (134866 + 746496 * s) = 67433 + 373248 * s := by
      rw [T_even (by omega)]; omega
    have h3 : T (67433 + 373248 * s) = 101150 + 559872 * s := by
      rw [T_odd (by omega)]; omega
    have h4 : T (101150 + 559872 * s) = 50575 + 279936 * s := by
      rw [T_even (by omega)]; omega
    have h5 : T (50575 + 279936 * s) = 75863 + 419904 * s := by
      rw [T_odd (by omega)]; omega
    have h6 : T (75863 + 419904 * s) = 113795 + 629856 * s := by
      rw [T_odd (by omega)]; omega
    have h7 : T (113795 + 629856 * s) = 170693 + 944784 * s := by
      rw [T_odd (by omega)]; omega
    have h8 : T (170693 + 944784 * s) = 256040 + 1417176 * s := by
      rw [T_odd (by omega)]; omega
    have h9 : T (256040 + 1417176 * s) = 128020 + 708588 * s := by
      rw [T_even (by omega)]; omega
    have h10 : T (128020 + 708588 * s) = 64010 + 354294 * s := by
      rw [T_even (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
    rfl
  · show T^[ 11] (2 + 729 * (740 + 4096 * s)) = 64010 + 354294 * s
    have hstart : (2 + 729 * (740 + 4096 * s)) = 539462 + 2985984 * s := by ring
    rw [hstart]
    have h0 : T (539462 + 2985984 * s) = 269731 + 1492992 * s := by
      rw [T_even (by omega)]; omega
    have h1 : T (269731 + 1492992 * s) = 404597 + 2239488 * s := by
      rw [T_odd (by omega)]; omega
    have h2 : T (404597 + 2239488 * s) = 606896 + 3359232 * s := by
      rw [T_odd (by omega)]; omega
    have h3 : T (606896 + 3359232 * s) = 303448 + 1679616 * s := by
      rw [T_even (by omega)]; omega
    have h4 : T (303448 + 1679616 * s) = 151724 + 839808 * s := by
      rw [T_even (by omega)]; omega
    have h5 : T (151724 + 839808 * s) = 75862 + 419904 * s := by
      rw [T_even (by omega)]; omega
    have h6 : T (75862 + 419904 * s) = 37931 + 209952 * s := by
      rw [T_even (by omega)]; omega
    have h7 : T (37931 + 209952 * s) = 56897 + 314928 * s := by
      rw [T_odd (by omega)]; omega
    have h8 : T (56897 + 314928 * s) = 85346 + 472392 * s := by
      rw [T_odd (by omega)]; omega
    have h9 : T (85346 + 472392 * s) = 42673 + 236196 * s := by
      rw [T_even (by omega)]; omega
    have h10 : T (42673 + 236196 * s) = 64010 + 354294 * s := by
      rw [T_odd (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
    rfl

/-- Merger class `u = 816 mod 4096`, meeting at clock 11. -/
theorem merger_u816 (s : ℕ) :
    T^[ 11] (1 + 243 * (816 + 4096 * s)) = 23528 + 118098 * s ∧
    T^[ 11] (2 + 729 * (816 + 4096 * s)) = 23528 + 118098 * s := by
  constructor
  · show T^[ 11] (1 + 243 * (816 + 4096 * s)) = 23528 + 118098 * s
    have hstart : (1 + 243 * (816 + 4096 * s)) = 198289 + 995328 * s := by ring
    rw [hstart]
    have h0 : T (198289 + 995328 * s) = 297434 + 1492992 * s := by
      rw [T_odd (by omega)]; omega
    have h1 : T (297434 + 1492992 * s) = 148717 + 746496 * s := by
      rw [T_even (by omega)]; omega
    have h2 : T (148717 + 746496 * s) = 223076 + 1119744 * s := by
      rw [T_odd (by omega)]; omega
    have h3 : T (223076 + 1119744 * s) = 111538 + 559872 * s := by
      rw [T_even (by omega)]; omega
    have h4 : T (111538 + 559872 * s) = 55769 + 279936 * s := by
      rw [T_even (by omega)]; omega
    have h5 : T (55769 + 279936 * s) = 83654 + 419904 * s := by
      rw [T_odd (by omega)]; omega
    have h6 : T (83654 + 419904 * s) = 41827 + 209952 * s := by
      rw [T_even (by omega)]; omega
    have h7 : T (41827 + 209952 * s) = 62741 + 314928 * s := by
      rw [T_odd (by omega)]; omega
    have h8 : T (62741 + 314928 * s) = 94112 + 472392 * s := by
      rw [T_odd (by omega)]; omega
    have h9 : T (94112 + 472392 * s) = 47056 + 236196 * s := by
      rw [T_even (by omega)]; omega
    have h10 : T (47056 + 236196 * s) = 23528 + 118098 * s := by
      rw [T_even (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
    rfl
  · show T^[ 11] (2 + 729 * (816 + 4096 * s)) = 23528 + 118098 * s
    have hstart : (2 + 729 * (816 + 4096 * s)) = 594866 + 2985984 * s := by ring
    rw [hstart]
    have h0 : T (594866 + 2985984 * s) = 297433 + 1492992 * s := by
      rw [T_even (by omega)]; omega
    have h1 : T (297433 + 1492992 * s) = 446150 + 2239488 * s := by
      rw [T_odd (by omega)]; omega
    have h2 : T (446150 + 2239488 * s) = 223075 + 1119744 * s := by
      rw [T_even (by omega)]; omega
    have h3 : T (223075 + 1119744 * s) = 334613 + 1679616 * s := by
      rw [T_odd (by omega)]; omega
    have h4 : T (334613 + 1679616 * s) = 501920 + 2519424 * s := by
      rw [T_odd (by omega)]; omega
    have h5 : T (501920 + 2519424 * s) = 250960 + 1259712 * s := by
      rw [T_even (by omega)]; omega
    have h6 : T (250960 + 1259712 * s) = 125480 + 629856 * s := by
      rw [T_even (by omega)]; omega
    have h7 : T (125480 + 629856 * s) = 62740 + 314928 * s := by
      rw [T_even (by omega)]; omega
    have h8 : T (62740 + 314928 * s) = 31370 + 157464 * s := by
      rw [T_even (by omega)]; omega
    have h9 : T (31370 + 157464 * s) = 15685 + 78732 * s := by
      rw [T_even (by omega)]; omega
    have h10 : T (15685 + 78732 * s) = 23528 + 118098 * s := by
      rw [T_odd (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
    rfl

/-- Merger class `u = 939 mod 4096`, meeting at clock 11. -/
theorem merger_u939 (s : ℕ) :
    T^[ 11] (1 + 243 * (939 + 4096 * s)) = 243668 + 1062882 * s ∧
    T^[ 11] (2 + 729 * (939 + 4096 * s)) = 243668 + 1062882 * s := by
  constructor
  · show T^[ 11] (1 + 243 * (939 + 4096 * s)) = 243668 + 1062882 * s
    have hstart : (1 + 243 * (939 + 4096 * s)) = 228178 + 995328 * s := by ring
    rw [hstart]
    have h0 : T (228178 + 995328 * s) = 114089 + 497664 * s := by
      rw [T_even (by omega)]; omega
    have h1 : T (114089 + 497664 * s) = 171134 + 746496 * s := by
      rw [T_odd (by omega)]; omega
    have h2 : T (171134 + 746496 * s) = 85567 + 373248 * s := by
      rw [T_even (by omega)]; omega
    have h3 : T (85567 + 373248 * s) = 128351 + 559872 * s := by
      rw [T_odd (by omega)]; omega
    have h4 : T (128351 + 559872 * s) = 192527 + 839808 * s := by
      rw [T_odd (by omega)]; omega
    have h5 : T (192527 + 839808 * s) = 288791 + 1259712 * s := by
      rw [T_odd (by omega)]; omega
    have h6 : T (288791 + 1259712 * s) = 433187 + 1889568 * s := by
      rw [T_odd (by omega)]; omega
    have h7 : T (433187 + 1889568 * s) = 649781 + 2834352 * s := by
      rw [T_odd (by omega)]; omega
    have h8 : T (649781 + 2834352 * s) = 974672 + 4251528 * s := by
      rw [T_odd (by omega)]; omega
    have h9 : T (974672 + 4251528 * s) = 487336 + 2125764 * s := by
      rw [T_even (by omega)]; omega
    have h10 : T (487336 + 2125764 * s) = 243668 + 1062882 * s := by
      rw [T_even (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
    rfl
  · show T^[ 11] (2 + 729 * (939 + 4096 * s)) = 243668 + 1062882 * s
    have hstart : (2 + 729 * (939 + 4096 * s)) = 684533 + 2985984 * s := by ring
    rw [hstart]
    have h0 : T (684533 + 2985984 * s) = 1026800 + 4478976 * s := by
      rw [T_odd (by omega)]; omega
    have h1 : T (1026800 + 4478976 * s) = 513400 + 2239488 * s := by
      rw [T_even (by omega)]; omega
    have h2 : T (513400 + 2239488 * s) = 256700 + 1119744 * s := by
      rw [T_even (by omega)]; omega
    have h3 : T (256700 + 1119744 * s) = 128350 + 559872 * s := by
      rw [T_even (by omega)]; omega
    have h4 : T (128350 + 559872 * s) = 64175 + 279936 * s := by
      rw [T_even (by omega)]; omega
    have h5 : T (64175 + 279936 * s) = 96263 + 419904 * s := by
      rw [T_odd (by omega)]; omega
    have h6 : T (96263 + 419904 * s) = 144395 + 629856 * s := by
      rw [T_odd (by omega)]; omega
    have h7 : T (144395 + 629856 * s) = 216593 + 944784 * s := by
      rw [T_odd (by omega)]; omega
    have h8 : T (216593 + 944784 * s) = 324890 + 1417176 * s := by
      rw [T_odd (by omega)]; omega
    have h9 : T (324890 + 1417176 * s) = 162445 + 708588 * s := by
      rw [T_even (by omega)]; omega
    have h10 : T (162445 + 708588 * s) = 243668 + 1062882 * s := by
      rw [T_odd (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
    rfl

/-- Merger class `u = 983 mod 4096`, meeting at clock 11. -/
theorem merger_u983 (s : ℕ) :
    T^[ 11] (1 + 243 * (983 + 4096 * s)) = 28343 + 118098 * s ∧
    T^[ 11] (2 + 729 * (983 + 4096 * s)) = 28343 + 118098 * s := by
  constructor
  · show T^[ 11] (1 + 243 * (983 + 4096 * s)) = 28343 + 118098 * s
    have hstart : (1 + 243 * (983 + 4096 * s)) = 238870 + 995328 * s := by ring
    rw [hstart]
    have h0 : T (238870 + 995328 * s) = 119435 + 497664 * s := by
      rw [T_even (by omega)]; omega
    have h1 : T (119435 + 497664 * s) = 179153 + 746496 * s := by
      rw [T_odd (by omega)]; omega
    have h2 : T (179153 + 746496 * s) = 268730 + 1119744 * s := by
      rw [T_odd (by omega)]; omega
    have h3 : T (268730 + 1119744 * s) = 134365 + 559872 * s := by
      rw [T_even (by omega)]; omega
    have h4 : T (134365 + 559872 * s) = 201548 + 839808 * s := by
      rw [T_odd (by omega)]; omega
    have h5 : T (201548 + 839808 * s) = 100774 + 419904 * s := by
      rw [T_even (by omega)]; omega
    have h6 : T (100774 + 419904 * s) = 50387 + 209952 * s := by
      rw [T_even (by omega)]; omega
    have h7 : T (50387 + 209952 * s) = 75581 + 314928 * s := by
      rw [T_odd (by omega)]; omega
    have h8 : T (75581 + 314928 * s) = 113372 + 472392 * s := by
      rw [T_odd (by omega)]; omega
    have h9 : T (113372 + 472392 * s) = 56686 + 236196 * s := by
      rw [T_even (by omega)]; omega
    have h10 : T (56686 + 236196 * s) = 28343 + 118098 * s := by
      rw [T_even (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
    rfl
  · show T^[ 11] (2 + 729 * (983 + 4096 * s)) = 28343 + 118098 * s
    have hstart : (2 + 729 * (983 + 4096 * s)) = 716609 + 2985984 * s := by ring
    rw [hstart]
    have h0 : T (716609 + 2985984 * s) = 1074914 + 4478976 * s := by
      rw [T_odd (by omega)]; omega
    have h1 : T (1074914 + 4478976 * s) = 537457 + 2239488 * s := by
      rw [T_even (by omega)]; omega
    have h2 : T (537457 + 2239488 * s) = 806186 + 3359232 * s := by
      rw [T_odd (by omega)]; omega
    have h3 : T (806186 + 3359232 * s) = 403093 + 1679616 * s := by
      rw [T_even (by omega)]; omega
    have h4 : T (403093 + 1679616 * s) = 604640 + 2519424 * s := by
      rw [T_odd (by omega)]; omega
    have h5 : T (604640 + 2519424 * s) = 302320 + 1259712 * s := by
      rw [T_even (by omega)]; omega
    have h6 : T (302320 + 1259712 * s) = 151160 + 629856 * s := by
      rw [T_even (by omega)]; omega
    have h7 : T (151160 + 629856 * s) = 75580 + 314928 * s := by
      rw [T_even (by omega)]; omega
    have h8 : T (75580 + 314928 * s) = 37790 + 157464 * s := by
      rw [T_even (by omega)]; omega
    have h9 : T (37790 + 157464 * s) = 18895 + 78732 * s := by
      rw [T_even (by omega)]; omega
    have h10 : T (18895 + 78732 * s) = 28343 + 118098 * s := by
      rw [T_odd (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
    rfl

/-- Merger class `u = 1027 mod 4096`, meeting at clock 11. -/
theorem merger_u1027 (s : ℕ) :
    T^[ 11] (1 + 243 * (1027 + 4096 * s)) = 29612 + 118098 * s ∧
    T^[ 11] (2 + 729 * (1027 + 4096 * s)) = 29612 + 118098 * s := by
  constructor
  · show T^[ 11] (1 + 243 * (1027 + 4096 * s)) = 29612 + 118098 * s
    have hstart : (1 + 243 * (1027 + 4096 * s)) = 249562 + 995328 * s := by ring
    rw [hstart]
    have h0 : T (249562 + 995328 * s) = 124781 + 497664 * s := by
      rw [T_even (by omega)]; omega
    have h1 : T (124781 + 497664 * s) = 187172 + 746496 * s := by
      rw [T_odd (by omega)]; omega
    have h2 : T (187172 + 746496 * s) = 93586 + 373248 * s := by
      rw [T_even (by omega)]; omega
    have h3 : T (93586 + 373248 * s) = 46793 + 186624 * s := by
      rw [T_even (by omega)]; omega
    have h4 : T (46793 + 186624 * s) = 70190 + 279936 * s := by
      rw [T_odd (by omega)]; omega
    have h5 : T (70190 + 279936 * s) = 35095 + 139968 * s := by
      rw [T_even (by omega)]; omega
    have h6 : T (35095 + 139968 * s) = 52643 + 209952 * s := by
      rw [T_odd (by omega)]; omega
    have h7 : T (52643 + 209952 * s) = 78965 + 314928 * s := by
      rw [T_odd (by omega)]; omega
    have h8 : T (78965 + 314928 * s) = 118448 + 472392 * s := by
      rw [T_odd (by omega)]; omega
    have h9 : T (118448 + 472392 * s) = 59224 + 236196 * s := by
      rw [T_even (by omega)]; omega
    have h10 : T (59224 + 236196 * s) = 29612 + 118098 * s := by
      rw [T_even (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
    rfl
  · show T^[ 11] (2 + 729 * (1027 + 4096 * s)) = 29612 + 118098 * s
    have hstart : (2 + 729 * (1027 + 4096 * s)) = 748685 + 2985984 * s := by ring
    rw [hstart]
    have h0 : T (748685 + 2985984 * s) = 1123028 + 4478976 * s := by
      rw [T_odd (by omega)]; omega
    have h1 : T (1123028 + 4478976 * s) = 561514 + 2239488 * s := by
      rw [T_even (by omega)]; omega
    have h2 : T (561514 + 2239488 * s) = 280757 + 1119744 * s := by
      rw [T_even (by omega)]; omega
    have h3 : T (280757 + 1119744 * s) = 421136 + 1679616 * s := by
      rw [T_odd (by omega)]; omega
    have h4 : T (421136 + 1679616 * s) = 210568 + 839808 * s := by
      rw [T_even (by omega)]; omega
    have h5 : T (210568 + 839808 * s) = 105284 + 419904 * s := by
      rw [T_even (by omega)]; omega
    have h6 : T (105284 + 419904 * s) = 52642 + 209952 * s := by
      rw [T_even (by omega)]; omega
    have h7 : T (52642 + 209952 * s) = 26321 + 104976 * s := by
      rw [T_even (by omega)]; omega
    have h8 : T (26321 + 104976 * s) = 39482 + 157464 * s := by
      rw [T_odd (by omega)]; omega
    have h9 : T (39482 + 157464 * s) = 19741 + 78732 * s := by
      rw [T_even (by omega)]; omega
    have h10 : T (19741 + 78732 * s) = 29612 + 118098 * s := by
      rw [T_odd (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
    rfl

/-- Merger class `u = 1204 mod 4096`, meeting at clock 11. -/
theorem merger_u1204 (s : ℕ) :
    T^[ 11] (1 + 243 * (1204 + 4096 * s)) = 34715 + 118098 * s ∧
    T^[ 11] (2 + 729 * (1204 + 4096 * s)) = 34715 + 118098 * s := by
  constructor
  · show T^[ 11] (1 + 243 * (1204 + 4096 * s)) = 34715 + 118098 * s
    have hstart : (1 + 243 * (1204 + 4096 * s)) = 292573 + 995328 * s := by ring
    rw [hstart]
    have h0 : T (292573 + 995328 * s) = 438860 + 1492992 * s := by
      rw [T_odd (by omega)]; omega
    have h1 : T (438860 + 1492992 * s) = 219430 + 746496 * s := by
      rw [T_even (by omega)]; omega
    have h2 : T (219430 + 746496 * s) = 109715 + 373248 * s := by
      rw [T_even (by omega)]; omega
    have h3 : T (109715 + 373248 * s) = 164573 + 559872 * s := by
      rw [T_odd (by omega)]; omega
    have h4 : T (164573 + 559872 * s) = 246860 + 839808 * s := by
      rw [T_odd (by omega)]; omega
    have h5 : T (246860 + 839808 * s) = 123430 + 419904 * s := by
      rw [T_even (by omega)]; omega
    have h6 : T (123430 + 419904 * s) = 61715 + 209952 * s := by
      rw [T_even (by omega)]; omega
    have h7 : T (61715 + 209952 * s) = 92573 + 314928 * s := by
      rw [T_odd (by omega)]; omega
    have h8 : T (92573 + 314928 * s) = 138860 + 472392 * s := by
      rw [T_odd (by omega)]; omega
    have h9 : T (138860 + 472392 * s) = 69430 + 236196 * s := by
      rw [T_even (by omega)]; omega
    have h10 : T (69430 + 236196 * s) = 34715 + 118098 * s := by
      rw [T_even (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
    rfl
  · show T^[ 11] (2 + 729 * (1204 + 4096 * s)) = 34715 + 118098 * s
    have hstart : (2 + 729 * (1204 + 4096 * s)) = 877718 + 2985984 * s := by ring
    rw [hstart]
    have h0 : T (877718 + 2985984 * s) = 438859 + 1492992 * s := by
      rw [T_even (by omega)]; omega
    have h1 : T (438859 + 1492992 * s) = 658289 + 2239488 * s := by
      rw [T_odd (by omega)]; omega
    have h2 : T (658289 + 2239488 * s) = 987434 + 3359232 * s := by
      rw [T_odd (by omega)]; omega
    have h3 : T (987434 + 3359232 * s) = 493717 + 1679616 * s := by
      rw [T_even (by omega)]; omega
    have h4 : T (493717 + 1679616 * s) = 740576 + 2519424 * s := by
      rw [T_odd (by omega)]; omega
    have h5 : T (740576 + 2519424 * s) = 370288 + 1259712 * s := by
      rw [T_even (by omega)]; omega
    have h6 : T (370288 + 1259712 * s) = 185144 + 629856 * s := by
      rw [T_even (by omega)]; omega
    have h7 : T (185144 + 629856 * s) = 92572 + 314928 * s := by
      rw [T_even (by omega)]; omega
    have h8 : T (92572 + 314928 * s) = 46286 + 157464 * s := by
      rw [T_even (by omega)]; omega
    have h9 : T (46286 + 157464 * s) = 23143 + 78732 * s := by
      rw [T_even (by omega)]; omega
    have h10 : T (23143 + 78732 * s) = 34715 + 118098 * s := by
      rw [T_odd (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
    rfl

/-- Merger class `u = 1403 mod 4096`, meeting at clock 11. -/
theorem merger_u1403 (s : ℕ) :
    T^[ 11] (1 + 243 * (1403 + 4096 * s)) = 121358 + 354294 * s ∧
    T^[ 11] (2 + 729 * (1403 + 4096 * s)) = 121358 + 354294 * s := by
  constructor
  · show T^[ 11] (1 + 243 * (1403 + 4096 * s)) = 121358 + 354294 * s
    have hstart : (1 + 243 * (1403 + 4096 * s)) = 340930 + 995328 * s := by ring
    rw [hstart]
    have h0 : T (340930 + 995328 * s) = 170465 + 497664 * s := by
      rw [T_even (by omega)]; omega
    have h1 : T (170465 + 497664 * s) = 255698 + 746496 * s := by
      rw [T_odd (by omega)]; omega
    have h2 : T (255698 + 746496 * s) = 127849 + 373248 * s := by
      rw [T_even (by omega)]; omega
    have h3 : T (127849 + 373248 * s) = 191774 + 559872 * s := by
      rw [T_odd (by omega)]; omega
    have h4 : T (191774 + 559872 * s) = 95887 + 279936 * s := by
      rw [T_even (by omega)]; omega
    have h5 : T (95887 + 279936 * s) = 143831 + 419904 * s := by
      rw [T_odd (by omega)]; omega
    have h6 : T (143831 + 419904 * s) = 215747 + 629856 * s := by
      rw [T_odd (by omega)]; omega
    have h7 : T (215747 + 629856 * s) = 323621 + 944784 * s := by
      rw [T_odd (by omega)]; omega
    have h8 : T (323621 + 944784 * s) = 485432 + 1417176 * s := by
      rw [T_odd (by omega)]; omega
    have h9 : T (485432 + 1417176 * s) = 242716 + 708588 * s := by
      rw [T_even (by omega)]; omega
    have h10 : T (242716 + 708588 * s) = 121358 + 354294 * s := by
      rw [T_even (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
    rfl
  · show T^[ 11] (2 + 729 * (1403 + 4096 * s)) = 121358 + 354294 * s
    have hstart : (2 + 729 * (1403 + 4096 * s)) = 1022789 + 2985984 * s := by ring
    rw [hstart]
    have h0 : T (1022789 + 2985984 * s) = 1534184 + 4478976 * s := by
      rw [T_odd (by omega)]; omega
    have h1 : T (1534184 + 4478976 * s) = 767092 + 2239488 * s := by
      rw [T_even (by omega)]; omega
    have h2 : T (767092 + 2239488 * s) = 383546 + 1119744 * s := by
      rw [T_even (by omega)]; omega
    have h3 : T (383546 + 1119744 * s) = 191773 + 559872 * s := by
      rw [T_even (by omega)]; omega
    have h4 : T (191773 + 559872 * s) = 287660 + 839808 * s := by
      rw [T_odd (by omega)]; omega
    have h5 : T (287660 + 839808 * s) = 143830 + 419904 * s := by
      rw [T_even (by omega)]; omega
    have h6 : T (143830 + 419904 * s) = 71915 + 209952 * s := by
      rw [T_even (by omega)]; omega
    have h7 : T (71915 + 209952 * s) = 107873 + 314928 * s := by
      rw [T_odd (by omega)]; omega
    have h8 : T (107873 + 314928 * s) = 161810 + 472392 * s := by
      rw [T_odd (by omega)]; omega
    have h9 : T (161810 + 472392 * s) = 80905 + 236196 * s := by
      rw [T_even (by omega)]; omega
    have h10 : T (80905 + 236196 * s) = 121358 + 354294 * s := by
      rw [T_odd (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
    rfl

/-- Merger class `u = 1408 mod 4096`, meeting at clock 11. -/
theorem merger_u1408 (s : ℕ) :
    T^[ 11] (1 + 243 * (1408 + 4096 * s)) = 121790 + 354294 * s ∧
    T^[ 11] (2 + 729 * (1408 + 4096 * s)) = 121790 + 354294 * s := by
  constructor
  · show T^[ 11] (1 + 243 * (1408 + 4096 * s)) = 121790 + 354294 * s
    have hstart : (1 + 243 * (1408 + 4096 * s)) = 342145 + 995328 * s := by ring
    rw [hstart]
    have h0 : T (342145 + 995328 * s) = 513218 + 1492992 * s := by
      rw [T_odd (by omega)]; omega
    have h1 : T (513218 + 1492992 * s) = 256609 + 746496 * s := by
      rw [T_even (by omega)]; omega
    have h2 : T (256609 + 746496 * s) = 384914 + 1119744 * s := by
      rw [T_odd (by omega)]; omega
    have h3 : T (384914 + 1119744 * s) = 192457 + 559872 * s := by
      rw [T_even (by omega)]; omega
    have h4 : T (192457 + 559872 * s) = 288686 + 839808 * s := by
      rw [T_odd (by omega)]; omega
    have h5 : T (288686 + 839808 * s) = 144343 + 419904 * s := by
      rw [T_even (by omega)]; omega
    have h6 : T (144343 + 419904 * s) = 216515 + 629856 * s := by
      rw [T_odd (by omega)]; omega
    have h7 : T (216515 + 629856 * s) = 324773 + 944784 * s := by
      rw [T_odd (by omega)]; omega
    have h8 : T (324773 + 944784 * s) = 487160 + 1417176 * s := by
      rw [T_odd (by omega)]; omega
    have h9 : T (487160 + 1417176 * s) = 243580 + 708588 * s := by
      rw [T_even (by omega)]; omega
    have h10 : T (243580 + 708588 * s) = 121790 + 354294 * s := by
      rw [T_even (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
    rfl
  · show T^[ 11] (2 + 729 * (1408 + 4096 * s)) = 121790 + 354294 * s
    have hstart : (2 + 729 * (1408 + 4096 * s)) = 1026434 + 2985984 * s := by ring
    rw [hstart]
    have h0 : T (1026434 + 2985984 * s) = 513217 + 1492992 * s := by
      rw [T_even (by omega)]; omega
    have h1 : T (513217 + 1492992 * s) = 769826 + 2239488 * s := by
      rw [T_odd (by omega)]; omega
    have h2 : T (769826 + 2239488 * s) = 384913 + 1119744 * s := by
      rw [T_even (by omega)]; omega
    have h3 : T (384913 + 1119744 * s) = 577370 + 1679616 * s := by
      rw [T_odd (by omega)]; omega
    have h4 : T (577370 + 1679616 * s) = 288685 + 839808 * s := by
      rw [T_even (by omega)]; omega
    have h5 : T (288685 + 839808 * s) = 433028 + 1259712 * s := by
      rw [T_odd (by omega)]; omega
    have h6 : T (433028 + 1259712 * s) = 216514 + 629856 * s := by
      rw [T_even (by omega)]; omega
    have h7 : T (216514 + 629856 * s) = 108257 + 314928 * s := by
      rw [T_even (by omega)]; omega
    have h8 : T (108257 + 314928 * s) = 162386 + 472392 * s := by
      rw [T_odd (by omega)]; omega
    have h9 : T (162386 + 472392 * s) = 81193 + 236196 * s := by
      rw [T_even (by omega)]; omega
    have h10 : T (81193 + 236196 * s) = 121790 + 354294 * s := by
      rw [T_odd (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
    rfl

/-- Merger class `u = 1440 mod 4096`, meeting at clock 11. -/
theorem merger_u1440 (s : ℕ) :
    T^[ 11] (1 + 243 * (1440 + 4096 * s)) = 373673 + 1062882 * s ∧
    T^[ 11] (2 + 729 * (1440 + 4096 * s)) = 373673 + 1062882 * s := by
  constructor
  · show T^[ 11] (1 + 243 * (1440 + 4096 * s)) = 373673 + 1062882 * s
    have hstart : (1 + 243 * (1440 + 4096 * s)) = 349921 + 995328 * s := by ring
    rw [hstart]
    have h0 : T (349921 + 995328 * s) = 524882 + 1492992 * s := by
      rw [T_odd (by omega)]; omega
    have h1 : T (524882 + 1492992 * s) = 262441 + 746496 * s := by
      rw [T_even (by omega)]; omega
    have h2 : T (262441 + 746496 * s) = 393662 + 1119744 * s := by
      rw [T_odd (by omega)]; omega
    have h3 : T (393662 + 1119744 * s) = 196831 + 559872 * s := by
      rw [T_even (by omega)]; omega
    have h4 : T (196831 + 559872 * s) = 295247 + 839808 * s := by
      rw [T_odd (by omega)]; omega
    have h5 : T (295247 + 839808 * s) = 442871 + 1259712 * s := by
      rw [T_odd (by omega)]; omega
    have h6 : T (442871 + 1259712 * s) = 664307 + 1889568 * s := by
      rw [T_odd (by omega)]; omega
    have h7 : T (664307 + 1889568 * s) = 996461 + 2834352 * s := by
      rw [T_odd (by omega)]; omega
    have h8 : T (996461 + 2834352 * s) = 1494692 + 4251528 * s := by
      rw [T_odd (by omega)]; omega
    have h9 : T (1494692 + 4251528 * s) = 747346 + 2125764 * s := by
      rw [T_even (by omega)]; omega
    have h10 : T (747346 + 2125764 * s) = 373673 + 1062882 * s := by
      rw [T_even (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
    rfl
  · show T^[ 11] (2 + 729 * (1440 + 4096 * s)) = 373673 + 1062882 * s
    have hstart : (2 + 729 * (1440 + 4096 * s)) = 1049762 + 2985984 * s := by ring
    rw [hstart]
    have h0 : T (1049762 + 2985984 * s) = 524881 + 1492992 * s := by
      rw [T_even (by omega)]; omega
    have h1 : T (524881 + 1492992 * s) = 787322 + 2239488 * s := by
      rw [T_odd (by omega)]; omega
    have h2 : T (787322 + 2239488 * s) = 393661 + 1119744 * s := by
      rw [T_even (by omega)]; omega
    have h3 : T (393661 + 1119744 * s) = 590492 + 1679616 * s := by
      rw [T_odd (by omega)]; omega
    have h4 : T (590492 + 1679616 * s) = 295246 + 839808 * s := by
      rw [T_even (by omega)]; omega
    have h5 : T (295246 + 839808 * s) = 147623 + 419904 * s := by
      rw [T_even (by omega)]; omega
    have h6 : T (147623 + 419904 * s) = 221435 + 629856 * s := by
      rw [T_odd (by omega)]; omega
    have h7 : T (221435 + 629856 * s) = 332153 + 944784 * s := by
      rw [T_odd (by omega)]; omega
    have h8 : T (332153 + 944784 * s) = 498230 + 1417176 * s := by
      rw [T_odd (by omega)]; omega
    have h9 : T (498230 + 1417176 * s) = 249115 + 708588 * s := by
      rw [T_even (by omega)]; omega
    have h10 : T (249115 + 708588 * s) = 373673 + 1062882 * s := by
      rw [T_odd (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
    rfl

/-- Merger class `u = 1479 mod 4096`, meeting at clock 11. -/
theorem merger_u1479 (s : ℕ) :
    T^[ 11] (1 + 243 * (1479 + 4096 * s)) = 42644 + 118098 * s ∧
    T^[ 11] (2 + 729 * (1479 + 4096 * s)) = 42644 + 118098 * s := by
  constructor
  · show T^[ 11] (1 + 243 * (1479 + 4096 * s)) = 42644 + 118098 * s
    have hstart : (1 + 243 * (1479 + 4096 * s)) = 359398 + 995328 * s := by ring
    rw [hstart]
    have h0 : T (359398 + 995328 * s) = 179699 + 497664 * s := by
      rw [T_even (by omega)]; omega
    have h1 : T (179699 + 497664 * s) = 269549 + 746496 * s := by
      rw [T_odd (by omega)]; omega
    have h2 : T (269549 + 746496 * s) = 404324 + 1119744 * s := by
      rw [T_odd (by omega)]; omega
    have h3 : T (404324 + 1119744 * s) = 202162 + 559872 * s := by
      rw [T_even (by omega)]; omega
    have h4 : T (202162 + 559872 * s) = 101081 + 279936 * s := by
      rw [T_even (by omega)]; omega
    have h5 : T (101081 + 279936 * s) = 151622 + 419904 * s := by
      rw [T_odd (by omega)]; omega
    have h6 : T (151622 + 419904 * s) = 75811 + 209952 * s := by
      rw [T_even (by omega)]; omega
    have h7 : T (75811 + 209952 * s) = 113717 + 314928 * s := by
      rw [T_odd (by omega)]; omega
    have h8 : T (113717 + 314928 * s) = 170576 + 472392 * s := by
      rw [T_odd (by omega)]; omega
    have h9 : T (170576 + 472392 * s) = 85288 + 236196 * s := by
      rw [T_even (by omega)]; omega
    have h10 : T (85288 + 236196 * s) = 42644 + 118098 * s := by
      rw [T_even (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
    rfl
  · show T^[ 11] (2 + 729 * (1479 + 4096 * s)) = 42644 + 118098 * s
    have hstart : (2 + 729 * (1479 + 4096 * s)) = 1078193 + 2985984 * s := by ring
    rw [hstart]
    have h0 : T (1078193 + 2985984 * s) = 1617290 + 4478976 * s := by
      rw [T_odd (by omega)]; omega
    have h1 : T (1617290 + 4478976 * s) = 808645 + 2239488 * s := by
      rw [T_even (by omega)]; omega
    have h2 : T (808645 + 2239488 * s) = 1212968 + 3359232 * s := by
      rw [T_odd (by omega)]; omega
    have h3 : T (1212968 + 3359232 * s) = 606484 + 1679616 * s := by
      rw [T_even (by omega)]; omega
    have h4 : T (606484 + 1679616 * s) = 303242 + 839808 * s := by
      rw [T_even (by omega)]; omega
    have h5 : T (303242 + 839808 * s) = 151621 + 419904 * s := by
      rw [T_even (by omega)]; omega
    have h6 : T (151621 + 419904 * s) = 227432 + 629856 * s := by
      rw [T_odd (by omega)]; omega
    have h7 : T (227432 + 629856 * s) = 113716 + 314928 * s := by
      rw [T_even (by omega)]; omega
    have h8 : T (113716 + 314928 * s) = 56858 + 157464 * s := by
      rw [T_even (by omega)]; omega
    have h9 : T (56858 + 157464 * s) = 28429 + 78732 * s := by
      rw [T_even (by omega)]; omega
    have h10 : T (28429 + 78732 * s) = 42644 + 118098 * s := by
      rw [T_odd (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
    rfl

/-- Merger class `u = 1700 mod 4096`, meeting at clock 11. -/
theorem merger_u1700 (s : ℕ) :
    T^[ 11] (1 + 243 * (1700 + 4096 * s)) = 49016 + 118098 * s ∧
    T^[ 11] (2 + 729 * (1700 + 4096 * s)) = 49016 + 118098 * s := by
  constructor
  · show T^[ 11] (1 + 243 * (1700 + 4096 * s)) = 49016 + 118098 * s
    have hstart : (1 + 243 * (1700 + 4096 * s)) = 413101 + 995328 * s := by ring
    rw [hstart]
    have h0 : T (413101 + 995328 * s) = 619652 + 1492992 * s := by
      rw [T_odd (by omega)]; omega
    have h1 : T (619652 + 1492992 * s) = 309826 + 746496 * s := by
      rw [T_even (by omega)]; omega
    have h2 : T (309826 + 746496 * s) = 154913 + 373248 * s := by
      rw [T_even (by omega)]; omega
    have h3 : T (154913 + 373248 * s) = 232370 + 559872 * s := by
      rw [T_odd (by omega)]; omega
    have h4 : T (232370 + 559872 * s) = 116185 + 279936 * s := by
      rw [T_even (by omega)]; omega
    have h5 : T (116185 + 279936 * s) = 174278 + 419904 * s := by
      rw [T_odd (by omega)]; omega
    have h6 : T (174278 + 419904 * s) = 87139 + 209952 * s := by
      rw [T_even (by omega)]; omega
    have h7 : T (87139 + 209952 * s) = 130709 + 314928 * s := by
      rw [T_odd (by omega)]; omega
    have h8 : T (130709 + 314928 * s) = 196064 + 472392 * s := by
      rw [T_odd (by omega)]; omega
    have h9 : T (196064 + 472392 * s) = 98032 + 236196 * s := by
      rw [T_even (by omega)]; omega
    have h10 : T (98032 + 236196 * s) = 49016 + 118098 * s := by
      rw [T_even (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
    rfl
  · show T^[ 11] (2 + 729 * (1700 + 4096 * s)) = 49016 + 118098 * s
    have hstart : (2 + 729 * (1700 + 4096 * s)) = 1239302 + 2985984 * s := by ring
    rw [hstart]
    have h0 : T (1239302 + 2985984 * s) = 619651 + 1492992 * s := by
      rw [T_even (by omega)]; omega
    have h1 : T (619651 + 1492992 * s) = 929477 + 2239488 * s := by
      rw [T_odd (by omega)]; omega
    have h2 : T (929477 + 2239488 * s) = 1394216 + 3359232 * s := by
      rw [T_odd (by omega)]; omega
    have h3 : T (1394216 + 3359232 * s) = 697108 + 1679616 * s := by
      rw [T_even (by omega)]; omega
    have h4 : T (697108 + 1679616 * s) = 348554 + 839808 * s := by
      rw [T_even (by omega)]; omega
    have h5 : T (348554 + 839808 * s) = 174277 + 419904 * s := by
      rw [T_even (by omega)]; omega
    have h6 : T (174277 + 419904 * s) = 261416 + 629856 * s := by
      rw [T_odd (by omega)]; omega
    have h7 : T (261416 + 629856 * s) = 130708 + 314928 * s := by
      rw [T_even (by omega)]; omega
    have h8 : T (130708 + 314928 * s) = 65354 + 157464 * s := by
      rw [T_even (by omega)]; omega
    have h9 : T (65354 + 157464 * s) = 32677 + 78732 * s := by
      rw [T_even (by omega)]; omega
    have h10 : T (32677 + 78732 * s) = 49016 + 118098 * s := by
      rw [T_odd (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
    rfl

/-- Merger class `u = 2142 mod 4096`, meeting at clock 11. -/
theorem merger_u2142 (s : ℕ) :
    T^[ 11] (1 + 243 * (2142 + 4096 * s)) = 61760 + 118098 * s ∧
    T^[ 11] (2 + 729 * (2142 + 4096 * s)) = 61760 + 118098 * s := by
  constructor
  · show T^[ 11] (1 + 243 * (2142 + 4096 * s)) = 61760 + 118098 * s
    have hstart : (1 + 243 * (2142 + 4096 * s)) = 520507 + 995328 * s := by ring
    rw [hstart]
    have h0 : T (520507 + 995328 * s) = 780761 + 1492992 * s := by
      rw [T_odd (by omega)]; omega
    have h1 : T (780761 + 1492992 * s) = 1171142 + 2239488 * s := by
      rw [T_odd (by omega)]; omega
    have h2 : T (1171142 + 2239488 * s) = 585571 + 1119744 * s := by
      rw [T_even (by omega)]; omega
    have h3 : T (585571 + 1119744 * s) = 878357 + 1679616 * s := by
      rw [T_odd (by omega)]; omega
    have h4 : T (878357 + 1679616 * s) = 1317536 + 2519424 * s := by
      rw [T_odd (by omega)]; omega
    have h5 : T (1317536 + 2519424 * s) = 658768 + 1259712 * s := by
      rw [T_even (by omega)]; omega
    have h6 : T (658768 + 1259712 * s) = 329384 + 629856 * s := by
      rw [T_even (by omega)]; omega
    have h7 : T (329384 + 629856 * s) = 164692 + 314928 * s := by
      rw [T_even (by omega)]; omega
    have h8 : T (164692 + 314928 * s) = 82346 + 157464 * s := by
      rw [T_even (by omega)]; omega
    have h9 : T (82346 + 157464 * s) = 41173 + 78732 * s := by
      rw [T_even (by omega)]; omega
    have h10 : T (41173 + 78732 * s) = 61760 + 118098 * s := by
      rw [T_odd (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
    rfl
  · show T^[ 11] (2 + 729 * (2142 + 4096 * s)) = 61760 + 118098 * s
    have hstart : (2 + 729 * (2142 + 4096 * s)) = 1561520 + 2985984 * s := by ring
    rw [hstart]
    have h0 : T (1561520 + 2985984 * s) = 780760 + 1492992 * s := by
      rw [T_even (by omega)]; omega
    have h1 : T (780760 + 1492992 * s) = 390380 + 746496 * s := by
      rw [T_even (by omega)]; omega
    have h2 : T (390380 + 746496 * s) = 195190 + 373248 * s := by
      rw [T_even (by omega)]; omega
    have h3 : T (195190 + 373248 * s) = 97595 + 186624 * s := by
      rw [T_even (by omega)]; omega
    have h4 : T (97595 + 186624 * s) = 146393 + 279936 * s := by
      rw [T_odd (by omega)]; omega
    have h5 : T (146393 + 279936 * s) = 219590 + 419904 * s := by
      rw [T_odd (by omega)]; omega
    have h6 : T (219590 + 419904 * s) = 109795 + 209952 * s := by
      rw [T_even (by omega)]; omega
    have h7 : T (109795 + 209952 * s) = 164693 + 314928 * s := by
      rw [T_odd (by omega)]; omega
    have h8 : T (164693 + 314928 * s) = 247040 + 472392 * s := by
      rw [T_odd (by omega)]; omega
    have h9 : T (247040 + 472392 * s) = 123520 + 236196 * s := by
      rw [T_even (by omega)]; omega
    have h10 : T (123520 + 236196 * s) = 61760 + 118098 * s := by
      rw [T_even (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
    rfl

/-- Merger class `u = 2201 mod 4096`, meeting at clock 11. -/
theorem merger_u2201 (s : ℕ) :
    T^[ 11] (1 + 243 * (2201 + 4096 * s)) = 63461 + 118098 * s ∧
    T^[ 11] (2 + 729 * (2201 + 4096 * s)) = 63461 + 118098 * s := by
  constructor
  · show T^[ 11] (1 + 243 * (2201 + 4096 * s)) = 63461 + 118098 * s
    have hstart : (1 + 243 * (2201 + 4096 * s)) = 534844 + 995328 * s := by ring
    rw [hstart]
    have h0 : T (534844 + 995328 * s) = 267422 + 497664 * s := by
      rw [T_even (by omega)]; omega
    have h1 : T (267422 + 497664 * s) = 133711 + 248832 * s := by
      rw [T_even (by omega)]; omega
    have h2 : T (133711 + 248832 * s) = 200567 + 373248 * s := by
      rw [T_odd (by omega)]; omega
    have h3 : T (200567 + 373248 * s) = 300851 + 559872 * s := by
      rw [T_odd (by omega)]; omega
    have h4 : T (300851 + 559872 * s) = 451277 + 839808 * s := by
      rw [T_odd (by omega)]; omega
    have h5 : T (451277 + 839808 * s) = 676916 + 1259712 * s := by
      rw [T_odd (by omega)]; omega
    have h6 : T (676916 + 1259712 * s) = 338458 + 629856 * s := by
      rw [T_even (by omega)]; omega
    have h7 : T (338458 + 629856 * s) = 169229 + 314928 * s := by
      rw [T_even (by omega)]; omega
    have h8 : T (169229 + 314928 * s) = 253844 + 472392 * s := by
      rw [T_odd (by omega)]; omega
    have h9 : T (253844 + 472392 * s) = 126922 + 236196 * s := by
      rw [T_even (by omega)]; omega
    have h10 : T (126922 + 236196 * s) = 63461 + 118098 * s := by
      rw [T_even (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
    rfl
  · show T^[ 11] (2 + 729 * (2201 + 4096 * s)) = 63461 + 118098 * s
    have hstart : (2 + 729 * (2201 + 4096 * s)) = 1604531 + 2985984 * s := by ring
    rw [hstart]
    have h0 : T (1604531 + 2985984 * s) = 2406797 + 4478976 * s := by
      rw [T_odd (by omega)]; omega
    have h1 : T (2406797 + 4478976 * s) = 3610196 + 6718464 * s := by
      rw [T_odd (by omega)]; omega
    have h2 : T (3610196 + 6718464 * s) = 1805098 + 3359232 * s := by
      rw [T_even (by omega)]; omega
    have h3 : T (1805098 + 3359232 * s) = 902549 + 1679616 * s := by
      rw [T_even (by omega)]; omega
    have h4 : T (902549 + 1679616 * s) = 1353824 + 2519424 * s := by
      rw [T_odd (by omega)]; omega
    have h5 : T (1353824 + 2519424 * s) = 676912 + 1259712 * s := by
      rw [T_even (by omega)]; omega
    have h6 : T (676912 + 1259712 * s) = 338456 + 629856 * s := by
      rw [T_even (by omega)]; omega
    have h7 : T (338456 + 629856 * s) = 169228 + 314928 * s := by
      rw [T_even (by omega)]; omega
    have h8 : T (169228 + 314928 * s) = 84614 + 157464 * s := by
      rw [T_even (by omega)]; omega
    have h9 : T (84614 + 157464 * s) = 42307 + 78732 * s := by
      rw [T_even (by omega)]; omega
    have h10 : T (42307 + 78732 * s) = 63461 + 118098 * s := by
      rw [T_odd (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
    rfl

/-- Merger class `u = 2351 mod 4096`, meeting at clock 11. -/
theorem merger_u2351 (s : ℕ) :
    T^[ 11] (1 + 243 * (2351 + 4096 * s)) = 203357 + 354294 * s ∧
    T^[ 11] (2 + 729 * (2351 + 4096 * s)) = 203357 + 354294 * s := by
  constructor
  · show T^[ 11] (1 + 243 * (2351 + 4096 * s)) = 203357 + 354294 * s
    have hstart : (1 + 243 * (2351 + 4096 * s)) = 571294 + 995328 * s := by ring
    rw [hstart]
    have h0 : T (571294 + 995328 * s) = 285647 + 497664 * s := by
      rw [T_even (by omega)]; omega
    have h1 : T (285647 + 497664 * s) = 428471 + 746496 * s := by
      rw [T_odd (by omega)]; omega
    have h2 : T (428471 + 746496 * s) = 642707 + 1119744 * s := by
      rw [T_odd (by omega)]; omega
    have h3 : T (642707 + 1119744 * s) = 964061 + 1679616 * s := by
      rw [T_odd (by omega)]; omega
    have h4 : T (964061 + 1679616 * s) = 1446092 + 2519424 * s := by
      rw [T_odd (by omega)]; omega
    have h5 : T (1446092 + 2519424 * s) = 723046 + 1259712 * s := by
      rw [T_even (by omega)]; omega
    have h6 : T (723046 + 1259712 * s) = 361523 + 629856 * s := by
      rw [T_even (by omega)]; omega
    have h7 : T (361523 + 629856 * s) = 542285 + 944784 * s := by
      rw [T_odd (by omega)]; omega
    have h8 : T (542285 + 944784 * s) = 813428 + 1417176 * s := by
      rw [T_odd (by omega)]; omega
    have h9 : T (813428 + 1417176 * s) = 406714 + 708588 * s := by
      rw [T_even (by omega)]; omega
    have h10 : T (406714 + 708588 * s) = 203357 + 354294 * s := by
      rw [T_even (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
    rfl
  · show T^[ 11] (2 + 729 * (2351 + 4096 * s)) = 203357 + 354294 * s
    have hstart : (2 + 729 * (2351 + 4096 * s)) = 1713881 + 2985984 * s := by ring
    rw [hstart]
    have h0 : T (1713881 + 2985984 * s) = 2570822 + 4478976 * s := by
      rw [T_odd (by omega)]; omega
    have h1 : T (2570822 + 4478976 * s) = 1285411 + 2239488 * s := by
      rw [T_even (by omega)]; omega
    have h2 : T (1285411 + 2239488 * s) = 1928117 + 3359232 * s := by
      rw [T_odd (by omega)]; omega
    have h3 : T (1928117 + 3359232 * s) = 2892176 + 5038848 * s := by
      rw [T_odd (by omega)]; omega
    have h4 : T (2892176 + 5038848 * s) = 1446088 + 2519424 * s := by
      rw [T_even (by omega)]; omega
    have h5 : T (1446088 + 2519424 * s) = 723044 + 1259712 * s := by
      rw [T_even (by omega)]; omega
    have h6 : T (723044 + 1259712 * s) = 361522 + 629856 * s := by
      rw [T_even (by omega)]; omega
    have h7 : T (361522 + 629856 * s) = 180761 + 314928 * s := by
      rw [T_even (by omega)]; omega
    have h8 : T (180761 + 314928 * s) = 271142 + 472392 * s := by
      rw [T_odd (by omega)]; omega
    have h9 : T (271142 + 472392 * s) = 135571 + 236196 * s := by
      rw [T_even (by omega)]; omega
    have h10 : T (135571 + 236196 * s) = 203357 + 354294 * s := by
      rw [T_odd (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
    rfl

/-- Merger class `u = 2363 mod 4096`, meeting at clock 11. -/
theorem merger_u2363 (s : ℕ) :
    T^[ 11] (1 + 243 * (2363 + 4096 * s)) = 68132 + 118098 * s ∧
    T^[ 11] (2 + 729 * (2363 + 4096 * s)) = 68132 + 118098 * s := by
  constructor
  · show T^[ 11] (1 + 243 * (2363 + 4096 * s)) = 68132 + 118098 * s
    have hstart : (1 + 243 * (2363 + 4096 * s)) = 574210 + 995328 * s := by ring
    rw [hstart]
    have h0 : T (574210 + 995328 * s) = 287105 + 497664 * s := by
      rw [T_even (by omega)]; omega
    have h1 : T (287105 + 497664 * s) = 430658 + 746496 * s := by
      rw [T_odd (by omega)]; omega
    have h2 : T (430658 + 746496 * s) = 215329 + 373248 * s := by
      rw [T_even (by omega)]; omega
    have h3 : T (215329 + 373248 * s) = 322994 + 559872 * s := by
      rw [T_odd (by omega)]; omega
    have h4 : T (322994 + 559872 * s) = 161497 + 279936 * s := by
      rw [T_even (by omega)]; omega
    have h5 : T (161497 + 279936 * s) = 242246 + 419904 * s := by
      rw [T_odd (by omega)]; omega
    have h6 : T (242246 + 419904 * s) = 121123 + 209952 * s := by
      rw [T_even (by omega)]; omega
    have h7 : T (121123 + 209952 * s) = 181685 + 314928 * s := by
      rw [T_odd (by omega)]; omega
    have h8 : T (181685 + 314928 * s) = 272528 + 472392 * s := by
      rw [T_odd (by omega)]; omega
    have h9 : T (272528 + 472392 * s) = 136264 + 236196 * s := by
      rw [T_even (by omega)]; omega
    have h10 : T (136264 + 236196 * s) = 68132 + 118098 * s := by
      rw [T_even (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
    rfl
  · show T^[ 11] (2 + 729 * (2363 + 4096 * s)) = 68132 + 118098 * s
    have hstart : (2 + 729 * (2363 + 4096 * s)) = 1722629 + 2985984 * s := by ring
    rw [hstart]
    have h0 : T (1722629 + 2985984 * s) = 2583944 + 4478976 * s := by
      rw [T_odd (by omega)]; omega
    have h1 : T (2583944 + 4478976 * s) = 1291972 + 2239488 * s := by
      rw [T_even (by omega)]; omega
    have h2 : T (1291972 + 2239488 * s) = 645986 + 1119744 * s := by
      rw [T_even (by omega)]; omega
    have h3 : T (645986 + 1119744 * s) = 322993 + 559872 * s := by
      rw [T_even (by omega)]; omega
    have h4 : T (322993 + 559872 * s) = 484490 + 839808 * s := by
      rw [T_odd (by omega)]; omega
    have h5 : T (484490 + 839808 * s) = 242245 + 419904 * s := by
      rw [T_even (by omega)]; omega
    have h6 : T (242245 + 419904 * s) = 363368 + 629856 * s := by
      rw [T_odd (by omega)]; omega
    have h7 : T (363368 + 629856 * s) = 181684 + 314928 * s := by
      rw [T_even (by omega)]; omega
    have h8 : T (181684 + 314928 * s) = 90842 + 157464 * s := by
      rw [T_even (by omega)]; omega
    have h9 : T (90842 + 157464 * s) = 45421 + 78732 * s := by
      rw [T_even (by omega)]; omega
    have h10 : T (45421 + 78732 * s) = 68132 + 118098 * s := by
      rw [T_odd (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
    rfl

/-- Merger class `u = 2442 mod 4096`, meeting at clock 11. -/
theorem merger_u2442 (s : ℕ) :
    T^[ 11] (1 + 243 * (2442 + 4096 * s)) = 5703149 + 9565938 * s ∧
    T^[ 11] (2 + 729 * (2442 + 4096 * s)) = 5703149 + 9565938 * s := by
  constructor
  · show T^[ 11] (1 + 243 * (2442 + 4096 * s)) = 5703149 + 9565938 * s
    have hstart : (1 + 243 * (2442 + 4096 * s)) = 593407 + 995328 * s := by ring
    rw [hstart]
    have h0 : T (593407 + 995328 * s) = 890111 + 1492992 * s := by
      rw [T_odd (by omega)]; omega
    have h1 : T (890111 + 1492992 * s) = 1335167 + 2239488 * s := by
      rw [T_odd (by omega)]; omega
    have h2 : T (1335167 + 2239488 * s) = 2002751 + 3359232 * s := by
      rw [T_odd (by omega)]; omega
    have h3 : T (2002751 + 3359232 * s) = 3004127 + 5038848 * s := by
      rw [T_odd (by omega)]; omega
    have h4 : T (3004127 + 5038848 * s) = 4506191 + 7558272 * s := by
      rw [T_odd (by omega)]; omega
    have h5 : T (4506191 + 7558272 * s) = 6759287 + 11337408 * s := by
      rw [T_odd (by omega)]; omega
    have h6 : T (6759287 + 11337408 * s) = 10138931 + 17006112 * s := by
      rw [T_odd (by omega)]; omega
    have h7 : T (10138931 + 17006112 * s) = 15208397 + 25509168 * s := by
      rw [T_odd (by omega)]; omega
    have h8 : T (15208397 + 25509168 * s) = 22812596 + 38263752 * s := by
      rw [T_odd (by omega)]; omega
    have h9 : T (22812596 + 38263752 * s) = 11406298 + 19131876 * s := by
      rw [T_even (by omega)]; omega
    have h10 : T (11406298 + 19131876 * s) = 5703149 + 9565938 * s := by
      rw [T_even (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
    rfl
  · show T^[ 11] (2 + 729 * (2442 + 4096 * s)) = 5703149 + 9565938 * s
    have hstart : (2 + 729 * (2442 + 4096 * s)) = 1780220 + 2985984 * s := by ring
    rw [hstart]
    have h0 : T (1780220 + 2985984 * s) = 890110 + 1492992 * s := by
      rw [T_even (by omega)]; omega
    have h1 : T (890110 + 1492992 * s) = 445055 + 746496 * s := by
      rw [T_even (by omega)]; omega
    have h2 : T (445055 + 746496 * s) = 667583 + 1119744 * s := by
      rw [T_odd (by omega)]; omega
    have h3 : T (667583 + 1119744 * s) = 1001375 + 1679616 * s := by
      rw [T_odd (by omega)]; omega
    have h4 : T (1001375 + 1679616 * s) = 1502063 + 2519424 * s := by
      rw [T_odd (by omega)]; omega
    have h5 : T (1502063 + 2519424 * s) = 2253095 + 3779136 * s := by
      rw [T_odd (by omega)]; omega
    have h6 : T (2253095 + 3779136 * s) = 3379643 + 5668704 * s := by
      rw [T_odd (by omega)]; omega
    have h7 : T (3379643 + 5668704 * s) = 5069465 + 8503056 * s := by
      rw [T_odd (by omega)]; omega
    have h8 : T (5069465 + 8503056 * s) = 7604198 + 12754584 * s := by
      rw [T_odd (by omega)]; omega
    have h9 : T (7604198 + 12754584 * s) = 3802099 + 6377292 * s := by
      rw [T_even (by omega)]; omega
    have h10 : T (3802099 + 6377292 * s) = 5703149 + 9565938 * s := by
      rw [T_odd (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
    rfl

/-- Merger class `u = 2530 mod 4096`, meeting at clock 11. -/
theorem merger_u2530 (s : ℕ) :
    T^[ 11] (1 + 243 * (2530 + 4096 * s)) = 72947 + 118098 * s ∧
    T^[ 11] (2 + 729 * (2530 + 4096 * s)) = 72947 + 118098 * s := by
  constructor
  · show T^[ 11] (1 + 243 * (2530 + 4096 * s)) = 72947 + 118098 * s
    have hstart : (1 + 243 * (2530 + 4096 * s)) = 614791 + 995328 * s := by ring
    rw [hstart]
    have h0 : T (614791 + 995328 * s) = 922187 + 1492992 * s := by
      rw [T_odd (by omega)]; omega
    have h1 : T (922187 + 1492992 * s) = 1383281 + 2239488 * s := by
      rw [T_odd (by omega)]; omega
    have h2 : T (1383281 + 2239488 * s) = 2074922 + 3359232 * s := by
      rw [T_odd (by omega)]; omega
    have h3 : T (2074922 + 3359232 * s) = 1037461 + 1679616 * s := by
      rw [T_even (by omega)]; omega
    have h4 : T (1037461 + 1679616 * s) = 1556192 + 2519424 * s := by
      rw [T_odd (by omega)]; omega
    have h5 : T (1556192 + 2519424 * s) = 778096 + 1259712 * s := by
      rw [T_even (by omega)]; omega
    have h6 : T (778096 + 1259712 * s) = 389048 + 629856 * s := by
      rw [T_even (by omega)]; omega
    have h7 : T (389048 + 629856 * s) = 194524 + 314928 * s := by
      rw [T_even (by omega)]; omega
    have h8 : T (194524 + 314928 * s) = 97262 + 157464 * s := by
      rw [T_even (by omega)]; omega
    have h9 : T (97262 + 157464 * s) = 48631 + 78732 * s := by
      rw [T_even (by omega)]; omega
    have h10 : T (48631 + 78732 * s) = 72947 + 118098 * s := by
      rw [T_odd (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
    rfl
  · show T^[ 11] (2 + 729 * (2530 + 4096 * s)) = 72947 + 118098 * s
    have hstart : (2 + 729 * (2530 + 4096 * s)) = 1844372 + 2985984 * s := by ring
    rw [hstart]
    have h0 : T (1844372 + 2985984 * s) = 922186 + 1492992 * s := by
      rw [T_even (by omega)]; omega
    have h1 : T (922186 + 1492992 * s) = 461093 + 746496 * s := by
      rw [T_even (by omega)]; omega
    have h2 : T (461093 + 746496 * s) = 691640 + 1119744 * s := by
      rw [T_odd (by omega)]; omega
    have h3 : T (691640 + 1119744 * s) = 345820 + 559872 * s := by
      rw [T_even (by omega)]; omega
    have h4 : T (345820 + 559872 * s) = 172910 + 279936 * s := by
      rw [T_even (by omega)]; omega
    have h5 : T (172910 + 279936 * s) = 86455 + 139968 * s := by
      rw [T_even (by omega)]; omega
    have h6 : T (86455 + 139968 * s) = 129683 + 209952 * s := by
      rw [T_odd (by omega)]; omega
    have h7 : T (129683 + 209952 * s) = 194525 + 314928 * s := by
      rw [T_odd (by omega)]; omega
    have h8 : T (194525 + 314928 * s) = 291788 + 472392 * s := by
      rw [T_odd (by omega)]; omega
    have h9 : T (291788 + 472392 * s) = 145894 + 236196 * s := by
      rw [T_even (by omega)]; omega
    have h10 : T (145894 + 236196 * s) = 72947 + 118098 * s := by
      rw [T_even (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
    rfl

/-- Merger class `u = 2567 mod 4096`, meeting at clock 11. -/
theorem merger_u2567 (s : ℕ) :
    T^[ 11] (1 + 243 * (2567 + 4096 * s)) = 222041 + 354294 * s ∧
    T^[ 11] (2 + 729 * (2567 + 4096 * s)) = 222041 + 354294 * s := by
  constructor
  · show T^[ 11] (1 + 243 * (2567 + 4096 * s)) = 222041 + 354294 * s
    have hstart : (1 + 243 * (2567 + 4096 * s)) = 623782 + 995328 * s := by ring
    rw [hstart]
    have h0 : T (623782 + 995328 * s) = 311891 + 497664 * s := by
      rw [T_even (by omega)]; omega
    have h1 : T (311891 + 497664 * s) = 467837 + 746496 * s := by
      rw [T_odd (by omega)]; omega
    have h2 : T (467837 + 746496 * s) = 701756 + 1119744 * s := by
      rw [T_odd (by omega)]; omega
    have h3 : T (701756 + 1119744 * s) = 350878 + 559872 * s := by
      rw [T_even (by omega)]; omega
    have h4 : T (350878 + 559872 * s) = 175439 + 279936 * s := by
      rw [T_even (by omega)]; omega
    have h5 : T (175439 + 279936 * s) = 263159 + 419904 * s := by
      rw [T_odd (by omega)]; omega
    have h6 : T (263159 + 419904 * s) = 394739 + 629856 * s := by
      rw [T_odd (by omega)]; omega
    have h7 : T (394739 + 629856 * s) = 592109 + 944784 * s := by
      rw [T_odd (by omega)]; omega
    have h8 : T (592109 + 944784 * s) = 888164 + 1417176 * s := by
      rw [T_odd (by omega)]; omega
    have h9 : T (888164 + 1417176 * s) = 444082 + 708588 * s := by
      rw [T_even (by omega)]; omega
    have h10 : T (444082 + 708588 * s) = 222041 + 354294 * s := by
      rw [T_even (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
    rfl
  · show T^[ 11] (2 + 729 * (2567 + 4096 * s)) = 222041 + 354294 * s
    have hstart : (2 + 729 * (2567 + 4096 * s)) = 1871345 + 2985984 * s := by ring
    rw [hstart]
    have h0 : T (1871345 + 2985984 * s) = 2807018 + 4478976 * s := by
      rw [T_odd (by omega)]; omega
    have h1 : T (2807018 + 4478976 * s) = 1403509 + 2239488 * s := by
      rw [T_even (by omega)]; omega
    have h2 : T (1403509 + 2239488 * s) = 2105264 + 3359232 * s := by
      rw [T_odd (by omega)]; omega
    have h3 : T (2105264 + 3359232 * s) = 1052632 + 1679616 * s := by
      rw [T_even (by omega)]; omega
    have h4 : T (1052632 + 1679616 * s) = 526316 + 839808 * s := by
      rw [T_even (by omega)]; omega
    have h5 : T (526316 + 839808 * s) = 263158 + 419904 * s := by
      rw [T_even (by omega)]; omega
    have h6 : T (263158 + 419904 * s) = 131579 + 209952 * s := by
      rw [T_even (by omega)]; omega
    have h7 : T (131579 + 209952 * s) = 197369 + 314928 * s := by
      rw [T_odd (by omega)]; omega
    have h8 : T (197369 + 314928 * s) = 296054 + 472392 * s := by
      rw [T_odd (by omega)]; omega
    have h9 : T (296054 + 472392 * s) = 148027 + 236196 * s := by
      rw [T_even (by omega)]; omega
    have h10 : T (148027 + 236196 * s) = 222041 + 354294 * s := by
      rw [T_odd (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
    rfl

/-- Merger class `u = 2574 mod 4096`, meeting at clock 11. -/
theorem merger_u2574 (s : ℕ) :
    T^[ 11] (1 + 243 * (2574 + 4096 * s)) = 74216 + 118098 * s ∧
    T^[ 11] (2 + 729 * (2574 + 4096 * s)) = 74216 + 118098 * s := by
  constructor
  · show T^[ 11] (1 + 243 * (2574 + 4096 * s)) = 74216 + 118098 * s
    have hstart : (1 + 243 * (2574 + 4096 * s)) = 625483 + 995328 * s := by ring
    rw [hstart]
    have h0 : T (625483 + 995328 * s) = 938225 + 1492992 * s := by
      rw [T_odd (by omega)]; omega
    have h1 : T (938225 + 1492992 * s) = 1407338 + 2239488 * s := by
      rw [T_odd (by omega)]; omega
    have h2 : T (1407338 + 2239488 * s) = 703669 + 1119744 * s := by
      rw [T_even (by omega)]; omega
    have h3 : T (703669 + 1119744 * s) = 1055504 + 1679616 * s := by
      rw [T_odd (by omega)]; omega
    have h4 : T (1055504 + 1679616 * s) = 527752 + 839808 * s := by
      rw [T_even (by omega)]; omega
    have h5 : T (527752 + 839808 * s) = 263876 + 419904 * s := by
      rw [T_even (by omega)]; omega
    have h6 : T (263876 + 419904 * s) = 131938 + 209952 * s := by
      rw [T_even (by omega)]; omega
    have h7 : T (131938 + 209952 * s) = 65969 + 104976 * s := by
      rw [T_even (by omega)]; omega
    have h8 : T (65969 + 104976 * s) = 98954 + 157464 * s := by
      rw [T_odd (by omega)]; omega
    have h9 : T (98954 + 157464 * s) = 49477 + 78732 * s := by
      rw [T_even (by omega)]; omega
    have h10 : T (49477 + 78732 * s) = 74216 + 118098 * s := by
      rw [T_odd (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
    rfl
  · show T^[ 11] (2 + 729 * (2574 + 4096 * s)) = 74216 + 118098 * s
    have hstart : (2 + 729 * (2574 + 4096 * s)) = 1876448 + 2985984 * s := by ring
    rw [hstart]
    have h0 : T (1876448 + 2985984 * s) = 938224 + 1492992 * s := by
      rw [T_even (by omega)]; omega
    have h1 : T (938224 + 1492992 * s) = 469112 + 746496 * s := by
      rw [T_even (by omega)]; omega
    have h2 : T (469112 + 746496 * s) = 234556 + 373248 * s := by
      rw [T_even (by omega)]; omega
    have h3 : T (234556 + 373248 * s) = 117278 + 186624 * s := by
      rw [T_even (by omega)]; omega
    have h4 : T (117278 + 186624 * s) = 58639 + 93312 * s := by
      rw [T_even (by omega)]; omega
    have h5 : T (58639 + 93312 * s) = 87959 + 139968 * s := by
      rw [T_odd (by omega)]; omega
    have h6 : T (87959 + 139968 * s) = 131939 + 209952 * s := by
      rw [T_odd (by omega)]; omega
    have h7 : T (131939 + 209952 * s) = 197909 + 314928 * s := by
      rw [T_odd (by omega)]; omega
    have h8 : T (197909 + 314928 * s) = 296864 + 472392 * s := by
      rw [T_odd (by omega)]; omega
    have h9 : T (296864 + 472392 * s) = 148432 + 236196 * s := by
      rw [T_even (by omega)]; omega
    have h10 : T (148432 + 236196 * s) = 74216 + 118098 * s := by
      rw [T_even (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
    rfl

/-- Merger class `u = 2633 mod 4096`, meeting at clock 11. -/
theorem merger_u2633 (s : ℕ) :
    T^[ 11] (1 + 243 * (2633 + 4096 * s)) = 75917 + 118098 * s ∧
    T^[ 11] (2 + 729 * (2633 + 4096 * s)) = 75917 + 118098 * s := by
  constructor
  · show T^[ 11] (1 + 243 * (2633 + 4096 * s)) = 75917 + 118098 * s
    have hstart : (1 + 243 * (2633 + 4096 * s)) = 639820 + 995328 * s := by ring
    rw [hstart]
    have h0 : T (639820 + 995328 * s) = 319910 + 497664 * s := by
      rw [T_even (by omega)]; omega
    have h1 : T (319910 + 497664 * s) = 159955 + 248832 * s := by
      rw [T_even (by omega)]; omega
    have h2 : T (159955 + 248832 * s) = 239933 + 373248 * s := by
      rw [T_odd (by omega)]; omega
    have h3 : T (239933 + 373248 * s) = 359900 + 559872 * s := by
      rw [T_odd (by omega)]; omega
    have h4 : T (359900 + 559872 * s) = 179950 + 279936 * s := by
      rw [T_even (by omega)]; omega
    have h5 : T (179950 + 279936 * s) = 89975 + 139968 * s := by
      rw [T_even (by omega)]; omega
    have h6 : T (89975 + 139968 * s) = 134963 + 209952 * s := by
      rw [T_odd (by omega)]; omega
    have h7 : T (134963 + 209952 * s) = 202445 + 314928 * s := by
      rw [T_odd (by omega)]; omega
    have h8 : T (202445 + 314928 * s) = 303668 + 472392 * s := by
      rw [T_odd (by omega)]; omega
    have h9 : T (303668 + 472392 * s) = 151834 + 236196 * s := by
      rw [T_even (by omega)]; omega
    have h10 : T (151834 + 236196 * s) = 75917 + 118098 * s := by
      rw [T_even (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
    rfl
  · show T^[ 11] (2 + 729 * (2633 + 4096 * s)) = 75917 + 118098 * s
    have hstart : (2 + 729 * (2633 + 4096 * s)) = 1919459 + 2985984 * s := by ring
    rw [hstart]
    have h0 : T (1919459 + 2985984 * s) = 2879189 + 4478976 * s := by
      rw [T_odd (by omega)]; omega
    have h1 : T (2879189 + 4478976 * s) = 4318784 + 6718464 * s := by
      rw [T_odd (by omega)]; omega
    have h2 : T (4318784 + 6718464 * s) = 2159392 + 3359232 * s := by
      rw [T_even (by omega)]; omega
    have h3 : T (2159392 + 3359232 * s) = 1079696 + 1679616 * s := by
      rw [T_even (by omega)]; omega
    have h4 : T (1079696 + 1679616 * s) = 539848 + 839808 * s := by
      rw [T_even (by omega)]; omega
    have h5 : T (539848 + 839808 * s) = 269924 + 419904 * s := by
      rw [T_even (by omega)]; omega
    have h6 : T (269924 + 419904 * s) = 134962 + 209952 * s := by
      rw [T_even (by omega)]; omega
    have h7 : T (134962 + 209952 * s) = 67481 + 104976 * s := by
      rw [T_even (by omega)]; omega
    have h8 : T (67481 + 104976 * s) = 101222 + 157464 * s := by
      rw [T_odd (by omega)]; omega
    have h9 : T (101222 + 157464 * s) = 50611 + 78732 * s := by
      rw [T_even (by omega)]; omega
    have h10 : T (50611 + 78732 * s) = 75917 + 118098 * s := by
      rw [T_odd (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
    rfl

end CollatzConjecture.SelectorThreeMergers
