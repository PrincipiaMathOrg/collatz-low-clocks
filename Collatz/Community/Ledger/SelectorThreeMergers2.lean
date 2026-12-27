import Collatz.Community.Ledger.SelectorThreeMergers

/- Selector-three branch mergers, mod-256 extension
   (lean-514e535195a4). Ten further merger classes for the
   pair (1 + 243u, 2 + 729u), exact-verified, beyond the
   four classes of SelectorThreeMergers. NOT established:
   depth-20 coverage, support_iff composition, tariff/fee
   bounds, NewPurchase source exclusion. Collatz is not
   proved; remainder released open. -/

namespace CollatzConjecture.SelectorThreeMergers

theorem T_odd {x : ℕ} (hx : x % 2 = 1) :
    T x = (3 * x + 1) / 2 := if_pos hx

theorem T_even {x : ℕ} (hx : x % 2 = 0) :
    T x = x / 2 := if_neg (by omega)

/-- Merger class `u = 24 mod 256`, meeting at clock 7. -/
theorem merger_u24 (s : ℕ) :
    T^[ 7] (1 + 243 * (24 + 256 * s)) = 3692 + 39366 * s ∧
    T^[ 7] (2 + 729 * (24 + 256 * s)) = 3692 + 39366 * s := by
  constructor
  · show T^[ 7] (1 + 243 * (24 + 256 * s)) = 3692 + 39366 * s
    have hstart : (1 + 243 * (24 + 256 * s)) = 5833 + 62208 * s := by ring
    rw [hstart]
    have h0 : T (5833 + 62208 * s) = 8750 + 93312 * s := by
      rw [T_odd (by omega)]; omega
    have h1 : T (8750 + 93312 * s) = 4375 + 46656 * s := by
      rw [T_even (by omega)]; omega
    have h2 : T (4375 + 46656 * s) = 6563 + 69984 * s := by
      rw [T_odd (by omega)]; omega
    have h3 : T (6563 + 69984 * s) = 9845 + 104976 * s := by
      rw [T_odd (by omega)]; omega
    have h4 : T (9845 + 104976 * s) = 14768 + 157464 * s := by
      rw [T_odd (by omega)]; omega
    have h5 : T (14768 + 157464 * s) = 7384 + 78732 * s := by
      rw [T_even (by omega)]; omega
    have h6 : T (7384 + 78732 * s) = 3692 + 39366 * s := by
      rw [T_even (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6]
    rfl
  · show T^[ 7] (2 + 729 * (24 + 256 * s)) = 3692 + 39366 * s
    have hstart : (2 + 729 * (24 + 256 * s)) = 17498 + 186624 * s := by ring
    rw [hstart]
    have h0 : T (17498 + 186624 * s) = 8749 + 93312 * s := by
      rw [T_even (by omega)]; omega
    have h1 : T (8749 + 93312 * s) = 13124 + 139968 * s := by
      rw [T_odd (by omega)]; omega
    have h2 : T (13124 + 139968 * s) = 6562 + 69984 * s := by
      rw [T_even (by omega)]; omega
    have h3 : T (6562 + 69984 * s) = 3281 + 34992 * s := by
      rw [T_even (by omega)]; omega
    have h4 : T (3281 + 34992 * s) = 4922 + 52488 * s := by
      rw [T_odd (by omega)]; omega
    have h5 : T (4922 + 52488 * s) = 2461 + 26244 * s := by
      rw [T_even (by omega)]; omega
    have h6 : T (2461 + 26244 * s) = 3692 + 39366 * s := by
      rw [T_odd (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6]
    rfl

/-- Merger class `u = 42 mod 256`, meeting at clock 7. -/
theorem merger_u42 (s : ℕ) :
    T^[ 7] (1 + 243 * (42 + 256 * s)) = 19379 + 118098 * s ∧
    T^[ 7] (2 + 729 * (42 + 256 * s)) = 19379 + 118098 * s := by
  constructor
  · show T^[ 7] (1 + 243 * (42 + 256 * s)) = 19379 + 118098 * s
    have hstart : (1 + 243 * (42 + 256 * s)) = 10207 + 62208 * s := by ring
    rw [hstart]
    have h0 : T (10207 + 62208 * s) = 15311 + 93312 * s := by
      rw [T_odd (by omega)]; omega
    have h1 : T (15311 + 93312 * s) = 22967 + 139968 * s := by
      rw [T_odd (by omega)]; omega
    have h2 : T (22967 + 139968 * s) = 34451 + 209952 * s := by
      rw [T_odd (by omega)]; omega
    have h3 : T (34451 + 209952 * s) = 51677 + 314928 * s := by
      rw [T_odd (by omega)]; omega
    have h4 : T (51677 + 314928 * s) = 77516 + 472392 * s := by
      rw [T_odd (by omega)]; omega
    have h5 : T (77516 + 472392 * s) = 38758 + 236196 * s := by
      rw [T_even (by omega)]; omega
    have h6 : T (38758 + 236196 * s) = 19379 + 118098 * s := by
      rw [T_even (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6]
    rfl
  · show T^[ 7] (2 + 729 * (42 + 256 * s)) = 19379 + 118098 * s
    have hstart : (2 + 729 * (42 + 256 * s)) = 30620 + 186624 * s := by ring
    rw [hstart]
    have h0 : T (30620 + 186624 * s) = 15310 + 93312 * s := by
      rw [T_even (by omega)]; omega
    have h1 : T (15310 + 93312 * s) = 7655 + 46656 * s := by
      rw [T_even (by omega)]; omega
    have h2 : T (7655 + 46656 * s) = 11483 + 69984 * s := by
      rw [T_odd (by omega)]; omega
    have h3 : T (11483 + 69984 * s) = 17225 + 104976 * s := by
      rw [T_odd (by omega)]; omega
    have h4 : T (17225 + 104976 * s) = 25838 + 157464 * s := by
      rw [T_odd (by omega)]; omega
    have h5 : T (25838 + 157464 * s) = 12919 + 78732 * s := by
      rw [T_even (by omega)]; omega
    have h6 : T (12919 + 78732 * s) = 19379 + 118098 * s := by
      rw [T_odd (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6]
    rfl

/-- Merger class `u = 75 mod 256`, meeting at clock 7. -/
theorem merger_u75 (s : ℕ) :
    T^[ 7] (1 + 243 * (75 + 256 * s)) = 3845 + 13122 * s ∧
    T^[ 7] (2 + 729 * (75 + 256 * s)) = 3845 + 13122 * s := by
  constructor
  · show T^[ 7] (1 + 243 * (75 + 256 * s)) = 3845 + 13122 * s
    have hstart : (1 + 243 * (75 + 256 * s)) = 18226 + 62208 * s := by ring
    rw [hstart]
    have h0 : T (18226 + 62208 * s) = 9113 + 31104 * s := by
      rw [T_even (by omega)]; omega
    have h1 : T (9113 + 31104 * s) = 13670 + 46656 * s := by
      rw [T_odd (by omega)]; omega
    have h2 : T (13670 + 46656 * s) = 6835 + 23328 * s := by
      rw [T_even (by omega)]; omega
    have h3 : T (6835 + 23328 * s) = 10253 + 34992 * s := by
      rw [T_odd (by omega)]; omega
    have h4 : T (10253 + 34992 * s) = 15380 + 52488 * s := by
      rw [T_odd (by omega)]; omega
    have h5 : T (15380 + 52488 * s) = 7690 + 26244 * s := by
      rw [T_even (by omega)]; omega
    have h6 : T (7690 + 26244 * s) = 3845 + 13122 * s := by
      rw [T_even (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6]
    rfl
  · show T^[ 7] (2 + 729 * (75 + 256 * s)) = 3845 + 13122 * s
    have hstart : (2 + 729 * (75 + 256 * s)) = 54677 + 186624 * s := by ring
    rw [hstart]
    have h0 : T (54677 + 186624 * s) = 82016 + 279936 * s := by
      rw [T_odd (by omega)]; omega
    have h1 : T (82016 + 279936 * s) = 41008 + 139968 * s := by
      rw [T_even (by omega)]; omega
    have h2 : T (41008 + 139968 * s) = 20504 + 69984 * s := by
      rw [T_even (by omega)]; omega
    have h3 : T (20504 + 69984 * s) = 10252 + 34992 * s := by
      rw [T_even (by omega)]; omega
    have h4 : T (10252 + 34992 * s) = 5126 + 17496 * s := by
      rw [T_even (by omega)]; omega
    have h5 : T (5126 + 17496 * s) = 2563 + 8748 * s := by
      rw [T_even (by omega)]; omega
    have h6 : T (2563 + 8748 * s) = 3845 + 13122 * s := by
      rw [T_odd (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6]
    rfl

/-- Merger class `u = 152 mod 256`, meeting at clock 7. -/
theorem merger_u152 (s : ℕ) :
    T^[ 7] (1 + 243 * (152 + 256 * s)) = 23375 + 39366 * s ∧
    T^[ 7] (2 + 729 * (152 + 256 * s)) = 23375 + 39366 * s := by
  constructor
  · show T^[ 7] (1 + 243 * (152 + 256 * s)) = 23375 + 39366 * s
    have hstart : (1 + 243 * (152 + 256 * s)) = 36937 + 62208 * s := by ring
    rw [hstart]
    have h0 : T (36937 + 62208 * s) = 55406 + 93312 * s := by
      rw [T_odd (by omega)]; omega
    have h1 : T (55406 + 93312 * s) = 27703 + 46656 * s := by
      rw [T_even (by omega)]; omega
    have h2 : T (27703 + 46656 * s) = 41555 + 69984 * s := by
      rw [T_odd (by omega)]; omega
    have h3 : T (41555 + 69984 * s) = 62333 + 104976 * s := by
      rw [T_odd (by omega)]; omega
    have h4 : T (62333 + 104976 * s) = 93500 + 157464 * s := by
      rw [T_odd (by omega)]; omega
    have h5 : T (93500 + 157464 * s) = 46750 + 78732 * s := by
      rw [T_even (by omega)]; omega
    have h6 : T (46750 + 78732 * s) = 23375 + 39366 * s := by
      rw [T_even (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6]
    rfl
  · show T^[ 7] (2 + 729 * (152 + 256 * s)) = 23375 + 39366 * s
    have hstart : (2 + 729 * (152 + 256 * s)) = 110810 + 186624 * s := by ring
    rw [hstart]
    have h0 : T (110810 + 186624 * s) = 55405 + 93312 * s := by
      rw [T_even (by omega)]; omega
    have h1 : T (55405 + 93312 * s) = 83108 + 139968 * s := by
      rw [T_odd (by omega)]; omega
    have h2 : T (83108 + 139968 * s) = 41554 + 69984 * s := by
      rw [T_even (by omega)]; omega
    have h3 : T (41554 + 69984 * s) = 20777 + 34992 * s := by
      rw [T_even (by omega)]; omega
    have h4 : T (20777 + 34992 * s) = 31166 + 52488 * s := by
      rw [T_odd (by omega)]; omega
    have h5 : T (31166 + 52488 * s) = 15583 + 26244 * s := by
      rw [T_even (by omega)]; omega
    have h6 : T (15583 + 26244 * s) = 23375 + 39366 * s := by
      rw [T_odd (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6]
    rfl

/-- Merger class `u = 170 mod 256`, meeting at clock 7. -/
theorem merger_u170 (s : ℕ) :
    T^[ 7] (1 + 243 * (170 + 256 * s)) = 78428 + 118098 * s ∧
    T^[ 7] (2 + 729 * (170 + 256 * s)) = 78428 + 118098 * s := by
  constructor
  · show T^[ 7] (1 + 243 * (170 + 256 * s)) = 78428 + 118098 * s
    have hstart : (1 + 243 * (170 + 256 * s)) = 41311 + 62208 * s := by ring
    rw [hstart]
    have h0 : T (41311 + 62208 * s) = 61967 + 93312 * s := by
      rw [T_odd (by omega)]; omega
    have h1 : T (61967 + 93312 * s) = 92951 + 139968 * s := by
      rw [T_odd (by omega)]; omega
    have h2 : T (92951 + 139968 * s) = 139427 + 209952 * s := by
      rw [T_odd (by omega)]; omega
    have h3 : T (139427 + 209952 * s) = 209141 + 314928 * s := by
      rw [T_odd (by omega)]; omega
    have h4 : T (209141 + 314928 * s) = 313712 + 472392 * s := by
      rw [T_odd (by omega)]; omega
    have h5 : T (313712 + 472392 * s) = 156856 + 236196 * s := by
      rw [T_even (by omega)]; omega
    have h6 : T (156856 + 236196 * s) = 78428 + 118098 * s := by
      rw [T_even (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6]
    rfl
  · show T^[ 7] (2 + 729 * (170 + 256 * s)) = 78428 + 118098 * s
    have hstart : (2 + 729 * (170 + 256 * s)) = 123932 + 186624 * s := by ring
    rw [hstart]
    have h0 : T (123932 + 186624 * s) = 61966 + 93312 * s := by
      rw [T_even (by omega)]; omega
    have h1 : T (61966 + 93312 * s) = 30983 + 46656 * s := by
      rw [T_even (by omega)]; omega
    have h2 : T (30983 + 46656 * s) = 46475 + 69984 * s := by
      rw [T_odd (by omega)]; omega
    have h3 : T (46475 + 69984 * s) = 69713 + 104976 * s := by
      rw [T_odd (by omega)]; omega
    have h4 : T (69713 + 104976 * s) = 104570 + 157464 * s := by
      rw [T_odd (by omega)]; omega
    have h5 : T (104570 + 157464 * s) = 52285 + 78732 * s := by
      rw [T_even (by omega)]; omega
    have h6 : T (52285 + 78732 * s) = 78428 + 118098 * s := by
      rw [T_odd (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6]
    rfl

/-- Merger class `u = 203 mod 256`, meeting at clock 7. -/
theorem merger_u203 (s : ℕ) :
    T^[ 7] (1 + 243 * (203 + 256 * s)) = 10406 + 13122 * s ∧
    T^[ 7] (2 + 729 * (203 + 256 * s)) = 10406 + 13122 * s := by
  constructor
  · show T^[ 7] (1 + 243 * (203 + 256 * s)) = 10406 + 13122 * s
    have hstart : (1 + 243 * (203 + 256 * s)) = 49330 + 62208 * s := by ring
    rw [hstart]
    have h0 : T (49330 + 62208 * s) = 24665 + 31104 * s := by
      rw [T_even (by omega)]; omega
    have h1 : T (24665 + 31104 * s) = 36998 + 46656 * s := by
      rw [T_odd (by omega)]; omega
    have h2 : T (36998 + 46656 * s) = 18499 + 23328 * s := by
      rw [T_even (by omega)]; omega
    have h3 : T (18499 + 23328 * s) = 27749 + 34992 * s := by
      rw [T_odd (by omega)]; omega
    have h4 : T (27749 + 34992 * s) = 41624 + 52488 * s := by
      rw [T_odd (by omega)]; omega
    have h5 : T (41624 + 52488 * s) = 20812 + 26244 * s := by
      rw [T_even (by omega)]; omega
    have h6 : T (20812 + 26244 * s) = 10406 + 13122 * s := by
      rw [T_even (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6]
    rfl
  · show T^[ 7] (2 + 729 * (203 + 256 * s)) = 10406 + 13122 * s
    have hstart : (2 + 729 * (203 + 256 * s)) = 147989 + 186624 * s := by ring
    rw [hstart]
    have h0 : T (147989 + 186624 * s) = 221984 + 279936 * s := by
      rw [T_odd (by omega)]; omega
    have h1 : T (221984 + 279936 * s) = 110992 + 139968 * s := by
      rw [T_even (by omega)]; omega
    have h2 : T (110992 + 139968 * s) = 55496 + 69984 * s := by
      rw [T_even (by omega)]; omega
    have h3 : T (55496 + 69984 * s) = 27748 + 34992 * s := by
      rw [T_even (by omega)]; omega
    have h4 : T (27748 + 34992 * s) = 13874 + 17496 * s := by
      rw [T_even (by omega)]; omega
    have h5 : T (13874 + 17496 * s) = 6937 + 8748 * s := by
      rw [T_even (by omega)]; omega
    have h6 : T (6937 + 8748 * s) = 10406 + 13122 * s := by
      rw [T_odd (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6]
    rfl

/-- Merger class `u = 74 mod 256`, meeting at clock 8. -/
theorem merger_u74 (s : ℕ) :
    T^[ 8] (1 + 243 * (74 + 256 * s)) = 51212 + 177147 * s ∧
    T^[ 8] (2 + 729 * (74 + 256 * s)) = 51212 + 177147 * s := by
  constructor
  · show T^[ 8] (1 + 243 * (74 + 256 * s)) = 51212 + 177147 * s
    have hstart : (1 + 243 * (74 + 256 * s)) = 17983 + 62208 * s := by ring
    rw [hstart]
    have h0 : T (17983 + 62208 * s) = 26975 + 93312 * s := by
      rw [T_odd (by omega)]; omega
    have h1 : T (26975 + 93312 * s) = 40463 + 139968 * s := by
      rw [T_odd (by omega)]; omega
    have h2 : T (40463 + 139968 * s) = 60695 + 209952 * s := by
      rw [T_odd (by omega)]; omega
    have h3 : T (60695 + 209952 * s) = 91043 + 314928 * s := by
      rw [T_odd (by omega)]; omega
    have h4 : T (91043 + 314928 * s) = 136565 + 472392 * s := by
      rw [T_odd (by omega)]; omega
    have h5 : T (136565 + 472392 * s) = 204848 + 708588 * s := by
      rw [T_odd (by omega)]; omega
    have h6 : T (204848 + 708588 * s) = 102424 + 354294 * s := by
      rw [T_even (by omega)]; omega
    have h7 : T (102424 + 354294 * s) = 51212 + 177147 * s := by
      rw [T_even (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7]
    rfl
  · show T^[ 8] (2 + 729 * (74 + 256 * s)) = 51212 + 177147 * s
    have hstart : (2 + 729 * (74 + 256 * s)) = 53948 + 186624 * s := by ring
    rw [hstart]
    have h0 : T (53948 + 186624 * s) = 26974 + 93312 * s := by
      rw [T_even (by omega)]; omega
    have h1 : T (26974 + 93312 * s) = 13487 + 46656 * s := by
      rw [T_even (by omega)]; omega
    have h2 : T (13487 + 46656 * s) = 20231 + 69984 * s := by
      rw [T_odd (by omega)]; omega
    have h3 : T (20231 + 69984 * s) = 30347 + 104976 * s := by
      rw [T_odd (by omega)]; omega
    have h4 : T (30347 + 104976 * s) = 45521 + 157464 * s := by
      rw [T_odd (by omega)]; omega
    have h5 : T (45521 + 157464 * s) = 68282 + 236196 * s := by
      rw [T_odd (by omega)]; omega
    have h6 : T (68282 + 236196 * s) = 34141 + 118098 * s := by
      rw [T_even (by omega)]; omega
    have h7 : T (34141 + 118098 * s) = 51212 + 177147 * s := by
      rw [T_odd (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7]
    rfl

/-- Merger class `u = 96 mod 256`, meeting at clock 8. -/
theorem merger_u96 (s : ℕ) :
    T^[ 8] (1 + 243 * (96 + 256 * s)) = 7382 + 19683 * s ∧
    T^[ 8] (2 + 729 * (96 + 256 * s)) = 7382 + 19683 * s := by
  constructor
  · show T^[ 8] (1 + 243 * (96 + 256 * s)) = 7382 + 19683 * s
    have hstart : (1 + 243 * (96 + 256 * s)) = 23329 + 62208 * s := by ring
    rw [hstart]
    have h0 : T (23329 + 62208 * s) = 34994 + 93312 * s := by
      rw [T_odd (by omega)]; omega
    have h1 : T (34994 + 93312 * s) = 17497 + 46656 * s := by
      rw [T_even (by omega)]; omega
    have h2 : T (17497 + 46656 * s) = 26246 + 69984 * s := by
      rw [T_odd (by omega)]; omega
    have h3 : T (26246 + 69984 * s) = 13123 + 34992 * s := by
      rw [T_even (by omega)]; omega
    have h4 : T (13123 + 34992 * s) = 19685 + 52488 * s := by
      rw [T_odd (by omega)]; omega
    have h5 : T (19685 + 52488 * s) = 29528 + 78732 * s := by
      rw [T_odd (by omega)]; omega
    have h6 : T (29528 + 78732 * s) = 14764 + 39366 * s := by
      rw [T_even (by omega)]; omega
    have h7 : T (14764 + 39366 * s) = 7382 + 19683 * s := by
      rw [T_even (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7]
    rfl
  · show T^[ 8] (2 + 729 * (96 + 256 * s)) = 7382 + 19683 * s
    have hstart : (2 + 729 * (96 + 256 * s)) = 69986 + 186624 * s := by ring
    rw [hstart]
    have h0 : T (69986 + 186624 * s) = 34993 + 93312 * s := by
      rw [T_even (by omega)]; omega
    have h1 : T (34993 + 93312 * s) = 52490 + 139968 * s := by
      rw [T_odd (by omega)]; omega
    have h2 : T (52490 + 139968 * s) = 26245 + 69984 * s := by
      rw [T_even (by omega)]; omega
    have h3 : T (26245 + 69984 * s) = 39368 + 104976 * s := by
      rw [T_odd (by omega)]; omega
    have h4 : T (39368 + 104976 * s) = 19684 + 52488 * s := by
      rw [T_even (by omega)]; omega
    have h5 : T (19684 + 52488 * s) = 9842 + 26244 * s := by
      rw [T_even (by omega)]; omega
    have h6 : T (9842 + 26244 * s) = 4921 + 13122 * s := by
      rw [T_even (by omega)]; omega
    have h7 : T (4921 + 13122 * s) = 7382 + 19683 * s := by
      rw [T_odd (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7]
    rfl

/-- Merger class `u = 107 mod 256`, meeting at clock 8. -/
theorem merger_u107 (s : ℕ) :
    T^[ 8] (1 + 243 * (107 + 256 * s)) = 8228 + 19683 * s ∧
    T^[ 8] (2 + 729 * (107 + 256 * s)) = 8228 + 19683 * s := by
  constructor
  · show T^[ 8] (1 + 243 * (107 + 256 * s)) = 8228 + 19683 * s
    have hstart : (1 + 243 * (107 + 256 * s)) = 26002 + 62208 * s := by ring
    rw [hstart]
    have h0 : T (26002 + 62208 * s) = 13001 + 31104 * s := by
      rw [T_even (by omega)]; omega
    have h1 : T (13001 + 31104 * s) = 19502 + 46656 * s := by
      rw [T_odd (by omega)]; omega
    have h2 : T (19502 + 46656 * s) = 9751 + 23328 * s := by
      rw [T_even (by omega)]; omega
    have h3 : T (9751 + 23328 * s) = 14627 + 34992 * s := by
      rw [T_odd (by omega)]; omega
    have h4 : T (14627 + 34992 * s) = 21941 + 52488 * s := by
      rw [T_odd (by omega)]; omega
    have h5 : T (21941 + 52488 * s) = 32912 + 78732 * s := by
      rw [T_odd (by omega)]; omega
    have h6 : T (32912 + 78732 * s) = 16456 + 39366 * s := by
      rw [T_even (by omega)]; omega
    have h7 : T (16456 + 39366 * s) = 8228 + 19683 * s := by
      rw [T_even (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7]
    rfl
  · show T^[ 8] (2 + 729 * (107 + 256 * s)) = 8228 + 19683 * s
    have hstart : (2 + 729 * (107 + 256 * s)) = 78005 + 186624 * s := by ring
    rw [hstart]
    have h0 : T (78005 + 186624 * s) = 117008 + 279936 * s := by
      rw [T_odd (by omega)]; omega
    have h1 : T (117008 + 279936 * s) = 58504 + 139968 * s := by
      rw [T_even (by omega)]; omega
    have h2 : T (58504 + 139968 * s) = 29252 + 69984 * s := by
      rw [T_even (by omega)]; omega
    have h3 : T (29252 + 69984 * s) = 14626 + 34992 * s := by
      rw [T_even (by omega)]; omega
    have h4 : T (14626 + 34992 * s) = 7313 + 17496 * s := by
      rw [T_even (by omega)]; omega
    have h5 : T (7313 + 17496 * s) = 10970 + 26244 * s := by
      rw [T_odd (by omega)]; omega
    have h6 : T (10970 + 26244 * s) = 5485 + 13122 * s := by
      rw [T_even (by omega)]; omega
    have h7 : T (5485 + 13122 * s) = 8228 + 19683 * s := by
      rw [T_odd (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7]
    rfl

/-- Merger class `u = 248 mod 256`, meeting at clock 8. -/
theorem merger_u248 (s : ℕ) :
    T^[ 8] (1 + 243 * (248 + 256 * s)) = 57206 + 59049 * s ∧
    T^[ 8] (2 + 729 * (248 + 256 * s)) = 57206 + 59049 * s := by
  constructor
  · show T^[ 8] (1 + 243 * (248 + 256 * s)) = 57206 + 59049 * s
    have hstart : (1 + 243 * (248 + 256 * s)) = 60265 + 62208 * s := by ring
    rw [hstart]
    have h0 : T (60265 + 62208 * s) = 90398 + 93312 * s := by
      rw [T_odd (by omega)]; omega
    have h1 : T (90398 + 93312 * s) = 45199 + 46656 * s := by
      rw [T_even (by omega)]; omega
    have h2 : T (45199 + 46656 * s) = 67799 + 69984 * s := by
      rw [T_odd (by omega)]; omega
    have h3 : T (67799 + 69984 * s) = 101699 + 104976 * s := by
      rw [T_odd (by omega)]; omega
    have h4 : T (101699 + 104976 * s) = 152549 + 157464 * s := by
      rw [T_odd (by omega)]; omega
    have h5 : T (152549 + 157464 * s) = 228824 + 236196 * s := by
      rw [T_odd (by omega)]; omega
    have h6 : T (228824 + 236196 * s) = 114412 + 118098 * s := by
      rw [T_even (by omega)]; omega
    have h7 : T (114412 + 118098 * s) = 57206 + 59049 * s := by
      rw [T_even (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7]
    rfl
  · show T^[ 8] (2 + 729 * (248 + 256 * s)) = 57206 + 59049 * s
    have hstart : (2 + 729 * (248 + 256 * s)) = 180794 + 186624 * s := by ring
    rw [hstart]
    have h0 : T (180794 + 186624 * s) = 90397 + 93312 * s := by
      rw [T_even (by omega)]; omega
    have h1 : T (90397 + 93312 * s) = 135596 + 139968 * s := by
      rw [T_odd (by omega)]; omega
    have h2 : T (135596 + 139968 * s) = 67798 + 69984 * s := by
      rw [T_even (by omega)]; omega
    have h3 : T (67798 + 69984 * s) = 33899 + 34992 * s := by
      rw [T_even (by omega)]; omega
    have h4 : T (33899 + 34992 * s) = 50849 + 52488 * s := by
      rw [T_odd (by omega)]; omega
    have h5 : T (50849 + 52488 * s) = 76274 + 78732 * s := by
      rw [T_odd (by omega)]; omega
    have h6 : T (76274 + 78732 * s) = 38137 + 39366 * s := by
      rw [T_even (by omega)]; omega
    have h7 : T (38137 + 39366 * s) = 57206 + 59049 * s := by
      rw [T_odd (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7]
    rfl

end CollatzConjecture.SelectorThreeMergers
