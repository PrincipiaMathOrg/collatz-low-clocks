import Collatz.Community.Ledger.SelectorThreeMergers2

/- Selector-three branch mergers, mod-1024 extension
   (lean-514e535195a4). Twenty-six further merger classes
   for the pair (1 + 243u, 2 + 729u), exact-verified,
   beyond SelectorThreeMergers and SelectorThreeMergers2.
   NOT established: depth-20 coverage, support_iff
   composition, tariff/fee bounds, NewPurchase source
   exclusion. Collatz is not proved; remainder open. -/

namespace CollatzConjecture.SelectorThreeMergers

/-- Merger class `u = 10 mod 1024`, meeting at clock 9. -/
theorem merger_u10 (s : ℕ) :
    T^[ 9] (1 + 243 * (10 + 1024 * s)) = 10388 + 1062882 * s ∧
    T^[ 9] (2 + 729 * (10 + 1024 * s)) = 10388 + 1062882 * s := by
  constructor
  · show T^[ 9] (1 + 243 * (10 + 1024 * s)) = 10388 + 1062882 * s
    have hstart : (1 + 243 * (10 + 1024 * s)) = 2431 + 248832 * s := by ring
    rw [hstart]
    have h0 : T (2431 + 248832 * s) = 3647 + 373248 * s := by
      rw [T_odd (by omega)]; omega
    have h1 : T (3647 + 373248 * s) = 5471 + 559872 * s := by
      rw [T_odd (by omega)]; omega
    have h2 : T (5471 + 559872 * s) = 8207 + 839808 * s := by
      rw [T_odd (by omega)]; omega
    have h3 : T (8207 + 839808 * s) = 12311 + 1259712 * s := by
      rw [T_odd (by omega)]; omega
    have h4 : T (12311 + 1259712 * s) = 18467 + 1889568 * s := by
      rw [T_odd (by omega)]; omega
    have h5 : T (18467 + 1889568 * s) = 27701 + 2834352 * s := by
      rw [T_odd (by omega)]; omega
    have h6 : T (27701 + 2834352 * s) = 41552 + 4251528 * s := by
      rw [T_odd (by omega)]; omega
    have h7 : T (41552 + 4251528 * s) = 20776 + 2125764 * s := by
      rw [T_even (by omega)]; omega
    have h8 : T (20776 + 2125764 * s) = 10388 + 1062882 * s := by
      rw [T_even (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8]
    rfl
  · show T^[ 9] (2 + 729 * (10 + 1024 * s)) = 10388 + 1062882 * s
    have hstart : (2 + 729 * (10 + 1024 * s)) = 7292 + 746496 * s := by ring
    rw [hstart]
    have h0 : T (7292 + 746496 * s) = 3646 + 373248 * s := by
      rw [T_even (by omega)]; omega
    have h1 : T (3646 + 373248 * s) = 1823 + 186624 * s := by
      rw [T_even (by omega)]; omega
    have h2 : T (1823 + 186624 * s) = 2735 + 279936 * s := by
      rw [T_odd (by omega)]; omega
    have h3 : T (2735 + 279936 * s) = 4103 + 419904 * s := by
      rw [T_odd (by omega)]; omega
    have h4 : T (4103 + 419904 * s) = 6155 + 629856 * s := by
      rw [T_odd (by omega)]; omega
    have h5 : T (6155 + 629856 * s) = 9233 + 944784 * s := by
      rw [T_odd (by omega)]; omega
    have h6 : T (9233 + 944784 * s) = 13850 + 1417176 * s := by
      rw [T_odd (by omega)]; omega
    have h7 : T (13850 + 1417176 * s) = 6925 + 708588 * s := by
      rw [T_even (by omega)]; omega
    have h8 : T (6925 + 708588 * s) = 10388 + 1062882 * s := by
      rw [T_odd (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8]
    rfl

/-- Merger class `u = 32 mod 1024`, meeting at clock 9. -/
theorem merger_u32 (s : ℕ) :
    T^[ 9] (1 + 243 * (32 + 1024 * s)) = 3692 + 118098 * s ∧
    T^[ 9] (2 + 729 * (32 + 1024 * s)) = 3692 + 118098 * s := by
  constructor
  · show T^[ 9] (1 + 243 * (32 + 1024 * s)) = 3692 + 118098 * s
    have hstart : (1 + 243 * (32 + 1024 * s)) = 7777 + 248832 * s := by ring
    rw [hstart]
    have h0 : T (7777 + 248832 * s) = 11666 + 373248 * s := by
      rw [T_odd (by omega)]; omega
    have h1 : T (11666 + 373248 * s) = 5833 + 186624 * s := by
      rw [T_even (by omega)]; omega
    have h2 : T (5833 + 186624 * s) = 8750 + 279936 * s := by
      rw [T_odd (by omega)]; omega
    have h3 : T (8750 + 279936 * s) = 4375 + 139968 * s := by
      rw [T_even (by omega)]; omega
    have h4 : T (4375 + 139968 * s) = 6563 + 209952 * s := by
      rw [T_odd (by omega)]; omega
    have h5 : T (6563 + 209952 * s) = 9845 + 314928 * s := by
      rw [T_odd (by omega)]; omega
    have h6 : T (9845 + 314928 * s) = 14768 + 472392 * s := by
      rw [T_odd (by omega)]; omega
    have h7 : T (14768 + 472392 * s) = 7384 + 236196 * s := by
      rw [T_even (by omega)]; omega
    have h8 : T (7384 + 236196 * s) = 3692 + 118098 * s := by
      rw [T_even (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8]
    rfl
  · show T^[ 9] (2 + 729 * (32 + 1024 * s)) = 3692 + 118098 * s
    have hstart : (2 + 729 * (32 + 1024 * s)) = 23330 + 746496 * s := by ring
    rw [hstart]
    have h0 : T (23330 + 746496 * s) = 11665 + 373248 * s := by
      rw [T_even (by omega)]; omega
    have h1 : T (11665 + 373248 * s) = 17498 + 559872 * s := by
      rw [T_odd (by omega)]; omega
    have h2 : T (17498 + 559872 * s) = 8749 + 279936 * s := by
      rw [T_even (by omega)]; omega
    have h3 : T (8749 + 279936 * s) = 13124 + 419904 * s := by
      rw [T_odd (by omega)]; omega
    have h4 : T (13124 + 419904 * s) = 6562 + 209952 * s := by
      rw [T_even (by omega)]; omega
    have h5 : T (6562 + 209952 * s) = 3281 + 104976 * s := by
      rw [T_even (by omega)]; omega
    have h6 : T (3281 + 104976 * s) = 4922 + 157464 * s := by
      rw [T_odd (by omega)]; omega
    have h7 : T (4922 + 157464 * s) = 2461 + 78732 * s := by
      rw [T_even (by omega)]; omega
    have h8 : T (2461 + 78732 * s) = 3692 + 118098 * s := by
      rw [T_odd (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8]
    rfl

/-- Merger class `u = 43 mod 1024`, meeting at clock 9. -/
theorem merger_u43 (s : ℕ) :
    T^[ 9] (1 + 243 * (43 + 1024 * s)) = 4961 + 118098 * s ∧
    T^[ 9] (2 + 729 * (43 + 1024 * s)) = 4961 + 118098 * s := by
  constructor
  · show T^[ 9] (1 + 243 * (43 + 1024 * s)) = 4961 + 118098 * s
    have hstart : (1 + 243 * (43 + 1024 * s)) = 10450 + 248832 * s := by ring
    rw [hstart]
    have h0 : T (10450 + 248832 * s) = 5225 + 124416 * s := by
      rw [T_even (by omega)]; omega
    have h1 : T (5225 + 124416 * s) = 7838 + 186624 * s := by
      rw [T_odd (by omega)]; omega
    have h2 : T (7838 + 186624 * s) = 3919 + 93312 * s := by
      rw [T_even (by omega)]; omega
    have h3 : T (3919 + 93312 * s) = 5879 + 139968 * s := by
      rw [T_odd (by omega)]; omega
    have h4 : T (5879 + 139968 * s) = 8819 + 209952 * s := by
      rw [T_odd (by omega)]; omega
    have h5 : T (8819 + 209952 * s) = 13229 + 314928 * s := by
      rw [T_odd (by omega)]; omega
    have h6 : T (13229 + 314928 * s) = 19844 + 472392 * s := by
      rw [T_odd (by omega)]; omega
    have h7 : T (19844 + 472392 * s) = 9922 + 236196 * s := by
      rw [T_even (by omega)]; omega
    have h8 : T (9922 + 236196 * s) = 4961 + 118098 * s := by
      rw [T_even (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8]
    rfl
  · show T^[ 9] (2 + 729 * (43 + 1024 * s)) = 4961 + 118098 * s
    have hstart : (2 + 729 * (43 + 1024 * s)) = 31349 + 746496 * s := by ring
    rw [hstart]
    have h0 : T (31349 + 746496 * s) = 47024 + 1119744 * s := by
      rw [T_odd (by omega)]; omega
    have h1 : T (47024 + 1119744 * s) = 23512 + 559872 * s := by
      rw [T_even (by omega)]; omega
    have h2 : T (23512 + 559872 * s) = 11756 + 279936 * s := by
      rw [T_even (by omega)]; omega
    have h3 : T (11756 + 279936 * s) = 5878 + 139968 * s := by
      rw [T_even (by omega)]; omega
    have h4 : T (5878 + 139968 * s) = 2939 + 69984 * s := by
      rw [T_even (by omega)]; omega
    have h5 : T (2939 + 69984 * s) = 4409 + 104976 * s := by
      rw [T_odd (by omega)]; omega
    have h6 : T (4409 + 104976 * s) = 6614 + 157464 * s := by
      rw [T_odd (by omega)]; omega
    have h7 : T (6614 + 157464 * s) = 3307 + 78732 * s := by
      rw [T_even (by omega)]; omega
    have h8 : T (3307 + 78732 * s) = 4961 + 118098 * s := by
      rw [T_odd (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8]
    rfl

/-- Merger class `u = 47 mod 1024`, meeting at clock 10. -/
theorem merger_u47 (s : ℕ) :
    T^[ 10] (1 + 243 * (47 + 1024 * s)) = 2711 + 59049 * s ∧
    T^[ 10] (2 + 729 * (47 + 1024 * s)) = 2711 + 59049 * s := by
  constructor
  · show T^[ 10] (1 + 243 * (47 + 1024 * s)) = 2711 + 59049 * s
    have hstart : (1 + 243 * (47 + 1024 * s)) = 11422 + 248832 * s := by ring
    rw [hstart]
    have h0 : T (11422 + 248832 * s) = 5711 + 124416 * s := by
      rw [T_even (by omega)]; omega
    have h1 : T (5711 + 124416 * s) = 8567 + 186624 * s := by
      rw [T_odd (by omega)]; omega
    have h2 : T (8567 + 186624 * s) = 12851 + 279936 * s := by
      rw [T_odd (by omega)]; omega
    have h3 : T (12851 + 279936 * s) = 19277 + 419904 * s := by
      rw [T_odd (by omega)]; omega
    have h4 : T (19277 + 419904 * s) = 28916 + 629856 * s := by
      rw [T_odd (by omega)]; omega
    have h5 : T (28916 + 629856 * s) = 14458 + 314928 * s := by
      rw [T_even (by omega)]; omega
    have h6 : T (14458 + 314928 * s) = 7229 + 157464 * s := by
      rw [T_even (by omega)]; omega
    have h7 : T (7229 + 157464 * s) = 10844 + 236196 * s := by
      rw [T_odd (by omega)]; omega
    have h8 : T (10844 + 236196 * s) = 5422 + 118098 * s := by
      rw [T_even (by omega)]; omega
    have h9 : T (5422 + 118098 * s) = 2711 + 59049 * s := by
      rw [T_even (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9]
    rfl
  · show T^[ 10] (2 + 729 * (47 + 1024 * s)) = 2711 + 59049 * s
    have hstart : (2 + 729 * (47 + 1024 * s)) = 34265 + 746496 * s := by ring
    rw [hstart]
    have h0 : T (34265 + 746496 * s) = 51398 + 1119744 * s := by
      rw [T_odd (by omega)]; omega
    have h1 : T (51398 + 1119744 * s) = 25699 + 559872 * s := by
      rw [T_even (by omega)]; omega
    have h2 : T (25699 + 559872 * s) = 38549 + 839808 * s := by
      rw [T_odd (by omega)]; omega
    have h3 : T (38549 + 839808 * s) = 57824 + 1259712 * s := by
      rw [T_odd (by omega)]; omega
    have h4 : T (57824 + 1259712 * s) = 28912 + 629856 * s := by
      rw [T_even (by omega)]; omega
    have h5 : T (28912 + 629856 * s) = 14456 + 314928 * s := by
      rw [T_even (by omega)]; omega
    have h6 : T (14456 + 314928 * s) = 7228 + 157464 * s := by
      rw [T_even (by omega)]; omega
    have h7 : T (7228 + 157464 * s) = 3614 + 78732 * s := by
      rw [T_even (by omega)]; omega
    have h8 : T (3614 + 78732 * s) = 1807 + 39366 * s := by
      rw [T_even (by omega)]; omega
    have h9 : T (1807 + 39366 * s) = 2711 + 59049 * s := by
      rw [T_odd (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9]
    rfl

/-- Merger class `u = 56 mod 1024`, meeting at clock 9. -/
theorem merger_u56 (s : ℕ) :
    T^[ 9] (1 + 243 * (56 + 1024 * s)) = 19379 + 354294 * s ∧
    T^[ 9] (2 + 729 * (56 + 1024 * s)) = 19379 + 354294 * s := by
  constructor
  · show T^[ 9] (1 + 243 * (56 + 1024 * s)) = 19379 + 354294 * s
    have hstart : (1 + 243 * (56 + 1024 * s)) = 13609 + 248832 * s := by ring
    rw [hstart]
    have h0 : T (13609 + 248832 * s) = 20414 + 373248 * s := by
      rw [T_odd (by omega)]; omega
    have h1 : T (20414 + 373248 * s) = 10207 + 186624 * s := by
      rw [T_even (by omega)]; omega
    have h2 : T (10207 + 186624 * s) = 15311 + 279936 * s := by
      rw [T_odd (by omega)]; omega
    have h3 : T (15311 + 279936 * s) = 22967 + 419904 * s := by
      rw [T_odd (by omega)]; omega
    have h4 : T (22967 + 419904 * s) = 34451 + 629856 * s := by
      rw [T_odd (by omega)]; omega
    have h5 : T (34451 + 629856 * s) = 51677 + 944784 * s := by
      rw [T_odd (by omega)]; omega
    have h6 : T (51677 + 944784 * s) = 77516 + 1417176 * s := by
      rw [T_odd (by omega)]; omega
    have h7 : T (77516 + 1417176 * s) = 38758 + 708588 * s := by
      rw [T_even (by omega)]; omega
    have h8 : T (38758 + 708588 * s) = 19379 + 354294 * s := by
      rw [T_even (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8]
    rfl
  · show T^[ 9] (2 + 729 * (56 + 1024 * s)) = 19379 + 354294 * s
    have hstart : (2 + 729 * (56 + 1024 * s)) = 40826 + 746496 * s := by ring
    rw [hstart]
    have h0 : T (40826 + 746496 * s) = 20413 + 373248 * s := by
      rw [T_even (by omega)]; omega
    have h1 : T (20413 + 373248 * s) = 30620 + 559872 * s := by
      rw [T_odd (by omega)]; omega
    have h2 : T (30620 + 559872 * s) = 15310 + 279936 * s := by
      rw [T_even (by omega)]; omega
    have h3 : T (15310 + 279936 * s) = 7655 + 139968 * s := by
      rw [T_even (by omega)]; omega
    have h4 : T (7655 + 139968 * s) = 11483 + 209952 * s := by
      rw [T_odd (by omega)]; omega
    have h5 : T (11483 + 209952 * s) = 17225 + 314928 * s := by
      rw [T_odd (by omega)]; omega
    have h6 : T (17225 + 314928 * s) = 25838 + 472392 * s := by
      rw [T_odd (by omega)]; omega
    have h7 : T (25838 + 472392 * s) = 12919 + 236196 * s := by
      rw [T_even (by omega)]; omega
    have h8 : T (12919 + 236196 * s) = 19379 + 354294 * s := by
      rw [T_odd (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8]
    rfl

/-- Merger class `u = 100 mod 1024`, meeting at clock 9. -/
theorem merger_u100 (s : ℕ) :
    T^[ 9] (1 + 243 * (100 + 1024 * s)) = 3845 + 39366 * s ∧
    T^[ 9] (2 + 729 * (100 + 1024 * s)) = 3845 + 39366 * s := by
  constructor
  · show T^[ 9] (1 + 243 * (100 + 1024 * s)) = 3845 + 39366 * s
    have hstart : (1 + 243 * (100 + 1024 * s)) = 24301 + 248832 * s := by ring
    rw [hstart]
    have h0 : T (24301 + 248832 * s) = 36452 + 373248 * s := by
      rw [T_odd (by omega)]; omega
    have h1 : T (36452 + 373248 * s) = 18226 + 186624 * s := by
      rw [T_even (by omega)]; omega
    have h2 : T (18226 + 186624 * s) = 9113 + 93312 * s := by
      rw [T_even (by omega)]; omega
    have h3 : T (9113 + 93312 * s) = 13670 + 139968 * s := by
      rw [T_odd (by omega)]; omega
    have h4 : T (13670 + 139968 * s) = 6835 + 69984 * s := by
      rw [T_even (by omega)]; omega
    have h5 : T (6835 + 69984 * s) = 10253 + 104976 * s := by
      rw [T_odd (by omega)]; omega
    have h6 : T (10253 + 104976 * s) = 15380 + 157464 * s := by
      rw [T_odd (by omega)]; omega
    have h7 : T (15380 + 157464 * s) = 7690 + 78732 * s := by
      rw [T_even (by omega)]; omega
    have h8 : T (7690 + 78732 * s) = 3845 + 39366 * s := by
      rw [T_even (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8]
    rfl
  · show T^[ 9] (2 + 729 * (100 + 1024 * s)) = 3845 + 39366 * s
    have hstart : (2 + 729 * (100 + 1024 * s)) = 72902 + 746496 * s := by ring
    rw [hstart]
    have h0 : T (72902 + 746496 * s) = 36451 + 373248 * s := by
      rw [T_even (by omega)]; omega
    have h1 : T (36451 + 373248 * s) = 54677 + 559872 * s := by
      rw [T_odd (by omega)]; omega
    have h2 : T (54677 + 559872 * s) = 82016 + 839808 * s := by
      rw [T_odd (by omega)]; omega
    have h3 : T (82016 + 839808 * s) = 41008 + 419904 * s := by
      rw [T_even (by omega)]; omega
    have h4 : T (41008 + 419904 * s) = 20504 + 209952 * s := by
      rw [T_even (by omega)]; omega
    have h5 : T (20504 + 209952 * s) = 10252 + 104976 * s := by
      rw [T_even (by omega)]; omega
    have h6 : T (10252 + 104976 * s) = 5126 + 52488 * s := by
      rw [T_even (by omega)]; omega
    have h7 : T (5126 + 52488 * s) = 2563 + 26244 * s := by
      rw [T_even (by omega)]; omega
    have h8 : T (2563 + 26244 * s) = 3845 + 39366 * s := by
      rw [T_odd (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8]
    rfl

/-- Merger class `u = 123 mod 1024`, meeting at clock 10. -/
theorem merger_u123 (s : ℕ) :
    T^[ 10] (1 + 243 * (123 + 1024 * s)) = 7094 + 59049 * s ∧
    T^[ 10] (2 + 729 * (123 + 1024 * s)) = 7094 + 59049 * s := by
  constructor
  · show T^[ 10] (1 + 243 * (123 + 1024 * s)) = 7094 + 59049 * s
    have hstart : (1 + 243 * (123 + 1024 * s)) = 29890 + 248832 * s := by ring
    rw [hstart]
    have h0 : T (29890 + 248832 * s) = 14945 + 124416 * s := by
      rw [T_even (by omega)]; omega
    have h1 : T (14945 + 124416 * s) = 22418 + 186624 * s := by
      rw [T_odd (by omega)]; omega
    have h2 : T (22418 + 186624 * s) = 11209 + 93312 * s := by
      rw [T_even (by omega)]; omega
    have h3 : T (11209 + 93312 * s) = 16814 + 139968 * s := by
      rw [T_odd (by omega)]; omega
    have h4 : T (16814 + 139968 * s) = 8407 + 69984 * s := by
      rw [T_even (by omega)]; omega
    have h5 : T (8407 + 69984 * s) = 12611 + 104976 * s := by
      rw [T_odd (by omega)]; omega
    have h6 : T (12611 + 104976 * s) = 18917 + 157464 * s := by
      rw [T_odd (by omega)]; omega
    have h7 : T (18917 + 157464 * s) = 28376 + 236196 * s := by
      rw [T_odd (by omega)]; omega
    have h8 : T (28376 + 236196 * s) = 14188 + 118098 * s := by
      rw [T_even (by omega)]; omega
    have h9 : T (14188 + 118098 * s) = 7094 + 59049 * s := by
      rw [T_even (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9]
    rfl
  · show T^[ 10] (2 + 729 * (123 + 1024 * s)) = 7094 + 59049 * s
    have hstart : (2 + 729 * (123 + 1024 * s)) = 89669 + 746496 * s := by ring
    rw [hstart]
    have h0 : T (89669 + 746496 * s) = 134504 + 1119744 * s := by
      rw [T_odd (by omega)]; omega
    have h1 : T (134504 + 1119744 * s) = 67252 + 559872 * s := by
      rw [T_even (by omega)]; omega
    have h2 : T (67252 + 559872 * s) = 33626 + 279936 * s := by
      rw [T_even (by omega)]; omega
    have h3 : T (33626 + 279936 * s) = 16813 + 139968 * s := by
      rw [T_even (by omega)]; omega
    have h4 : T (16813 + 139968 * s) = 25220 + 209952 * s := by
      rw [T_odd (by omega)]; omega
    have h5 : T (25220 + 209952 * s) = 12610 + 104976 * s := by
      rw [T_even (by omega)]; omega
    have h6 : T (12610 + 104976 * s) = 6305 + 52488 * s := by
      rw [T_even (by omega)]; omega
    have h7 : T (6305 + 52488 * s) = 9458 + 78732 * s := by
      rw [T_odd (by omega)]; omega
    have h8 : T (9458 + 78732 * s) = 4729 + 39366 * s := by
      rw [T_even (by omega)]; omega
    have h9 : T (4729 + 39366 * s) = 7094 + 59049 * s := by
      rw [T_odd (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9]
    rfl

/-- Merger class `u = 128 mod 1024`, meeting at clock 10. -/
theorem merger_u128 (s : ℕ) :
    T^[ 10] (1 + 243 * (128 + 1024 * s)) = 7382 + 59049 * s ∧
    T^[ 10] (2 + 729 * (128 + 1024 * s)) = 7382 + 59049 * s := by
  constructor
  · show T^[ 10] (1 + 243 * (128 + 1024 * s)) = 7382 + 59049 * s
    have hstart : (1 + 243 * (128 + 1024 * s)) = 31105 + 248832 * s := by ring
    rw [hstart]
    have h0 : T (31105 + 248832 * s) = 46658 + 373248 * s := by
      rw [T_odd (by omega)]; omega
    have h1 : T (46658 + 373248 * s) = 23329 + 186624 * s := by
      rw [T_even (by omega)]; omega
    have h2 : T (23329 + 186624 * s) = 34994 + 279936 * s := by
      rw [T_odd (by omega)]; omega
    have h3 : T (34994 + 279936 * s) = 17497 + 139968 * s := by
      rw [T_even (by omega)]; omega
    have h4 : T (17497 + 139968 * s) = 26246 + 209952 * s := by
      rw [T_odd (by omega)]; omega
    have h5 : T (26246 + 209952 * s) = 13123 + 104976 * s := by
      rw [T_even (by omega)]; omega
    have h6 : T (13123 + 104976 * s) = 19685 + 157464 * s := by
      rw [T_odd (by omega)]; omega
    have h7 : T (19685 + 157464 * s) = 29528 + 236196 * s := by
      rw [T_odd (by omega)]; omega
    have h8 : T (29528 + 236196 * s) = 14764 + 118098 * s := by
      rw [T_even (by omega)]; omega
    have h9 : T (14764 + 118098 * s) = 7382 + 59049 * s := by
      rw [T_even (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9]
    rfl
  · show T^[ 10] (2 + 729 * (128 + 1024 * s)) = 7382 + 59049 * s
    have hstart : (2 + 729 * (128 + 1024 * s)) = 93314 + 746496 * s := by ring
    rw [hstart]
    have h0 : T (93314 + 746496 * s) = 46657 + 373248 * s := by
      rw [T_even (by omega)]; omega
    have h1 : T (46657 + 373248 * s) = 69986 + 559872 * s := by
      rw [T_odd (by omega)]; omega
    have h2 : T (69986 + 559872 * s) = 34993 + 279936 * s := by
      rw [T_even (by omega)]; omega
    have h3 : T (34993 + 279936 * s) = 52490 + 419904 * s := by
      rw [T_odd (by omega)]; omega
    have h4 : T (52490 + 419904 * s) = 26245 + 209952 * s := by
      rw [T_even (by omega)]; omega
    have h5 : T (26245 + 209952 * s) = 39368 + 314928 * s := by
      rw [T_odd (by omega)]; omega
    have h6 : T (39368 + 314928 * s) = 19684 + 157464 * s := by
      rw [T_even (by omega)]; omega
    have h7 : T (19684 + 157464 * s) = 9842 + 78732 * s := by
      rw [T_even (by omega)]; omega
    have h8 : T (9842 + 78732 * s) = 4921 + 39366 * s := by
      rw [T_even (by omega)]; omega
    have h9 : T (4921 + 39366 * s) = 7382 + 59049 * s := by
      rw [T_odd (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9]
    rfl

/-- Merger class `u = 171 mod 1024`, meeting at clock 10. -/
theorem merger_u171 (s : ℕ) :
    T^[ 10] (1 + 243 * (171 + 1024 * s)) = 29585 + 177147 * s ∧
    T^[ 10] (2 + 729 * (171 + 1024 * s)) = 29585 + 177147 * s := by
  constructor
  · show T^[ 10] (1 + 243 * (171 + 1024 * s)) = 29585 + 177147 * s
    have hstart : (1 + 243 * (171 + 1024 * s)) = 41554 + 248832 * s := by ring
    rw [hstart]
    have h0 : T (41554 + 248832 * s) = 20777 + 124416 * s := by
      rw [T_even (by omega)]; omega
    have h1 : T (20777 + 124416 * s) = 31166 + 186624 * s := by
      rw [T_odd (by omega)]; omega
    have h2 : T (31166 + 186624 * s) = 15583 + 93312 * s := by
      rw [T_even (by omega)]; omega
    have h3 : T (15583 + 93312 * s) = 23375 + 139968 * s := by
      rw [T_odd (by omega)]; omega
    have h4 : T (23375 + 139968 * s) = 35063 + 209952 * s := by
      rw [T_odd (by omega)]; omega
    have h5 : T (35063 + 209952 * s) = 52595 + 314928 * s := by
      rw [T_odd (by omega)]; omega
    have h6 : T (52595 + 314928 * s) = 78893 + 472392 * s := by
      rw [T_odd (by omega)]; omega
    have h7 : T (78893 + 472392 * s) = 118340 + 708588 * s := by
      rw [T_odd (by omega)]; omega
    have h8 : T (118340 + 708588 * s) = 59170 + 354294 * s := by
      rw [T_even (by omega)]; omega
    have h9 : T (59170 + 354294 * s) = 29585 + 177147 * s := by
      rw [T_even (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9]
    rfl
  · show T^[ 10] (2 + 729 * (171 + 1024 * s)) = 29585 + 177147 * s
    have hstart : (2 + 729 * (171 + 1024 * s)) = 124661 + 746496 * s := by ring
    rw [hstart]
    have h0 : T (124661 + 746496 * s) = 186992 + 1119744 * s := by
      rw [T_odd (by omega)]; omega
    have h1 : T (186992 + 1119744 * s) = 93496 + 559872 * s := by
      rw [T_even (by omega)]; omega
    have h2 : T (93496 + 559872 * s) = 46748 + 279936 * s := by
      rw [T_even (by omega)]; omega
    have h3 : T (46748 + 279936 * s) = 23374 + 139968 * s := by
      rw [T_even (by omega)]; omega
    have h4 : T (23374 + 139968 * s) = 11687 + 69984 * s := by
      rw [T_even (by omega)]; omega
    have h5 : T (11687 + 69984 * s) = 17531 + 104976 * s := by
      rw [T_odd (by omega)]; omega
    have h6 : T (17531 + 104976 * s) = 26297 + 157464 * s := by
      rw [T_odd (by omega)]; omega
    have h7 : T (26297 + 157464 * s) = 39446 + 236196 * s := by
      rw [T_odd (by omega)]; omega
    have h8 : T (39446 + 236196 * s) = 19723 + 118098 * s := by
      rw [T_even (by omega)]; omega
    have h9 : T (19723 + 118098 * s) = 29585 + 177147 * s := by
      rw [T_odd (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9]
    rfl

/-- Merger class `u = 251 mod 1024`, meeting at clock 9. -/
theorem merger_u251 (s : ℕ) :
    T^[ 9] (1 + 243 * (251 + 1024 * s)) = 9650 + 39366 * s ∧
    T^[ 9] (2 + 729 * (251 + 1024 * s)) = 9650 + 39366 * s := by
  constructor
  · show T^[ 9] (1 + 243 * (251 + 1024 * s)) = 9650 + 39366 * s
    have hstart : (1 + 243 * (251 + 1024 * s)) = 60994 + 248832 * s := by ring
    rw [hstart]
    have h0 : T (60994 + 248832 * s) = 30497 + 124416 * s := by
      rw [T_even (by omega)]; omega
    have h1 : T (30497 + 124416 * s) = 45746 + 186624 * s := by
      rw [T_odd (by omega)]; omega
    have h2 : T (45746 + 186624 * s) = 22873 + 93312 * s := by
      rw [T_even (by omega)]; omega
    have h3 : T (22873 + 93312 * s) = 34310 + 139968 * s := by
      rw [T_odd (by omega)]; omega
    have h4 : T (34310 + 139968 * s) = 17155 + 69984 * s := by
      rw [T_even (by omega)]; omega
    have h5 : T (17155 + 69984 * s) = 25733 + 104976 * s := by
      rw [T_odd (by omega)]; omega
    have h6 : T (25733 + 104976 * s) = 38600 + 157464 * s := by
      rw [T_odd (by omega)]; omega
    have h7 : T (38600 + 157464 * s) = 19300 + 78732 * s := by
      rw [T_even (by omega)]; omega
    have h8 : T (19300 + 78732 * s) = 9650 + 39366 * s := by
      rw [T_even (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8]
    rfl
  · show T^[ 9] (2 + 729 * (251 + 1024 * s)) = 9650 + 39366 * s
    have hstart : (2 + 729 * (251 + 1024 * s)) = 182981 + 746496 * s := by ring
    rw [hstart]
    have h0 : T (182981 + 746496 * s) = 274472 + 1119744 * s := by
      rw [T_odd (by omega)]; omega
    have h1 : T (274472 + 1119744 * s) = 137236 + 559872 * s := by
      rw [T_even (by omega)]; omega
    have h2 : T (137236 + 559872 * s) = 68618 + 279936 * s := by
      rw [T_even (by omega)]; omega
    have h3 : T (68618 + 279936 * s) = 34309 + 139968 * s := by
      rw [T_even (by omega)]; omega
    have h4 : T (34309 + 139968 * s) = 51464 + 209952 * s := by
      rw [T_odd (by omega)]; omega
    have h5 : T (51464 + 209952 * s) = 25732 + 104976 * s := by
      rw [T_even (by omega)]; omega
    have h6 : T (25732 + 104976 * s) = 12866 + 52488 * s := by
      rw [T_even (by omega)]; omega
    have h7 : T (12866 + 52488 * s) = 6433 + 26244 * s := by
      rw [T_even (by omega)]; omega
    have h8 : T (6433 + 26244 * s) = 9650 + 39366 * s := by
      rw [T_odd (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8]
    rfl

/-- Merger class `u = 259 mod 1024`, meeting at clock 10. -/
theorem merger_u259 (s : ℕ) :
    T^[ 10] (1 + 243 * (259 + 1024 * s)) = 4979 + 19683 * s ∧
    T^[ 10] (2 + 729 * (259 + 1024 * s)) = 4979 + 19683 * s := by
  constructor
  · show T^[ 10] (1 + 243 * (259 + 1024 * s)) = 4979 + 19683 * s
    have hstart : (1 + 243 * (259 + 1024 * s)) = 62938 + 248832 * s := by ring
    rw [hstart]
    have h0 : T (62938 + 248832 * s) = 31469 + 124416 * s := by
      rw [T_even (by omega)]; omega
    have h1 : T (31469 + 124416 * s) = 47204 + 186624 * s := by
      rw [T_odd (by omega)]; omega
    have h2 : T (47204 + 186624 * s) = 23602 + 93312 * s := by
      rw [T_even (by omega)]; omega
    have h3 : T (23602 + 93312 * s) = 11801 + 46656 * s := by
      rw [T_even (by omega)]; omega
    have h4 : T (11801 + 46656 * s) = 17702 + 69984 * s := by
      rw [T_odd (by omega)]; omega
    have h5 : T (17702 + 69984 * s) = 8851 + 34992 * s := by
      rw [T_even (by omega)]; omega
    have h6 : T (8851 + 34992 * s) = 13277 + 52488 * s := by
      rw [T_odd (by omega)]; omega
    have h7 : T (13277 + 52488 * s) = 19916 + 78732 * s := by
      rw [T_odd (by omega)]; omega
    have h8 : T (19916 + 78732 * s) = 9958 + 39366 * s := by
      rw [T_even (by omega)]; omega
    have h9 : T (9958 + 39366 * s) = 4979 + 19683 * s := by
      rw [T_even (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9]
    rfl
  · show T^[ 10] (2 + 729 * (259 + 1024 * s)) = 4979 + 19683 * s
    have hstart : (2 + 729 * (259 + 1024 * s)) = 188813 + 746496 * s := by ring
    rw [hstart]
    have h0 : T (188813 + 746496 * s) = 283220 + 1119744 * s := by
      rw [T_odd (by omega)]; omega
    have h1 : T (283220 + 1119744 * s) = 141610 + 559872 * s := by
      rw [T_even (by omega)]; omega
    have h2 : T (141610 + 559872 * s) = 70805 + 279936 * s := by
      rw [T_even (by omega)]; omega
    have h3 : T (70805 + 279936 * s) = 106208 + 419904 * s := by
      rw [T_odd (by omega)]; omega
    have h4 : T (106208 + 419904 * s) = 53104 + 209952 * s := by
      rw [T_even (by omega)]; omega
    have h5 : T (53104 + 209952 * s) = 26552 + 104976 * s := by
      rw [T_even (by omega)]; omega
    have h6 : T (26552 + 104976 * s) = 13276 + 52488 * s := by
      rw [T_even (by omega)]; omega
    have h7 : T (13276 + 52488 * s) = 6638 + 26244 * s := by
      rw [T_even (by omega)]; omega
    have h8 : T (6638 + 26244 * s) = 3319 + 13122 * s := by
      rw [T_even (by omega)]; omega
    have h9 : T (3319 + 13122 * s) = 4979 + 19683 * s := by
      rw [T_odd (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9]
    rfl

/-- Merger class `u = 263 mod 1024`, meeting at clock 10. -/
theorem merger_u263 (s : ℕ) :
    T^[ 10] (1 + 243 * (263 + 1024 * s)) = 15167 + 59049 * s ∧
    T^[ 10] (2 + 729 * (263 + 1024 * s)) = 15167 + 59049 * s := by
  constructor
  · show T^[ 10] (1 + 243 * (263 + 1024 * s)) = 15167 + 59049 * s
    have hstart : (1 + 243 * (263 + 1024 * s)) = 63910 + 248832 * s := by ring
    rw [hstart]
    have h0 : T (63910 + 248832 * s) = 31955 + 124416 * s := by
      rw [T_even (by omega)]; omega
    have h1 : T (31955 + 124416 * s) = 47933 + 186624 * s := by
      rw [T_odd (by omega)]; omega
    have h2 : T (47933 + 186624 * s) = 71900 + 279936 * s := by
      rw [T_odd (by omega)]; omega
    have h3 : T (71900 + 279936 * s) = 35950 + 139968 * s := by
      rw [T_even (by omega)]; omega
    have h4 : T (35950 + 139968 * s) = 17975 + 69984 * s := by
      rw [T_even (by omega)]; omega
    have h5 : T (17975 + 69984 * s) = 26963 + 104976 * s := by
      rw [T_odd (by omega)]; omega
    have h6 : T (26963 + 104976 * s) = 40445 + 157464 * s := by
      rw [T_odd (by omega)]; omega
    have h7 : T (40445 + 157464 * s) = 60668 + 236196 * s := by
      rw [T_odd (by omega)]; omega
    have h8 : T (60668 + 236196 * s) = 30334 + 118098 * s := by
      rw [T_even (by omega)]; omega
    have h9 : T (30334 + 118098 * s) = 15167 + 59049 * s := by
      rw [T_even (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9]
    rfl
  · show T^[ 10] (2 + 729 * (263 + 1024 * s)) = 15167 + 59049 * s
    have hstart : (2 + 729 * (263 + 1024 * s)) = 191729 + 746496 * s := by ring
    rw [hstart]
    have h0 : T (191729 + 746496 * s) = 287594 + 1119744 * s := by
      rw [T_odd (by omega)]; omega
    have h1 : T (287594 + 1119744 * s) = 143797 + 559872 * s := by
      rw [T_even (by omega)]; omega
    have h2 : T (143797 + 559872 * s) = 215696 + 839808 * s := by
      rw [T_odd (by omega)]; omega
    have h3 : T (215696 + 839808 * s) = 107848 + 419904 * s := by
      rw [T_even (by omega)]; omega
    have h4 : T (107848 + 419904 * s) = 53924 + 209952 * s := by
      rw [T_even (by omega)]; omega
    have h5 : T (53924 + 209952 * s) = 26962 + 104976 * s := by
      rw [T_even (by omega)]; omega
    have h6 : T (26962 + 104976 * s) = 13481 + 52488 * s := by
      rw [T_even (by omega)]; omega
    have h7 : T (13481 + 52488 * s) = 20222 + 78732 * s := by
      rw [T_odd (by omega)]; omega
    have h8 : T (20222 + 78732 * s) = 10111 + 39366 * s := by
      rw [T_even (by omega)]; omega
    have h9 : T (10111 + 39366 * s) = 15167 + 59049 * s := by
      rw [T_odd (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9]
    rfl

/-- Merger class `u = 391 mod 1024`, meeting at clock 9. -/
theorem merger_u391 (s : ℕ) :
    T^[ 9] (1 + 243 * (391 + 1024 * s)) = 15032 + 39366 * s ∧
    T^[ 9] (2 + 729 * (391 + 1024 * s)) = 15032 + 39366 * s := by
  constructor
  · show T^[ 9] (1 + 243 * (391 + 1024 * s)) = 15032 + 39366 * s
    have hstart : (1 + 243 * (391 + 1024 * s)) = 95014 + 248832 * s := by ring
    rw [hstart]
    have h0 : T (95014 + 248832 * s) = 47507 + 124416 * s := by
      rw [T_even (by omega)]; omega
    have h1 : T (47507 + 124416 * s) = 71261 + 186624 * s := by
      rw [T_odd (by omega)]; omega
    have h2 : T (71261 + 186624 * s) = 106892 + 279936 * s := by
      rw [T_odd (by omega)]; omega
    have h3 : T (106892 + 279936 * s) = 53446 + 139968 * s := by
      rw [T_even (by omega)]; omega
    have h4 : T (53446 + 139968 * s) = 26723 + 69984 * s := by
      rw [T_even (by omega)]; omega
    have h5 : T (26723 + 69984 * s) = 40085 + 104976 * s := by
      rw [T_odd (by omega)]; omega
    have h6 : T (40085 + 104976 * s) = 60128 + 157464 * s := by
      rw [T_odd (by omega)]; omega
    have h7 : T (60128 + 157464 * s) = 30064 + 78732 * s := by
      rw [T_even (by omega)]; omega
    have h8 : T (30064 + 78732 * s) = 15032 + 39366 * s := by
      rw [T_even (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8]
    rfl
  · show T^[ 9] (2 + 729 * (391 + 1024 * s)) = 15032 + 39366 * s
    have hstart : (2 + 729 * (391 + 1024 * s)) = 285041 + 746496 * s := by ring
    rw [hstart]
    have h0 : T (285041 + 746496 * s) = 427562 + 1119744 * s := by
      rw [T_odd (by omega)]; omega
    have h1 : T (427562 + 1119744 * s) = 213781 + 559872 * s := by
      rw [T_even (by omega)]; omega
    have h2 : T (213781 + 559872 * s) = 320672 + 839808 * s := by
      rw [T_odd (by omega)]; omega
    have h3 : T (320672 + 839808 * s) = 160336 + 419904 * s := by
      rw [T_even (by omega)]; omega
    have h4 : T (160336 + 419904 * s) = 80168 + 209952 * s := by
      rw [T_even (by omega)]; omega
    have h5 : T (80168 + 209952 * s) = 40084 + 104976 * s := by
      rw [T_even (by omega)]; omega
    have h6 : T (40084 + 104976 * s) = 20042 + 52488 * s := by
      rw [T_even (by omega)]; omega
    have h7 : T (20042 + 52488 * s) = 10021 + 26244 * s := by
      rw [T_even (by omega)]; omega
    have h8 : T (10021 + 26244 * s) = 15032 + 39366 * s := by
      rw [T_odd (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8]
    rfl

/-- Merger class `u = 440 mod 1024`, meeting at clock 10. -/
theorem merger_u440 (s : ℕ) :
    T^[ 10] (1 + 243 * (440 + 1024 * s)) = 228359 + 531441 * s ∧
    T^[ 10] (2 + 729 * (440 + 1024 * s)) = 228359 + 531441 * s := by
  constructor
  · show T^[ 10] (1 + 243 * (440 + 1024 * s)) = 228359 + 531441 * s
    have hstart : (1 + 243 * (440 + 1024 * s)) = 106921 + 248832 * s := by ring
    rw [hstart]
    have h0 : T (106921 + 248832 * s) = 160382 + 373248 * s := by
      rw [T_odd (by omega)]; omega
    have h1 : T (160382 + 373248 * s) = 80191 + 186624 * s := by
      rw [T_even (by omega)]; omega
    have h2 : T (80191 + 186624 * s) = 120287 + 279936 * s := by
      rw [T_odd (by omega)]; omega
    have h3 : T (120287 + 279936 * s) = 180431 + 419904 * s := by
      rw [T_odd (by omega)]; omega
    have h4 : T (180431 + 419904 * s) = 270647 + 629856 * s := by
      rw [T_odd (by omega)]; omega
    have h5 : T (270647 + 629856 * s) = 405971 + 944784 * s := by
      rw [T_odd (by omega)]; omega
    have h6 : T (405971 + 944784 * s) = 608957 + 1417176 * s := by
      rw [T_odd (by omega)]; omega
    have h7 : T (608957 + 1417176 * s) = 913436 + 2125764 * s := by
      rw [T_odd (by omega)]; omega
    have h8 : T (913436 + 2125764 * s) = 456718 + 1062882 * s := by
      rw [T_even (by omega)]; omega
    have h9 : T (456718 + 1062882 * s) = 228359 + 531441 * s := by
      rw [T_even (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9]
    rfl
  · show T^[ 10] (2 + 729 * (440 + 1024 * s)) = 228359 + 531441 * s
    have hstart : (2 + 729 * (440 + 1024 * s)) = 320762 + 746496 * s := by ring
    rw [hstart]
    have h0 : T (320762 + 746496 * s) = 160381 + 373248 * s := by
      rw [T_even (by omega)]; omega
    have h1 : T (160381 + 373248 * s) = 240572 + 559872 * s := by
      rw [T_odd (by omega)]; omega
    have h2 : T (240572 + 559872 * s) = 120286 + 279936 * s := by
      rw [T_even (by omega)]; omega
    have h3 : T (120286 + 279936 * s) = 60143 + 139968 * s := by
      rw [T_even (by omega)]; omega
    have h4 : T (60143 + 139968 * s) = 90215 + 209952 * s := by
      rw [T_odd (by omega)]; omega
    have h5 : T (90215 + 209952 * s) = 135323 + 314928 * s := by
      rw [T_odd (by omega)]; omega
    have h6 : T (135323 + 314928 * s) = 202985 + 472392 * s := by
      rw [T_odd (by omega)]; omega
    have h7 : T (202985 + 472392 * s) = 304478 + 708588 * s := by
      rw [T_odd (by omega)]; omega
    have h8 : T (304478 + 708588 * s) = 152239 + 354294 * s := by
      rw [T_even (by omega)]; omega
    have h9 : T (152239 + 354294 * s) = 228359 + 531441 * s := by
      rw [T_odd (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9]
    rfl

/-- Merger class `u = 484 mod 1024`, meeting at clock 10. -/
theorem merger_u484 (s : ℕ) :
    T^[ 10] (1 + 243 * (484 + 1024 * s)) = 27911 + 59049 * s ∧
    T^[ 10] (2 + 729 * (484 + 1024 * s)) = 27911 + 59049 * s := by
  constructor
  · show T^[ 10] (1 + 243 * (484 + 1024 * s)) = 27911 + 59049 * s
    have hstart : (1 + 243 * (484 + 1024 * s)) = 117613 + 248832 * s := by ring
    rw [hstart]
    have h0 : T (117613 + 248832 * s) = 176420 + 373248 * s := by
      rw [T_odd (by omega)]; omega
    have h1 : T (176420 + 373248 * s) = 88210 + 186624 * s := by
      rw [T_even (by omega)]; omega
    have h2 : T (88210 + 186624 * s) = 44105 + 93312 * s := by
      rw [T_even (by omega)]; omega
    have h3 : T (44105 + 93312 * s) = 66158 + 139968 * s := by
      rw [T_odd (by omega)]; omega
    have h4 : T (66158 + 139968 * s) = 33079 + 69984 * s := by
      rw [T_even (by omega)]; omega
    have h5 : T (33079 + 69984 * s) = 49619 + 104976 * s := by
      rw [T_odd (by omega)]; omega
    have h6 : T (49619 + 104976 * s) = 74429 + 157464 * s := by
      rw [T_odd (by omega)]; omega
    have h7 : T (74429 + 157464 * s) = 111644 + 236196 * s := by
      rw [T_odd (by omega)]; omega
    have h8 : T (111644 + 236196 * s) = 55822 + 118098 * s := by
      rw [T_even (by omega)]; omega
    have h9 : T (55822 + 118098 * s) = 27911 + 59049 * s := by
      rw [T_even (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9]
    rfl
  · show T^[ 10] (2 + 729 * (484 + 1024 * s)) = 27911 + 59049 * s
    have hstart : (2 + 729 * (484 + 1024 * s)) = 352838 + 746496 * s := by ring
    rw [hstart]
    have h0 : T (352838 + 746496 * s) = 176419 + 373248 * s := by
      rw [T_even (by omega)]; omega
    have h1 : T (176419 + 373248 * s) = 264629 + 559872 * s := by
      rw [T_odd (by omega)]; omega
    have h2 : T (264629 + 559872 * s) = 396944 + 839808 * s := by
      rw [T_odd (by omega)]; omega
    have h3 : T (396944 + 839808 * s) = 198472 + 419904 * s := by
      rw [T_even (by omega)]; omega
    have h4 : T (198472 + 419904 * s) = 99236 + 209952 * s := by
      rw [T_even (by omega)]; omega
    have h5 : T (99236 + 209952 * s) = 49618 + 104976 * s := by
      rw [T_even (by omega)]; omega
    have h6 : T (49618 + 104976 * s) = 24809 + 52488 * s := by
      rw [T_even (by omega)]; omega
    have h7 : T (24809 + 52488 * s) = 37214 + 78732 * s := by
      rw [T_odd (by omega)]; omega
    have h8 : T (37214 + 78732 * s) = 18607 + 39366 * s := by
      rw [T_even (by omega)]; omega
    have h9 : T (18607 + 39366 * s) = 27911 + 59049 * s := by
      rw [T_odd (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9]
    rfl

/-- Merger class `u = 522 mod 1024`, meeting at clock 9. -/
theorem merger_u522 (s : ℕ) :
    T^[ 9] (1 + 243 * (522 + 1024 * s)) = 541829 + 1062882 * s ∧
    T^[ 9] (2 + 729 * (522 + 1024 * s)) = 541829 + 1062882 * s := by
  constructor
  · show T^[ 9] (1 + 243 * (522 + 1024 * s)) = 541829 + 1062882 * s
    have hstart : (1 + 243 * (522 + 1024 * s)) = 126847 + 248832 * s := by ring
    rw [hstart]
    have h0 : T (126847 + 248832 * s) = 190271 + 373248 * s := by
      rw [T_odd (by omega)]; omega
    have h1 : T (190271 + 373248 * s) = 285407 + 559872 * s := by
      rw [T_odd (by omega)]; omega
    have h2 : T (285407 + 559872 * s) = 428111 + 839808 * s := by
      rw [T_odd (by omega)]; omega
    have h3 : T (428111 + 839808 * s) = 642167 + 1259712 * s := by
      rw [T_odd (by omega)]; omega
    have h4 : T (642167 + 1259712 * s) = 963251 + 1889568 * s := by
      rw [T_odd (by omega)]; omega
    have h5 : T (963251 + 1889568 * s) = 1444877 + 2834352 * s := by
      rw [T_odd (by omega)]; omega
    have h6 : T (1444877 + 2834352 * s) = 2167316 + 4251528 * s := by
      rw [T_odd (by omega)]; omega
    have h7 : T (2167316 + 4251528 * s) = 1083658 + 2125764 * s := by
      rw [T_even (by omega)]; omega
    have h8 : T (1083658 + 2125764 * s) = 541829 + 1062882 * s := by
      rw [T_even (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8]
    rfl
  · show T^[ 9] (2 + 729 * (522 + 1024 * s)) = 541829 + 1062882 * s
    have hstart : (2 + 729 * (522 + 1024 * s)) = 380540 + 746496 * s := by ring
    rw [hstart]
    have h0 : T (380540 + 746496 * s) = 190270 + 373248 * s := by
      rw [T_even (by omega)]; omega
    have h1 : T (190270 + 373248 * s) = 95135 + 186624 * s := by
      rw [T_even (by omega)]; omega
    have h2 : T (95135 + 186624 * s) = 142703 + 279936 * s := by
      rw [T_odd (by omega)]; omega
    have h3 : T (142703 + 279936 * s) = 214055 + 419904 * s := by
      rw [T_odd (by omega)]; omega
    have h4 : T (214055 + 419904 * s) = 321083 + 629856 * s := by
      rw [T_odd (by omega)]; omega
    have h5 : T (321083 + 629856 * s) = 481625 + 944784 * s := by
      rw [T_odd (by omega)]; omega
    have h6 : T (481625 + 944784 * s) = 722438 + 1417176 * s := by
      rw [T_odd (by omega)]; omega
    have h7 : T (722438 + 1417176 * s) = 361219 + 708588 * s := by
      rw [T_even (by omega)]; omega
    have h8 : T (361219 + 708588 * s) = 541829 + 1062882 * s := by
      rw [T_odd (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8]
    rfl

/-- Merger class `u = 544 mod 1024`, meeting at clock 9. -/
theorem merger_u544 (s : ℕ) :
    T^[ 9] (1 + 243 * (544 + 1024 * s)) = 62741 + 118098 * s ∧
    T^[ 9] (2 + 729 * (544 + 1024 * s)) = 62741 + 118098 * s := by
  constructor
  · show T^[ 9] (1 + 243 * (544 + 1024 * s)) = 62741 + 118098 * s
    have hstart : (1 + 243 * (544 + 1024 * s)) = 132193 + 248832 * s := by ring
    rw [hstart]
    have h0 : T (132193 + 248832 * s) = 198290 + 373248 * s := by
      rw [T_odd (by omega)]; omega
    have h1 : T (198290 + 373248 * s) = 99145 + 186624 * s := by
      rw [T_even (by omega)]; omega
    have h2 : T (99145 + 186624 * s) = 148718 + 279936 * s := by
      rw [T_odd (by omega)]; omega
    have h3 : T (148718 + 279936 * s) = 74359 + 139968 * s := by
      rw [T_even (by omega)]; omega
    have h4 : T (74359 + 139968 * s) = 111539 + 209952 * s := by
      rw [T_odd (by omega)]; omega
    have h5 : T (111539 + 209952 * s) = 167309 + 314928 * s := by
      rw [T_odd (by omega)]; omega
    have h6 : T (167309 + 314928 * s) = 250964 + 472392 * s := by
      rw [T_odd (by omega)]; omega
    have h7 : T (250964 + 472392 * s) = 125482 + 236196 * s := by
      rw [T_even (by omega)]; omega
    have h8 : T (125482 + 236196 * s) = 62741 + 118098 * s := by
      rw [T_even (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8]
    rfl
  · show T^[ 9] (2 + 729 * (544 + 1024 * s)) = 62741 + 118098 * s
    have hstart : (2 + 729 * (544 + 1024 * s)) = 396578 + 746496 * s := by ring
    rw [hstart]
    have h0 : T (396578 + 746496 * s) = 198289 + 373248 * s := by
      rw [T_even (by omega)]; omega
    have h1 : T (198289 + 373248 * s) = 297434 + 559872 * s := by
      rw [T_odd (by omega)]; omega
    have h2 : T (297434 + 559872 * s) = 148717 + 279936 * s := by
      rw [T_even (by omega)]; omega
    have h3 : T (148717 + 279936 * s) = 223076 + 419904 * s := by
      rw [T_odd (by omega)]; omega
    have h4 : T (223076 + 419904 * s) = 111538 + 209952 * s := by
      rw [T_even (by omega)]; omega
    have h5 : T (111538 + 209952 * s) = 55769 + 104976 * s := by
      rw [T_even (by omega)]; omega
    have h6 : T (55769 + 104976 * s) = 83654 + 157464 * s := by
      rw [T_odd (by omega)]; omega
    have h7 : T (83654 + 157464 * s) = 41827 + 78732 * s := by
      rw [T_even (by omega)]; omega
    have h8 : T (41827 + 78732 * s) = 62741 + 118098 * s := by
      rw [T_odd (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8]
    rfl

/-- Merger class `u = 555 mod 1024`, meeting at clock 9. -/
theorem merger_u555 (s : ℕ) :
    T^[ 9] (1 + 243 * (555 + 1024 * s)) = 64010 + 118098 * s ∧
    T^[ 9] (2 + 729 * (555 + 1024 * s)) = 64010 + 118098 * s := by
  constructor
  · show T^[ 9] (1 + 243 * (555 + 1024 * s)) = 64010 + 118098 * s
    have hstart : (1 + 243 * (555 + 1024 * s)) = 134866 + 248832 * s := by ring
    rw [hstart]
    have h0 : T (134866 + 248832 * s) = 67433 + 124416 * s := by
      rw [T_even (by omega)]; omega
    have h1 : T (67433 + 124416 * s) = 101150 + 186624 * s := by
      rw [T_odd (by omega)]; omega
    have h2 : T (101150 + 186624 * s) = 50575 + 93312 * s := by
      rw [T_even (by omega)]; omega
    have h3 : T (50575 + 93312 * s) = 75863 + 139968 * s := by
      rw [T_odd (by omega)]; omega
    have h4 : T (75863 + 139968 * s) = 113795 + 209952 * s := by
      rw [T_odd (by omega)]; omega
    have h5 : T (113795 + 209952 * s) = 170693 + 314928 * s := by
      rw [T_odd (by omega)]; omega
    have h6 : T (170693 + 314928 * s) = 256040 + 472392 * s := by
      rw [T_odd (by omega)]; omega
    have h7 : T (256040 + 472392 * s) = 128020 + 236196 * s := by
      rw [T_even (by omega)]; omega
    have h8 : T (128020 + 236196 * s) = 64010 + 118098 * s := by
      rw [T_even (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8]
    rfl
  · show T^[ 9] (2 + 729 * (555 + 1024 * s)) = 64010 + 118098 * s
    have hstart : (2 + 729 * (555 + 1024 * s)) = 404597 + 746496 * s := by ring
    rw [hstart]
    have h0 : T (404597 + 746496 * s) = 606896 + 1119744 * s := by
      rw [T_odd (by omega)]; omega
    have h1 : T (606896 + 1119744 * s) = 303448 + 559872 * s := by
      rw [T_even (by omega)]; omega
    have h2 : T (303448 + 559872 * s) = 151724 + 279936 * s := by
      rw [T_even (by omega)]; omega
    have h3 : T (151724 + 279936 * s) = 75862 + 139968 * s := by
      rw [T_even (by omega)]; omega
    have h4 : T (75862 + 139968 * s) = 37931 + 69984 * s := by
      rw [T_even (by omega)]; omega
    have h5 : T (37931 + 69984 * s) = 56897 + 104976 * s := by
      rw [T_odd (by omega)]; omega
    have h6 : T (56897 + 104976 * s) = 85346 + 157464 * s := by
      rw [T_odd (by omega)]; omega
    have h7 : T (85346 + 157464 * s) = 42673 + 78732 * s := by
      rw [T_even (by omega)]; omega
    have h8 : T (42673 + 78732 * s) = 64010 + 118098 * s := by
      rw [T_odd (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8]
    rfl

/-- Merger class `u = 568 mod 1024`, meeting at clock 9. -/
theorem merger_u568 (s : ℕ) :
    T^[ 9] (1 + 243 * (568 + 1024 * s)) = 196526 + 354294 * s ∧
    T^[ 9] (2 + 729 * (568 + 1024 * s)) = 196526 + 354294 * s := by
  constructor
  · show T^[ 9] (1 + 243 * (568 + 1024 * s)) = 196526 + 354294 * s
    have hstart : (1 + 243 * (568 + 1024 * s)) = 138025 + 248832 * s := by ring
    rw [hstart]
    have h0 : T (138025 + 248832 * s) = 207038 + 373248 * s := by
      rw [T_odd (by omega)]; omega
    have h1 : T (207038 + 373248 * s) = 103519 + 186624 * s := by
      rw [T_even (by omega)]; omega
    have h2 : T (103519 + 186624 * s) = 155279 + 279936 * s := by
      rw [T_odd (by omega)]; omega
    have h3 : T (155279 + 279936 * s) = 232919 + 419904 * s := by
      rw [T_odd (by omega)]; omega
    have h4 : T (232919 + 419904 * s) = 349379 + 629856 * s := by
      rw [T_odd (by omega)]; omega
    have h5 : T (349379 + 629856 * s) = 524069 + 944784 * s := by
      rw [T_odd (by omega)]; omega
    have h6 : T (524069 + 944784 * s) = 786104 + 1417176 * s := by
      rw [T_odd (by omega)]; omega
    have h7 : T (786104 + 1417176 * s) = 393052 + 708588 * s := by
      rw [T_even (by omega)]; omega
    have h8 : T (393052 + 708588 * s) = 196526 + 354294 * s := by
      rw [T_even (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8]
    rfl
  · show T^[ 9] (2 + 729 * (568 + 1024 * s)) = 196526 + 354294 * s
    have hstart : (2 + 729 * (568 + 1024 * s)) = 414074 + 746496 * s := by ring
    rw [hstart]
    have h0 : T (414074 + 746496 * s) = 207037 + 373248 * s := by
      rw [T_even (by omega)]; omega
    have h1 : T (207037 + 373248 * s) = 310556 + 559872 * s := by
      rw [T_odd (by omega)]; omega
    have h2 : T (310556 + 559872 * s) = 155278 + 279936 * s := by
      rw [T_even (by omega)]; omega
    have h3 : T (155278 + 279936 * s) = 77639 + 139968 * s := by
      rw [T_even (by omega)]; omega
    have h4 : T (77639 + 139968 * s) = 116459 + 209952 * s := by
      rw [T_odd (by omega)]; omega
    have h5 : T (116459 + 209952 * s) = 174689 + 314928 * s := by
      rw [T_odd (by omega)]; omega
    have h6 : T (174689 + 314928 * s) = 262034 + 472392 * s := by
      rw [T_odd (by omega)]; omega
    have h7 : T (262034 + 472392 * s) = 131017 + 236196 * s := by
      rw [T_even (by omega)]; omega
    have h8 : T (131017 + 236196 * s) = 196526 + 354294 * s := by
      rw [T_odd (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8]
    rfl

/-- Merger class `u = 612 mod 1024`, meeting at clock 9. -/
theorem merger_u612 (s : ℕ) :
    T^[ 9] (1 + 243 * (612 + 1024 * s)) = 23528 + 39366 * s ∧
    T^[ 9] (2 + 729 * (612 + 1024 * s)) = 23528 + 39366 * s := by
  constructor
  · show T^[ 9] (1 + 243 * (612 + 1024 * s)) = 23528 + 39366 * s
    have hstart : (1 + 243 * (612 + 1024 * s)) = 148717 + 248832 * s := by ring
    rw [hstart]
    have h0 : T (148717 + 248832 * s) = 223076 + 373248 * s := by
      rw [T_odd (by omega)]; omega
    have h1 : T (223076 + 373248 * s) = 111538 + 186624 * s := by
      rw [T_even (by omega)]; omega
    have h2 : T (111538 + 186624 * s) = 55769 + 93312 * s := by
      rw [T_even (by omega)]; omega
    have h3 : T (55769 + 93312 * s) = 83654 + 139968 * s := by
      rw [T_odd (by omega)]; omega
    have h4 : T (83654 + 139968 * s) = 41827 + 69984 * s := by
      rw [T_even (by omega)]; omega
    have h5 : T (41827 + 69984 * s) = 62741 + 104976 * s := by
      rw [T_odd (by omega)]; omega
    have h6 : T (62741 + 104976 * s) = 94112 + 157464 * s := by
      rw [T_odd (by omega)]; omega
    have h7 : T (94112 + 157464 * s) = 47056 + 78732 * s := by
      rw [T_even (by omega)]; omega
    have h8 : T (47056 + 78732 * s) = 23528 + 39366 * s := by
      rw [T_even (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8]
    rfl
  · show T^[ 9] (2 + 729 * (612 + 1024 * s)) = 23528 + 39366 * s
    have hstart : (2 + 729 * (612 + 1024 * s)) = 446150 + 746496 * s := by ring
    rw [hstart]
    have h0 : T (446150 + 746496 * s) = 223075 + 373248 * s := by
      rw [T_even (by omega)]; omega
    have h1 : T (223075 + 373248 * s) = 334613 + 559872 * s := by
      rw [T_odd (by omega)]; omega
    have h2 : T (334613 + 559872 * s) = 501920 + 839808 * s := by
      rw [T_odd (by omega)]; omega
    have h3 : T (501920 + 839808 * s) = 250960 + 419904 * s := by
      rw [T_even (by omega)]; omega
    have h4 : T (250960 + 419904 * s) = 125480 + 209952 * s := by
      rw [T_even (by omega)]; omega
    have h5 : T (125480 + 209952 * s) = 62740 + 104976 * s := by
      rw [T_even (by omega)]; omega
    have h6 : T (62740 + 104976 * s) = 31370 + 52488 * s := by
      rw [T_even (by omega)]; omega
    have h7 : T (31370 + 52488 * s) = 15685 + 26244 * s := by
      rw [T_even (by omega)]; omega
    have h8 : T (15685 + 26244 * s) = 23528 + 39366 * s := by
      rw [T_odd (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8]
    rfl

/-- Merger class `u = 650 mod 1024`, meeting at clock 10. -/
theorem merger_u650 (s : ℕ) :
    T^[ 10] (1 + 243 * (650 + 1024 * s)) = 1012034 + 1594323 * s ∧
    T^[ 10] (2 + 729 * (650 + 1024 * s)) = 1012034 + 1594323 * s := by
  constructor
  · show T^[ 10] (1 + 243 * (650 + 1024 * s)) = 1012034 + 1594323 * s
    have hstart : (1 + 243 * (650 + 1024 * s)) = 157951 + 248832 * s := by ring
    rw [hstart]
    have h0 : T (157951 + 248832 * s) = 236927 + 373248 * s := by
      rw [T_odd (by omega)]; omega
    have h1 : T (236927 + 373248 * s) = 355391 + 559872 * s := by
      rw [T_odd (by omega)]; omega
    have h2 : T (355391 + 559872 * s) = 533087 + 839808 * s := by
      rw [T_odd (by omega)]; omega
    have h3 : T (533087 + 839808 * s) = 799631 + 1259712 * s := by
      rw [T_odd (by omega)]; omega
    have h4 : T (799631 + 1259712 * s) = 1199447 + 1889568 * s := by
      rw [T_odd (by omega)]; omega
    have h5 : T (1199447 + 1889568 * s) = 1799171 + 2834352 * s := by
      rw [T_odd (by omega)]; omega
    have h6 : T (1799171 + 2834352 * s) = 2698757 + 4251528 * s := by
      rw [T_odd (by omega)]; omega
    have h7 : T (2698757 + 4251528 * s) = 4048136 + 6377292 * s := by
      rw [T_odd (by omega)]; omega
    have h8 : T (4048136 + 6377292 * s) = 2024068 + 3188646 * s := by
      rw [T_even (by omega)]; omega
    have h9 : T (2024068 + 3188646 * s) = 1012034 + 1594323 * s := by
      rw [T_even (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9]
    rfl
  · show T^[ 10] (2 + 729 * (650 + 1024 * s)) = 1012034 + 1594323 * s
    have hstart : (2 + 729 * (650 + 1024 * s)) = 473852 + 746496 * s := by ring
    rw [hstart]
    have h0 : T (473852 + 746496 * s) = 236926 + 373248 * s := by
      rw [T_even (by omega)]; omega
    have h1 : T (236926 + 373248 * s) = 118463 + 186624 * s := by
      rw [T_even (by omega)]; omega
    have h2 : T (118463 + 186624 * s) = 177695 + 279936 * s := by
      rw [T_odd (by omega)]; omega
    have h3 : T (177695 + 279936 * s) = 266543 + 419904 * s := by
      rw [T_odd (by omega)]; omega
    have h4 : T (266543 + 419904 * s) = 399815 + 629856 * s := by
      rw [T_odd (by omega)]; omega
    have h5 : T (399815 + 629856 * s) = 599723 + 944784 * s := by
      rw [T_odd (by omega)]; omega
    have h6 : T (599723 + 944784 * s) = 899585 + 1417176 * s := by
      rw [T_odd (by omega)]; omega
    have h7 : T (899585 + 1417176 * s) = 1349378 + 2125764 * s := by
      rw [T_odd (by omega)]; omega
    have h8 : T (1349378 + 2125764 * s) = 674689 + 1062882 * s := by
      rw [T_even (by omega)]; omega
    have h9 : T (674689 + 1062882 * s) = 1012034 + 1594323 * s := by
      rw [T_odd (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9]
    rfl

/-- Merger class `u = 672 mod 1024`, meeting at clock 10. -/
theorem merger_u672 (s : ℕ) :
    T^[ 10] (1 + 243 * (672 + 1024 * s)) = 116255 + 177147 * s ∧
    T^[ 10] (2 + 729 * (672 + 1024 * s)) = 116255 + 177147 * s := by
  constructor
  · show T^[ 10] (1 + 243 * (672 + 1024 * s)) = 116255 + 177147 * s
    have hstart : (1 + 243 * (672 + 1024 * s)) = 163297 + 248832 * s := by ring
    rw [hstart]
    have h0 : T (163297 + 248832 * s) = 244946 + 373248 * s := by
      rw [T_odd (by omega)]; omega
    have h1 : T (244946 + 373248 * s) = 122473 + 186624 * s := by
      rw [T_even (by omega)]; omega
    have h2 : T (122473 + 186624 * s) = 183710 + 279936 * s := by
      rw [T_odd (by omega)]; omega
    have h3 : T (183710 + 279936 * s) = 91855 + 139968 * s := by
      rw [T_even (by omega)]; omega
    have h4 : T (91855 + 139968 * s) = 137783 + 209952 * s := by
      rw [T_odd (by omega)]; omega
    have h5 : T (137783 + 209952 * s) = 206675 + 314928 * s := by
      rw [T_odd (by omega)]; omega
    have h6 : T (206675 + 314928 * s) = 310013 + 472392 * s := by
      rw [T_odd (by omega)]; omega
    have h7 : T (310013 + 472392 * s) = 465020 + 708588 * s := by
      rw [T_odd (by omega)]; omega
    have h8 : T (465020 + 708588 * s) = 232510 + 354294 * s := by
      rw [T_even (by omega)]; omega
    have h9 : T (232510 + 354294 * s) = 116255 + 177147 * s := by
      rw [T_even (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9]
    rfl
  · show T^[ 10] (2 + 729 * (672 + 1024 * s)) = 116255 + 177147 * s
    have hstart : (2 + 729 * (672 + 1024 * s)) = 489890 + 746496 * s := by ring
    rw [hstart]
    have h0 : T (489890 + 746496 * s) = 244945 + 373248 * s := by
      rw [T_even (by omega)]; omega
    have h1 : T (244945 + 373248 * s) = 367418 + 559872 * s := by
      rw [T_odd (by omega)]; omega
    have h2 : T (367418 + 559872 * s) = 183709 + 279936 * s := by
      rw [T_even (by omega)]; omega
    have h3 : T (183709 + 279936 * s) = 275564 + 419904 * s := by
      rw [T_odd (by omega)]; omega
    have h4 : T (275564 + 419904 * s) = 137782 + 209952 * s := by
      rw [T_even (by omega)]; omega
    have h5 : T (137782 + 209952 * s) = 68891 + 104976 * s := by
      rw [T_even (by omega)]; omega
    have h6 : T (68891 + 104976 * s) = 103337 + 157464 * s := by
      rw [T_odd (by omega)]; omega
    have h7 : T (103337 + 157464 * s) = 155006 + 236196 * s := by
      rw [T_odd (by omega)]; omega
    have h8 : T (155006 + 236196 * s) = 77503 + 118098 * s := by
      rw [T_even (by omega)]; omega
    have h9 : T (77503 + 118098 * s) = 116255 + 177147 * s := by
      rw [T_odd (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9]
    rfl

/-- Merger class `u = 763 mod 1024`, meeting at clock 9. -/
theorem merger_u763 (s : ℕ) :
    T^[ 9] (1 + 243 * (763 + 1024 * s)) = 29333 + 39366 * s ∧
    T^[ 9] (2 + 729 * (763 + 1024 * s)) = 29333 + 39366 * s := by
  constructor
  · show T^[ 9] (1 + 243 * (763 + 1024 * s)) = 29333 + 39366 * s
    have hstart : (1 + 243 * (763 + 1024 * s)) = 185410 + 248832 * s := by ring
    rw [hstart]
    have h0 : T (185410 + 248832 * s) = 92705 + 124416 * s := by
      rw [T_even (by omega)]; omega
    have h1 : T (92705 + 124416 * s) = 139058 + 186624 * s := by
      rw [T_odd (by omega)]; omega
    have h2 : T (139058 + 186624 * s) = 69529 + 93312 * s := by
      rw [T_even (by omega)]; omega
    have h3 : T (69529 + 93312 * s) = 104294 + 139968 * s := by
      rw [T_odd (by omega)]; omega
    have h4 : T (104294 + 139968 * s) = 52147 + 69984 * s := by
      rw [T_even (by omega)]; omega
    have h5 : T (52147 + 69984 * s) = 78221 + 104976 * s := by
      rw [T_odd (by omega)]; omega
    have h6 : T (78221 + 104976 * s) = 117332 + 157464 * s := by
      rw [T_odd (by omega)]; omega
    have h7 : T (117332 + 157464 * s) = 58666 + 78732 * s := by
      rw [T_even (by omega)]; omega
    have h8 : T (58666 + 78732 * s) = 29333 + 39366 * s := by
      rw [T_even (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8]
    rfl
  · show T^[ 9] (2 + 729 * (763 + 1024 * s)) = 29333 + 39366 * s
    have hstart : (2 + 729 * (763 + 1024 * s)) = 556229 + 746496 * s := by ring
    rw [hstart]
    have h0 : T (556229 + 746496 * s) = 834344 + 1119744 * s := by
      rw [T_odd (by omega)]; omega
    have h1 : T (834344 + 1119744 * s) = 417172 + 559872 * s := by
      rw [T_even (by omega)]; omega
    have h2 : T (417172 + 559872 * s) = 208586 + 279936 * s := by
      rw [T_even (by omega)]; omega
    have h3 : T (208586 + 279936 * s) = 104293 + 139968 * s := by
      rw [T_even (by omega)]; omega
    have h4 : T (104293 + 139968 * s) = 156440 + 209952 * s := by
      rw [T_odd (by omega)]; omega
    have h5 : T (156440 + 209952 * s) = 78220 + 104976 * s := by
      rw [T_even (by omega)]; omega
    have h6 : T (78220 + 104976 * s) = 39110 + 52488 * s := by
      rw [T_even (by omega)]; omega
    have h7 : T (39110 + 52488 * s) = 19555 + 26244 * s := by
      rw [T_even (by omega)]; omega
    have h8 : T (19555 + 26244 * s) = 29333 + 39366 * s := by
      rw [T_odd (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8]
    rfl

/-- Merger class `u = 782 mod 1024`, meeting at clock 10. -/
theorem merger_u782 (s : ℕ) :
    T^[ 10] (1 + 243 * (782 + 1024 * s)) = 15032 + 19683 * s ∧
    T^[ 10] (2 + 729 * (782 + 1024 * s)) = 15032 + 19683 * s := by
  constructor
  · show T^[ 10] (1 + 243 * (782 + 1024 * s)) = 15032 + 19683 * s
    have hstart : (1 + 243 * (782 + 1024 * s)) = 190027 + 248832 * s := by ring
    rw [hstart]
    have h0 : T (190027 + 248832 * s) = 285041 + 373248 * s := by
      rw [T_odd (by omega)]; omega
    have h1 : T (285041 + 373248 * s) = 427562 + 559872 * s := by
      rw [T_odd (by omega)]; omega
    have h2 : T (427562 + 559872 * s) = 213781 + 279936 * s := by
      rw [T_even (by omega)]; omega
    have h3 : T (213781 + 279936 * s) = 320672 + 419904 * s := by
      rw [T_odd (by omega)]; omega
    have h4 : T (320672 + 419904 * s) = 160336 + 209952 * s := by
      rw [T_even (by omega)]; omega
    have h5 : T (160336 + 209952 * s) = 80168 + 104976 * s := by
      rw [T_even (by omega)]; omega
    have h6 : T (80168 + 104976 * s) = 40084 + 52488 * s := by
      rw [T_even (by omega)]; omega
    have h7 : T (40084 + 52488 * s) = 20042 + 26244 * s := by
      rw [T_even (by omega)]; omega
    have h8 : T (20042 + 26244 * s) = 10021 + 13122 * s := by
      rw [T_even (by omega)]; omega
    have h9 : T (10021 + 13122 * s) = 15032 + 19683 * s := by
      rw [T_odd (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9]
    rfl
  · show T^[ 10] (2 + 729 * (782 + 1024 * s)) = 15032 + 19683 * s
    have hstart : (2 + 729 * (782 + 1024 * s)) = 570080 + 746496 * s := by ring
    rw [hstart]
    have h0 : T (570080 + 746496 * s) = 285040 + 373248 * s := by
      rw [T_even (by omega)]; omega
    have h1 : T (285040 + 373248 * s) = 142520 + 186624 * s := by
      rw [T_even (by omega)]; omega
    have h2 : T (142520 + 186624 * s) = 71260 + 93312 * s := by
      rw [T_even (by omega)]; omega
    have h3 : T (71260 + 93312 * s) = 35630 + 46656 * s := by
      rw [T_even (by omega)]; omega
    have h4 : T (35630 + 46656 * s) = 17815 + 23328 * s := by
      rw [T_even (by omega)]; omega
    have h5 : T (17815 + 23328 * s) = 26723 + 34992 * s := by
      rw [T_odd (by omega)]; omega
    have h6 : T (26723 + 34992 * s) = 40085 + 52488 * s := by
      rw [T_odd (by omega)]; omega
    have h7 : T (40085 + 52488 * s) = 60128 + 78732 * s := by
      rw [T_odd (by omega)]; omega
    have h8 : T (60128 + 78732 * s) = 30064 + 39366 * s := by
      rw [T_even (by omega)]; omega
    have h9 : T (30064 + 39366 * s) = 15032 + 19683 * s := by
      rw [T_even (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9]
    rfl

/-- Merger class `u = 841 mod 1024`, meeting at clock 10. -/
theorem merger_u841 (s : ℕ) :
    T^[ 10] (1 + 243 * (841 + 1024 * s)) = 16166 + 19683 * s ∧
    T^[ 10] (2 + 729 * (841 + 1024 * s)) = 16166 + 19683 * s := by
  constructor
  · show T^[ 10] (1 + 243 * (841 + 1024 * s)) = 16166 + 19683 * s
    have hstart : (1 + 243 * (841 + 1024 * s)) = 204364 + 248832 * s := by ring
    rw [hstart]
    have h0 : T (204364 + 248832 * s) = 102182 + 124416 * s := by
      rw [T_even (by omega)]; omega
    have h1 : T (102182 + 124416 * s) = 51091 + 62208 * s := by
      rw [T_even (by omega)]; omega
    have h2 : T (51091 + 62208 * s) = 76637 + 93312 * s := by
      rw [T_odd (by omega)]; omega
    have h3 : T (76637 + 93312 * s) = 114956 + 139968 * s := by
      rw [T_odd (by omega)]; omega
    have h4 : T (114956 + 139968 * s) = 57478 + 69984 * s := by
      rw [T_even (by omega)]; omega
    have h5 : T (57478 + 69984 * s) = 28739 + 34992 * s := by
      rw [T_even (by omega)]; omega
    have h6 : T (28739 + 34992 * s) = 43109 + 52488 * s := by
      rw [T_odd (by omega)]; omega
    have h7 : T (43109 + 52488 * s) = 64664 + 78732 * s := by
      rw [T_odd (by omega)]; omega
    have h8 : T (64664 + 78732 * s) = 32332 + 39366 * s := by
      rw [T_even (by omega)]; omega
    have h9 : T (32332 + 39366 * s) = 16166 + 19683 * s := by
      rw [T_even (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9]
    rfl
  · show T^[ 10] (2 + 729 * (841 + 1024 * s)) = 16166 + 19683 * s
    have hstart : (2 + 729 * (841 + 1024 * s)) = 613091 + 746496 * s := by ring
    rw [hstart]
    have h0 : T (613091 + 746496 * s) = 919637 + 1119744 * s := by
      rw [T_odd (by omega)]; omega
    have h1 : T (919637 + 1119744 * s) = 1379456 + 1679616 * s := by
      rw [T_odd (by omega)]; omega
    have h2 : T (1379456 + 1679616 * s) = 689728 + 839808 * s := by
      rw [T_even (by omega)]; omega
    have h3 : T (689728 + 839808 * s) = 344864 + 419904 * s := by
      rw [T_even (by omega)]; omega
    have h4 : T (344864 + 419904 * s) = 172432 + 209952 * s := by
      rw [T_even (by omega)]; omega
    have h5 : T (172432 + 209952 * s) = 86216 + 104976 * s := by
      rw [T_even (by omega)]; omega
    have h6 : T (86216 + 104976 * s) = 43108 + 52488 * s := by
      rw [T_even (by omega)]; omega
    have h7 : T (43108 + 52488 * s) = 21554 + 26244 * s := by
      rw [T_even (by omega)]; omega
    have h8 : T (21554 + 26244 * s) = 10777 + 13122 * s := by
      rw [T_even (by omega)]; omega
    have h9 : T (10777 + 13122 * s) = 16166 + 19683 * s := by
      rw [T_odd (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9]
    rfl

/-- Merger class `u = 903 mod 1024`, meeting at clock 9. -/
theorem merger_u903 (s : ℕ) :
    T^[ 9] (1 + 243 * (903 + 1024 * s)) = 34715 + 39366 * s ∧
    T^[ 9] (2 + 729 * (903 + 1024 * s)) = 34715 + 39366 * s := by
  constructor
  · show T^[ 9] (1 + 243 * (903 + 1024 * s)) = 34715 + 39366 * s
    have hstart : (1 + 243 * (903 + 1024 * s)) = 219430 + 248832 * s := by ring
    rw [hstart]
    have h0 : T (219430 + 248832 * s) = 109715 + 124416 * s := by
      rw [T_even (by omega)]; omega
    have h1 : T (109715 + 124416 * s) = 164573 + 186624 * s := by
      rw [T_odd (by omega)]; omega
    have h2 : T (164573 + 186624 * s) = 246860 + 279936 * s := by
      rw [T_odd (by omega)]; omega
    have h3 : T (246860 + 279936 * s) = 123430 + 139968 * s := by
      rw [T_even (by omega)]; omega
    have h4 : T (123430 + 139968 * s) = 61715 + 69984 * s := by
      rw [T_even (by omega)]; omega
    have h5 : T (61715 + 69984 * s) = 92573 + 104976 * s := by
      rw [T_odd (by omega)]; omega
    have h6 : T (92573 + 104976 * s) = 138860 + 157464 * s := by
      rw [T_odd (by omega)]; omega
    have h7 : T (138860 + 157464 * s) = 69430 + 78732 * s := by
      rw [T_even (by omega)]; omega
    have h8 : T (69430 + 78732 * s) = 34715 + 39366 * s := by
      rw [T_even (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8]
    rfl
  · show T^[ 9] (2 + 729 * (903 + 1024 * s)) = 34715 + 39366 * s
    have hstart : (2 + 729 * (903 + 1024 * s)) = 658289 + 746496 * s := by ring
    rw [hstart]
    have h0 : T (658289 + 746496 * s) = 987434 + 1119744 * s := by
      rw [T_odd (by omega)]; omega
    have h1 : T (987434 + 1119744 * s) = 493717 + 559872 * s := by
      rw [T_even (by omega)]; omega
    have h2 : T (493717 + 559872 * s) = 740576 + 839808 * s := by
      rw [T_odd (by omega)]; omega
    have h3 : T (740576 + 839808 * s) = 370288 + 419904 * s := by
      rw [T_even (by omega)]; omega
    have h4 : T (370288 + 419904 * s) = 185144 + 209952 * s := by
      rw [T_even (by omega)]; omega
    have h5 : T (185144 + 209952 * s) = 92572 + 104976 * s := by
      rw [T_even (by omega)]; omega
    have h6 : T (92572 + 104976 * s) = 46286 + 52488 * s := by
      rw [T_even (by omega)]; omega
    have h7 : T (46286 + 52488 * s) = 23143 + 26244 * s := by
      rw [T_even (by omega)]; omega
    have h8 : T (23143 + 26244 * s) = 34715 + 39366 * s := by
      rw [T_odd (by omega)]; omega
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8]
    rfl

end CollatzConjecture.SelectorThreeMergers
