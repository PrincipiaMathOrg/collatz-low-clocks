/-!
Clock-26 k=21 mod 32 meeting cylinders (n-ab26b37c67,
think-a694e6620695).

Standalone, no imports. `T` is the shortcut Collatz map.
For k = 21 + 32*t, B = 3034 + 4608*t, the earliest affine
meeting cylinders are at clock 26: t = r + 131072*s for
r in {2774, 17366, 19801, 71365}, where both arms meet:
T^26 B = T^26 (9*B - 1) = 14348907*s + beta_r, with odd-step
counts 13 (lower) and 11 (upper). Density 1/32768 within the
k=21 mod 32 class.

Plain significance: verification/formalization of exact
classification data, not a new mechanism. Slicing only: whether
any S member lies in these cylinders is unknown, no callback
discharged, StepOnS not proved. The catalogue Q/StepOnS link
is an explicit hypothesis (`q_of_catalogue`).
-/

namespace K21Clock26Cylinders

def T (x : Nat) : Nat := if x % 2 = 0 then x / 2 else (3 * x + 1) / 2

def iter : Nat -> Nat -> Nat
  | 0, x => x
  | n + 1, x => iter n (T x)

def oddCount : Nat -> Nat -> Nat
  | 0, _ => 0
  | n + 1, x => (if x % 2 = 0 then 0 else 1) + oddCount n (T x)

theorem iter_succ (n x : Nat) : iter (n + 1) x = iter n (T x) := rfl

theorem oddCount_zero (x : Nat) : oddCount 0 x = 0 := rfl

theorem oddCount_succ (n x : Nat) :
    oddCount (n + 1) x = (if x % 2 = 0 then 0 else 1) + oddCount n (T x) := rfl

theorem T_even_affine (a' b' s : Nat) :
    T (2 * b' + (2 * a') * s) = b' + a' * s := by
  unfold T
  rw [Nat.mul_assoc, ite_eq_left (by omega)]
  have e : 2 * b' + 2 * (a' * s) = 2 * (b' + a' * s) := by omega
  rw [e, Nat.mul_div_cancel_left _ (by decide)]

theorem T_odd_affine (a' b' s : Nat) :
    T (2 * b' + 1 + (2 * a') * s) = (3 * b' + 2) + (3 * a') * s := by
  unfold T
  rw [Nat.mul_assoc, ite_eq_right (by omega)]
  have e : 3 * (2 * b' + 1 + 2 * (a' * s)) + 1
      = 2 * ((3 * b' + 2) + (3 * a') * s) := by
    rw [Nat.mul_assoc 3 a' s]; omega
  rw [e, Nat.mul_div_cancel_left _ (by decide)]

theorem parity_even_affine (a' b' s : Nat) :
    (2 * b' + (2 * a') * s) % 2 = 0 := by
  rw [Nat.mul_assoc]; omega

theorem parity_odd_affine (a' b' s : Nat) :
    (2 * b' + 1 + (2 * a') * s) % 2 ≠ 0 := by
  rw [Nat.mul_assoc]; omega


/-- r = 2774: B = 12785626 + 603979776*s, beta = 303752. -/
theorem cyl2774_lower (s : Nat) : iter 26 (12785626 + 603979776 * s) = 303752 + 14348907 * s := by
  have h0 : T (12785626 + 603979776 * s) = 6392813 + 301989888 * s := T_even_affine 301989888 6392813 s
  have h1 : T (6392813 + 301989888 * s) = 9589220 + 452984832 * s := T_odd_affine 150994944 3196406 s
  have h2 : T (9589220 + 452984832 * s) = 4794610 + 226492416 * s := T_even_affine 226492416 4794610 s
  have h3 : T (4794610 + 226492416 * s) = 2397305 + 113246208 * s := T_even_affine 113246208 2397305 s
  have h4 : T (2397305 + 113246208 * s) = 3595958 + 169869312 * s := T_odd_affine 56623104 1198652 s
  have h5 : T (3595958 + 169869312 * s) = 1797979 + 84934656 * s := T_even_affine 84934656 1797979 s
  have h6 : T (1797979 + 84934656 * s) = 2696969 + 127401984 * s := T_odd_affine 42467328 898989 s
  have h7 : T (2696969 + 127401984 * s) = 4045454 + 191102976 * s := T_odd_affine 63700992 1348484 s
  have h8 : T (4045454 + 191102976 * s) = 2022727 + 95551488 * s := T_even_affine 95551488 2022727 s
  have h9 : T (2022727 + 95551488 * s) = 3034091 + 143327232 * s := T_odd_affine 47775744 1011363 s
  have h10 : T (3034091 + 143327232 * s) = 4551137 + 214990848 * s := T_odd_affine 71663616 1517045 s
  have h11 : T (4551137 + 214990848 * s) = 6826706 + 322486272 * s := T_odd_affine 107495424 2275568 s
  have h12 : T (6826706 + 322486272 * s) = 3413353 + 161243136 * s := T_even_affine 161243136 3413353 s
  have h13 : T (3413353 + 161243136 * s) = 5120030 + 241864704 * s := T_odd_affine 80621568 1706676 s
  have h14 : T (5120030 + 241864704 * s) = 2560015 + 120932352 * s := T_even_affine 120932352 2560015 s
  have h15 : T (2560015 + 120932352 * s) = 3840023 + 181398528 * s := T_odd_affine 60466176 1280007 s
  have h16 : T (3840023 + 181398528 * s) = 5760035 + 272097792 * s := T_odd_affine 90699264 1920011 s
  have h17 : T (5760035 + 272097792 * s) = 8640053 + 408146688 * s := T_odd_affine 136048896 2880017 s
  have h18 : T (8640053 + 408146688 * s) = 12960080 + 612220032 * s := T_odd_affine 204073344 4320026 s
  have h19 : T (12960080 + 612220032 * s) = 6480040 + 306110016 * s := T_even_affine 306110016 6480040 s
  have h20 : T (6480040 + 306110016 * s) = 3240020 + 153055008 * s := T_even_affine 153055008 3240020 s
  have h21 : T (3240020 + 153055008 * s) = 1620010 + 76527504 * s := T_even_affine 76527504 1620010 s
  have h22 : T (1620010 + 76527504 * s) = 810005 + 38263752 * s := T_even_affine 38263752 810005 s
  have h23 : T (810005 + 38263752 * s) = 1215008 + 57395628 * s := T_odd_affine 19131876 405002 s
  have h24 : T (1215008 + 57395628 * s) = 607504 + 28697814 * s := T_even_affine 28697814 607504 s
  have h25 : T (607504 + 28697814 * s) = 303752 + 14348907 * s := T_even_affine 14348907 303752 s
  rw [iter_succ, h0, iter_succ, h1, iter_succ, h2, iter_succ, h3, iter_succ, h4, iter_succ, h5, iter_succ, h6, iter_succ, h7, iter_succ, h8, iter_succ, h9, iter_succ, h10, iter_succ, h11, iter_succ, h12, iter_succ, h13, iter_succ, h14, iter_succ, h15, iter_succ, h16, iter_succ, h17, iter_succ, h18, iter_succ, h19, iter_succ, h20, iter_succ, h21, iter_succ, h22, iter_succ, h23, iter_succ, h24, iter_succ, h25]
  rfl
theorem cyl2774_odd_lower (s : Nat) : oddCount 26 (12785626 + 603979776 * s) = 13 := by
  have h0 : T (12785626 + 603979776 * s) = 6392813 + 301989888 * s := T_even_affine 301989888 6392813 s
  have h1 : T (6392813 + 301989888 * s) = 9589220 + 452984832 * s := T_odd_affine 150994944 3196406 s
  have h2 : T (9589220 + 452984832 * s) = 4794610 + 226492416 * s := T_even_affine 226492416 4794610 s
  have h3 : T (4794610 + 226492416 * s) = 2397305 + 113246208 * s := T_even_affine 113246208 2397305 s
  have h4 : T (2397305 + 113246208 * s) = 3595958 + 169869312 * s := T_odd_affine 56623104 1198652 s
  have h5 : T (3595958 + 169869312 * s) = 1797979 + 84934656 * s := T_even_affine 84934656 1797979 s
  have h6 : T (1797979 + 84934656 * s) = 2696969 + 127401984 * s := T_odd_affine 42467328 898989 s
  have h7 : T (2696969 + 127401984 * s) = 4045454 + 191102976 * s := T_odd_affine 63700992 1348484 s
  have h8 : T (4045454 + 191102976 * s) = 2022727 + 95551488 * s := T_even_affine 95551488 2022727 s
  have h9 : T (2022727 + 95551488 * s) = 3034091 + 143327232 * s := T_odd_affine 47775744 1011363 s
  have h10 : T (3034091 + 143327232 * s) = 4551137 + 214990848 * s := T_odd_affine 71663616 1517045 s
  have h11 : T (4551137 + 214990848 * s) = 6826706 + 322486272 * s := T_odd_affine 107495424 2275568 s
  have h12 : T (6826706 + 322486272 * s) = 3413353 + 161243136 * s := T_even_affine 161243136 3413353 s
  have h13 : T (3413353 + 161243136 * s) = 5120030 + 241864704 * s := T_odd_affine 80621568 1706676 s
  have h14 : T (5120030 + 241864704 * s) = 2560015 + 120932352 * s := T_even_affine 120932352 2560015 s
  have h15 : T (2560015 + 120932352 * s) = 3840023 + 181398528 * s := T_odd_affine 60466176 1280007 s
  have h16 : T (3840023 + 181398528 * s) = 5760035 + 272097792 * s := T_odd_affine 90699264 1920011 s
  have h17 : T (5760035 + 272097792 * s) = 8640053 + 408146688 * s := T_odd_affine 136048896 2880017 s
  have h18 : T (8640053 + 408146688 * s) = 12960080 + 612220032 * s := T_odd_affine 204073344 4320026 s
  have h19 : T (12960080 + 612220032 * s) = 6480040 + 306110016 * s := T_even_affine 306110016 6480040 s
  have h20 : T (6480040 + 306110016 * s) = 3240020 + 153055008 * s := T_even_affine 153055008 3240020 s
  have h21 : T (3240020 + 153055008 * s) = 1620010 + 76527504 * s := T_even_affine 76527504 1620010 s
  have h22 : T (1620010 + 76527504 * s) = 810005 + 38263752 * s := T_even_affine 38263752 810005 s
  have h23 : T (810005 + 38263752 * s) = 1215008 + 57395628 * s := T_odd_affine 19131876 405002 s
  have h24 : T (1215008 + 57395628 * s) = 607504 + 28697814 * s := T_even_affine 28697814 607504 s
  have h25 : T (607504 + 28697814 * s) = 303752 + 14348907 * s := T_even_affine 14348907 303752 s
  rw [oddCount_succ, ite_eq_left (parity_even_affine 301989888 6392813 s), h0]
  rw [oddCount_succ, ite_eq_right (parity_odd_affine 150994944 3196406 s), h1]
  rw [oddCount_succ, ite_eq_left (parity_even_affine 226492416 4794610 s), h2]
  rw [oddCount_succ, ite_eq_left (parity_even_affine 113246208 2397305 s), h3]
  rw [oddCount_succ, ite_eq_right (parity_odd_affine 56623104 1198652 s), h4]
  rw [oddCount_succ, ite_eq_left (parity_even_affine 84934656 1797979 s), h5]
  rw [oddCount_succ, ite_eq_right (parity_odd_affine 42467328 898989 s), h6]
  rw [oddCount_succ, ite_eq_right (parity_odd_affine 63700992 1348484 s), h7]
  rw [oddCount_succ, ite_eq_left (parity_even_affine 95551488 2022727 s), h8]
  rw [oddCount_succ, ite_eq_right (parity_odd_affine 47775744 1011363 s), h9]
  rw [oddCount_succ, ite_eq_right (parity_odd_affine 71663616 1517045 s), h10]
  rw [oddCount_succ, ite_eq_right (parity_odd_affine 107495424 2275568 s), h11]
  rw [oddCount_succ, ite_eq_left (parity_even_affine 161243136 3413353 s), h12]
  rw [oddCount_succ, ite_eq_right (parity_odd_affine 80621568 1706676 s), h13]
  rw [oddCount_succ, ite_eq_left (parity_even_affine 120932352 2560015 s), h14]
  rw [oddCount_succ, ite_eq_right (parity_odd_affine 60466176 1280007 s), h15]
  rw [oddCount_succ, ite_eq_right (parity_odd_affine 90699264 1920011 s), h16]
  rw [oddCount_succ, ite_eq_right (parity_odd_affine 136048896 2880017 s), h17]
  rw [oddCount_succ, ite_eq_right (parity_odd_affine 204073344 4320026 s), h18]
  rw [oddCount_succ, ite_eq_left (parity_even_affine 306110016 6480040 s), h19]
  rw [oddCount_succ, ite_eq_left (parity_even_affine 153055008 3240020 s), h20]
  rw [oddCount_succ, ite_eq_left (parity_even_affine 76527504 1620010 s), h21]
  rw [oddCount_succ, ite_eq_left (parity_even_affine 38263752 810005 s), h22]
  rw [oddCount_succ, ite_eq_right (parity_odd_affine 19131876 405002 s), h23]
  rw [oddCount_succ, ite_eq_left (parity_even_affine 28697814 607504 s), h24]
  rw [oddCount_succ, ite_eq_left (parity_even_affine 14348907 303752 s), h25]
  rw [oddCount_zero]
theorem cyl2774_upper (s : Nat) : iter 26 (115070633 + 5435817984 * s) = 303752 + 14348907 * s := by
  have h0 : T (115070633 + 5435817984 * s) = 172605950 + 8153726976 * s := T_odd_affine 2717908992 57535316 s
  have h1 : T (172605950 + 8153726976 * s) = 86302975 + 4076863488 * s := T_even_affine 4076863488 86302975 s
  have h2 : T (86302975 + 4076863488 * s) = 129454463 + 6115295232 * s := T_odd_affine 2038431744 43151487 s
  have h3 : T (129454463 + 6115295232 * s) = 194181695 + 9172942848 * s := T_odd_affine 3057647616 64727231 s
  have h4 : T (194181695 + 9172942848 * s) = 291272543 + 13759414272 * s := T_odd_affine 4586471424 97090847 s
  have h5 : T (291272543 + 13759414272 * s) = 436908815 + 20639121408 * s := T_odd_affine 6879707136 145636271 s
  have h6 : T (436908815 + 20639121408 * s) = 655363223 + 30958682112 * s := T_odd_affine 10319560704 218454407 s
  have h7 : T (655363223 + 30958682112 * s) = 983044835 + 46438023168 * s := T_odd_affine 15479341056 327681611 s
  have h8 : T (983044835 + 46438023168 * s) = 1474567253 + 69657034752 * s := T_odd_affine 23219011584 491522417 s
  have h9 : T (1474567253 + 69657034752 * s) = 2211850880 + 104485552128 * s := T_odd_affine 34828517376 737283626 s
  have h10 : T (2211850880 + 104485552128 * s) = 1105925440 + 52242776064 * s := T_even_affine 52242776064 1105925440 s
  have h11 : T (1105925440 + 52242776064 * s) = 552962720 + 26121388032 * s := T_even_affine 26121388032 552962720 s
  have h12 : T (552962720 + 26121388032 * s) = 276481360 + 13060694016 * s := T_even_affine 13060694016 276481360 s
  have h13 : T (276481360 + 13060694016 * s) = 138240680 + 6530347008 * s := T_even_affine 6530347008 138240680 s
  have h14 : T (138240680 + 6530347008 * s) = 69120340 + 3265173504 * s := T_even_affine 3265173504 69120340 s
  have h15 : T (69120340 + 3265173504 * s) = 34560170 + 1632586752 * s := T_even_affine 1632586752 34560170 s
  have h16 : T (34560170 + 1632586752 * s) = 17280085 + 816293376 * s := T_even_affine 816293376 17280085 s
  have h17 : T (17280085 + 816293376 * s) = 25920128 + 1224440064 * s := T_odd_affine 408146688 8640042 s
  have h18 : T (25920128 + 1224440064 * s) = 12960064 + 612220032 * s := T_even_affine 612220032 12960064 s
  have h19 : T (12960064 + 612220032 * s) = 6480032 + 306110016 * s := T_even_affine 306110016 6480032 s
  have h20 : T (6480032 + 306110016 * s) = 3240016 + 153055008 * s := T_even_affine 153055008 3240016 s
  have h21 : T (3240016 + 153055008 * s) = 1620008 + 76527504 * s := T_even_affine 76527504 1620008 s
  have h22 : T (1620008 + 76527504 * s) = 810004 + 38263752 * s := T_even_affine 38263752 810004 s
  have h23 : T (810004 + 38263752 * s) = 405002 + 19131876 * s := T_even_affine 19131876 405002 s
  have h24 : T (405002 + 19131876 * s) = 202501 + 9565938 * s := T_even_affine 9565938 202501 s
  have h25 : T (202501 + 9565938 * s) = 303752 + 14348907 * s := T_odd_affine 4782969 101250 s
  rw [iter_succ, h0, iter_succ, h1, iter_succ, h2, iter_succ, h3, iter_succ, h4, iter_succ, h5, iter_succ, h6, iter_succ, h7, iter_succ, h8, iter_succ, h9, iter_succ, h10, iter_succ, h11, iter_succ, h12, iter_succ, h13, iter_succ, h14, iter_succ, h15, iter_succ, h16, iter_succ, h17, iter_succ, h18, iter_succ, h19, iter_succ, h20, iter_succ, h21, iter_succ, h22, iter_succ, h23, iter_succ, h24, iter_succ, h25]
  rfl
theorem cyl2774_odd_upper (s : Nat) : oddCount 26 (115070633 + 5435817984 * s) = 11 := by
  have h0 : T (115070633 + 5435817984 * s) = 172605950 + 8153726976 * s := T_odd_affine 2717908992 57535316 s
  have h1 : T (172605950 + 8153726976 * s) = 86302975 + 4076863488 * s := T_even_affine 4076863488 86302975 s
  have h2 : T (86302975 + 4076863488 * s) = 129454463 + 6115295232 * s := T_odd_affine 2038431744 43151487 s
  have h3 : T (129454463 + 6115295232 * s) = 194181695 + 9172942848 * s := T_odd_affine 3057647616 64727231 s
  have h4 : T (194181695 + 9172942848 * s) = 291272543 + 13759414272 * s := T_odd_affine 4586471424 97090847 s
  have h5 : T (291272543 + 13759414272 * s) = 436908815 + 20639121408 * s := T_odd_affine 6879707136 145636271 s
  have h6 : T (436908815 + 20639121408 * s) = 655363223 + 30958682112 * s := T_odd_affine 10319560704 218454407 s
  have h7 : T (655363223 + 30958682112 * s) = 983044835 + 46438023168 * s := T_odd_affine 15479341056 327681611 s
  have h8 : T (983044835 + 46438023168 * s) = 1474567253 + 69657034752 * s := T_odd_affine 23219011584 491522417 s
  have h9 : T (1474567253 + 69657034752 * s) = 2211850880 + 104485552128 * s := T_odd_affine 34828517376 737283626 s
  have h10 : T (2211850880 + 104485552128 * s) = 1105925440 + 52242776064 * s := T_even_affine 52242776064 1105925440 s
  have h11 : T (1105925440 + 52242776064 * s) = 552962720 + 26121388032 * s := T_even_affine 26121388032 552962720 s
  have h12 : T (552962720 + 26121388032 * s) = 276481360 + 13060694016 * s := T_even_affine 13060694016 276481360 s
  have h13 : T (276481360 + 13060694016 * s) = 138240680 + 6530347008 * s := T_even_affine 6530347008 138240680 s
  have h14 : T (138240680 + 6530347008 * s) = 69120340 + 3265173504 * s := T_even_affine 3265173504 69120340 s
  have h15 : T (69120340 + 3265173504 * s) = 34560170 + 1632586752 * s := T_even_affine 1632586752 34560170 s
  have h16 : T (34560170 + 1632586752 * s) = 17280085 + 816293376 * s := T_even_affine 816293376 17280085 s
  have h17 : T (17280085 + 816293376 * s) = 25920128 + 1224440064 * s := T_odd_affine 408146688 8640042 s
  have h18 : T (25920128 + 1224440064 * s) = 12960064 + 612220032 * s := T_even_affine 612220032 12960064 s
  have h19 : T (12960064 + 612220032 * s) = 6480032 + 306110016 * s := T_even_affine 306110016 6480032 s
  have h20 : T (6480032 + 306110016 * s) = 3240016 + 153055008 * s := T_even_affine 153055008 3240016 s
  have h21 : T (3240016 + 153055008 * s) = 1620008 + 76527504 * s := T_even_affine 76527504 1620008 s
  have h22 : T (1620008 + 76527504 * s) = 810004 + 38263752 * s := T_even_affine 38263752 810004 s
  have h23 : T (810004 + 38263752 * s) = 405002 + 19131876 * s := T_even_affine 19131876 405002 s
  have h24 : T (405002 + 19131876 * s) = 202501 + 9565938 * s := T_even_affine 9565938 202501 s
  have h25 : T (202501 + 9565938 * s) = 303752 + 14348907 * s := T_odd_affine 4782969 101250 s
  rw [oddCount_succ, ite_eq_right (parity_odd_affine 2717908992 57535316 s), h0]
  rw [oddCount_succ, ite_eq_left (parity_even_affine 4076863488 86302975 s), h1]
  rw [oddCount_succ, ite_eq_right (parity_odd_affine 2038431744 43151487 s), h2]
  rw [oddCount_succ, ite_eq_right (parity_odd_affine 3057647616 64727231 s), h3]
  rw [oddCount_succ, ite_eq_right (parity_odd_affine 4586471424 97090847 s), h4]
  rw [oddCount_succ, ite_eq_right (parity_odd_affine 6879707136 145636271 s), h5]
  rw [oddCount_succ, ite_eq_right (parity_odd_affine 10319560704 218454407 s), h6]
  rw [oddCount_succ, ite_eq_right (parity_odd_affine 15479341056 327681611 s), h7]
  rw [oddCount_succ, ite_eq_right (parity_odd_affine 23219011584 491522417 s), h8]
  rw [oddCount_succ, ite_eq_right (parity_odd_affine 34828517376 737283626 s), h9]
  rw [oddCount_succ, ite_eq_left (parity_even_affine 52242776064 1105925440 s), h10]
  rw [oddCount_succ, ite_eq_left (parity_even_affine 26121388032 552962720 s), h11]
  rw [oddCount_succ, ite_eq_left (parity_even_affine 13060694016 276481360 s), h12]
  rw [oddCount_succ, ite_eq_left (parity_even_affine 6530347008 138240680 s), h13]
  rw [oddCount_succ, ite_eq_left (parity_even_affine 3265173504 69120340 s), h14]
  rw [oddCount_succ, ite_eq_left (parity_even_affine 1632586752 34560170 s), h15]
  rw [oddCount_succ, ite_eq_left (parity_even_affine 816293376 17280085 s), h16]
  rw [oddCount_succ, ite_eq_right (parity_odd_affine 408146688 8640042 s), h17]
  rw [oddCount_succ, ite_eq_left (parity_even_affine 612220032 12960064 s), h18]
  rw [oddCount_succ, ite_eq_left (parity_even_affine 306110016 6480032 s), h19]
  rw [oddCount_succ, ite_eq_left (parity_even_affine 153055008 3240016 s), h20]
  rw [oddCount_succ, ite_eq_left (parity_even_affine 76527504 1620008 s), h21]
  rw [oddCount_succ, ite_eq_left (parity_even_affine 38263752 810004 s), h22]
  rw [oddCount_succ, ite_eq_left (parity_even_affine 19131876 405002 s), h23]
  rw [oddCount_succ, ite_eq_left (parity_even_affine 9565938 202501 s), h24]
  rw [oddCount_succ, ite_eq_right (parity_odd_affine 4782969 101250 s), h25]
  rw [oddCount_zero]
theorem cyl2774_meet (s : Nat) :
    iter 26 (12785626 + 603979776 * s) = iter 26 (9 * (12785626 + 603979776 * s) - 1) := by
  rw [cyl2774_lower s]
  have h : 9 * (12785626 + 603979776 * s) - 1 = 115070633 + 5435817984 * s := by omega
  rw [h, cyl2774_upper s]

/-- r = 17366: B = 80025562 + 603979776*s, beta = 1901189. -/
theorem cyl17366_lower (s : Nat) : iter 26 (80025562 + 603979776 * s) = 1901189 + 14348907 * s := by
  have h0 : T (80025562 + 603979776 * s) = 40012781 + 301989888 * s := T_even_affine 301989888 40012781 s
  have h1 : T (40012781 + 301989888 * s) = 60019172 + 452984832 * s := T_odd_affine 150994944 20006390 s
  have h2 : T (60019172 + 452984832 * s) = 30009586 + 226492416 * s := T_even_affine 226492416 30009586 s
  have h3 : T (30009586 + 226492416 * s) = 15004793 + 113246208 * s := T_even_affine 113246208 15004793 s
  have h4 : T (15004793 + 113246208 * s) = 22507190 + 169869312 * s := T_odd_affine 56623104 7502396 s
  have h5 : T (22507190 + 169869312 * s) = 11253595 + 84934656 * s := T_even_affine 84934656 11253595 s
  have h6 : T (11253595 + 84934656 * s) = 16880393 + 127401984 * s := T_odd_affine 42467328 5626797 s
  have h7 : T (16880393 + 127401984 * s) = 25320590 + 191102976 * s := T_odd_affine 63700992 8440196 s
  have h8 : T (25320590 + 191102976 * s) = 12660295 + 95551488 * s := T_even_affine 95551488 12660295 s
  have h9 : T (12660295 + 95551488 * s) = 18990443 + 143327232 * s := T_odd_affine 47775744 6330147 s
  have h10 : T (18990443 + 143327232 * s) = 28485665 + 214990848 * s := T_odd_affine 71663616 9495221 s
  have h11 : T (28485665 + 214990848 * s) = 42728498 + 322486272 * s := T_odd_affine 107495424 14242832 s
  have h12 : T (42728498 + 322486272 * s) = 21364249 + 161243136 * s := T_even_affine 161243136 21364249 s
  have h13 : T (21364249 + 161243136 * s) = 32046374 + 241864704 * s := T_odd_affine 80621568 10682124 s
  have h14 : T (32046374 + 241864704 * s) = 16023187 + 120932352 * s := T_even_affine 120932352 16023187 s
  have h15 : T (16023187 + 120932352 * s) = 24034781 + 181398528 * s := T_odd_affine 60466176 8011593 s
  have h16 : T (24034781 + 181398528 * s) = 36052172 + 272097792 * s := T_odd_affine 90699264 12017390 s
  have h17 : T (36052172 + 272097792 * s) = 18026086 + 136048896 * s := T_even_affine 136048896 18026086 s
  have h18 : T (18026086 + 136048896 * s) = 9013043 + 68024448 * s := T_even_affine 68024448 9013043 s
  have h19 : T (9013043 + 68024448 * s) = 13519565 + 102036672 * s := T_odd_affine 34012224 4506521 s
  have h20 : T (13519565 + 102036672 * s) = 20279348 + 153055008 * s := T_odd_affine 51018336 6759782 s
  have h21 : T (20279348 + 153055008 * s) = 10139674 + 76527504 * s := T_even_affine 76527504 10139674 s
  have h22 : T (10139674 + 76527504 * s) = 5069837 + 38263752 * s := T_even_affine 38263752 5069837 s
  have h23 : T (5069837 + 38263752 * s) = 7604756 + 57395628 * s := T_odd_affine 19131876 2534918 s
  have h24 : T (7604756 + 57395628 * s) = 3802378 + 28697814 * s := T_even_affine 28697814 3802378 s
  have h25 : T (3802378 + 28697814 * s) = 1901189 + 14348907 * s := T_even_affine 14348907 1901189 s
  rw [iter_succ, h0, iter_succ, h1, iter_succ, h2, iter_succ, h3, iter_succ, h4, iter_succ, h5, iter_succ, h6, iter_succ, h7, iter_succ, h8, iter_succ, h9, iter_succ, h10, iter_succ, h11, iter_succ, h12, iter_succ, h13, iter_succ, h14, iter_succ, h15, iter_succ, h16, iter_succ, h17, iter_succ, h18, iter_succ, h19, iter_succ, h20, iter_succ, h21, iter_succ, h22, iter_succ, h23, iter_succ, h24, iter_succ, h25]
  rfl
theorem cyl17366_odd_lower (s : Nat) : oddCount 26 (80025562 + 603979776 * s) = 13 := by
  have h0 : T (80025562 + 603979776 * s) = 40012781 + 301989888 * s := T_even_affine 301989888 40012781 s
  have h1 : T (40012781 + 301989888 * s) = 60019172 + 452984832 * s := T_odd_affine 150994944 20006390 s
  have h2 : T (60019172 + 452984832 * s) = 30009586 + 226492416 * s := T_even_affine 226492416 30009586 s
  have h3 : T (30009586 + 226492416 * s) = 15004793 + 113246208 * s := T_even_affine 113246208 15004793 s
  have h4 : T (15004793 + 113246208 * s) = 22507190 + 169869312 * s := T_odd_affine 56623104 7502396 s
  have h5 : T (22507190 + 169869312 * s) = 11253595 + 84934656 * s := T_even_affine 84934656 11253595 s
  have h6 : T (11253595 + 84934656 * s) = 16880393 + 127401984 * s := T_odd_affine 42467328 5626797 s
  have h7 : T (16880393 + 127401984 * s) = 25320590 + 191102976 * s := T_odd_affine 63700992 8440196 s
  have h8 : T (25320590 + 191102976 * s) = 12660295 + 95551488 * s := T_even_affine 95551488 12660295 s
  have h9 : T (12660295 + 95551488 * s) = 18990443 + 143327232 * s := T_odd_affine 47775744 6330147 s
  have h10 : T (18990443 + 143327232 * s) = 28485665 + 214990848 * s := T_odd_affine 71663616 9495221 s
  have h11 : T (28485665 + 214990848 * s) = 42728498 + 322486272 * s := T_odd_affine 107495424 14242832 s
  have h12 : T (42728498 + 322486272 * s) = 21364249 + 161243136 * s := T_even_affine 161243136 21364249 s
  have h13 : T (21364249 + 161243136 * s) = 32046374 + 241864704 * s := T_odd_affine 80621568 10682124 s
  have h14 : T (32046374 + 241864704 * s) = 16023187 + 120932352 * s := T_even_affine 120932352 16023187 s
  have h15 : T (16023187 + 120932352 * s) = 24034781 + 181398528 * s := T_odd_affine 60466176 8011593 s
  have h16 : T (24034781 + 181398528 * s) = 36052172 + 272097792 * s := T_odd_affine 90699264 12017390 s
  have h17 : T (36052172 + 272097792 * s) = 18026086 + 136048896 * s := T_even_affine 136048896 18026086 s
  have h18 : T (18026086 + 136048896 * s) = 9013043 + 68024448 * s := T_even_affine 68024448 9013043 s
  have h19 : T (9013043 + 68024448 * s) = 13519565 + 102036672 * s := T_odd_affine 34012224 4506521 s
  have h20 : T (13519565 + 102036672 * s) = 20279348 + 153055008 * s := T_odd_affine 51018336 6759782 s
  have h21 : T (20279348 + 153055008 * s) = 10139674 + 76527504 * s := T_even_affine 76527504 10139674 s
  have h22 : T (10139674 + 76527504 * s) = 5069837 + 38263752 * s := T_even_affine 38263752 5069837 s
  have h23 : T (5069837 + 38263752 * s) = 7604756 + 57395628 * s := T_odd_affine 19131876 2534918 s
  have h24 : T (7604756 + 57395628 * s) = 3802378 + 28697814 * s := T_even_affine 28697814 3802378 s
  have h25 : T (3802378 + 28697814 * s) = 1901189 + 14348907 * s := T_even_affine 14348907 1901189 s
  rw [oddCount_succ, ite_eq_left (parity_even_affine 301989888 40012781 s), h0]
  rw [oddCount_succ, ite_eq_right (parity_odd_affine 150994944 20006390 s), h1]
  rw [oddCount_succ, ite_eq_left (parity_even_affine 226492416 30009586 s), h2]
  rw [oddCount_succ, ite_eq_left (parity_even_affine 113246208 15004793 s), h3]
  rw [oddCount_succ, ite_eq_right (parity_odd_affine 56623104 7502396 s), h4]
  rw [oddCount_succ, ite_eq_left (parity_even_affine 84934656 11253595 s), h5]
  rw [oddCount_succ, ite_eq_right (parity_odd_affine 42467328 5626797 s), h6]
  rw [oddCount_succ, ite_eq_right (parity_odd_affine 63700992 8440196 s), h7]
  rw [oddCount_succ, ite_eq_left (parity_even_affine 95551488 12660295 s), h8]
  rw [oddCount_succ, ite_eq_right (parity_odd_affine 47775744 6330147 s), h9]
  rw [oddCount_succ, ite_eq_right (parity_odd_affine 71663616 9495221 s), h10]
  rw [oddCount_succ, ite_eq_right (parity_odd_affine 107495424 14242832 s), h11]
  rw [oddCount_succ, ite_eq_left (parity_even_affine 161243136 21364249 s), h12]
  rw [oddCount_succ, ite_eq_right (parity_odd_affine 80621568 10682124 s), h13]
  rw [oddCount_succ, ite_eq_left (parity_even_affine 120932352 16023187 s), h14]
  rw [oddCount_succ, ite_eq_right (parity_odd_affine 60466176 8011593 s), h15]
  rw [oddCount_succ, ite_eq_right (parity_odd_affine 90699264 12017390 s), h16]
  rw [oddCount_succ, ite_eq_left (parity_even_affine 136048896 18026086 s), h17]
  rw [oddCount_succ, ite_eq_left (parity_even_affine 68024448 9013043 s), h18]
  rw [oddCount_succ, ite_eq_right (parity_odd_affine 34012224 4506521 s), h19]
  rw [oddCount_succ, ite_eq_right (parity_odd_affine 51018336 6759782 s), h20]
  rw [oddCount_succ, ite_eq_left (parity_even_affine 76527504 10139674 s), h21]
  rw [oddCount_succ, ite_eq_left (parity_even_affine 38263752 5069837 s), h22]
  rw [oddCount_succ, ite_eq_right (parity_odd_affine 19131876 2534918 s), h23]
  rw [oddCount_succ, ite_eq_left (parity_even_affine 28697814 3802378 s), h24]
  rw [oddCount_succ, ite_eq_left (parity_even_affine 14348907 1901189 s), h25]
  rw [oddCount_zero]
theorem cyl17366_upper (s : Nat) : iter 26 (720230057 + 5435817984 * s) = 1901189 + 14348907 * s := by
  have h0 : T (720230057 + 5435817984 * s) = 1080345086 + 8153726976 * s := T_odd_affine 2717908992 360115028 s
  have h1 : T (1080345086 + 8153726976 * s) = 540172543 + 4076863488 * s := T_even_affine 4076863488 540172543 s
  have h2 : T (540172543 + 4076863488 * s) = 810258815 + 6115295232 * s := T_odd_affine 2038431744 270086271 s
  have h3 : T (810258815 + 6115295232 * s) = 1215388223 + 9172942848 * s := T_odd_affine 3057647616 405129407 s
  have h4 : T (1215388223 + 9172942848 * s) = 1823082335 + 13759414272 * s := T_odd_affine 4586471424 607694111 s
  have h5 : T (1823082335 + 13759414272 * s) = 2734623503 + 20639121408 * s := T_odd_affine 6879707136 911541167 s
  have h6 : T (2734623503 + 20639121408 * s) = 4101935255 + 30958682112 * s := T_odd_affine 10319560704 1367311751 s
  have h7 : T (4101935255 + 30958682112 * s) = 6152902883 + 46438023168 * s := T_odd_affine 15479341056 2050967627 s
  have h8 : T (6152902883 + 46438023168 * s) = 9229354325 + 69657034752 * s := T_odd_affine 23219011584 3076451441 s
  have h9 : T (9229354325 + 69657034752 * s) = 13844031488 + 104485552128 * s := T_odd_affine 34828517376 4614677162 s
  have h10 : T (13844031488 + 104485552128 * s) = 6922015744 + 52242776064 * s := T_even_affine 52242776064 6922015744 s
  have h11 : T (6922015744 + 52242776064 * s) = 3461007872 + 26121388032 * s := T_even_affine 26121388032 3461007872 s
  have h12 : T (3461007872 + 26121388032 * s) = 1730503936 + 13060694016 * s := T_even_affine 13060694016 1730503936 s
  have h13 : T (1730503936 + 13060694016 * s) = 865251968 + 6530347008 * s := T_even_affine 6530347008 865251968 s
  have h14 : T (865251968 + 6530347008 * s) = 432625984 + 3265173504 * s := T_even_affine 3265173504 432625984 s
  have h15 : T (432625984 + 3265173504 * s) = 216312992 + 1632586752 * s := T_even_affine 1632586752 216312992 s
  have h16 : T (216312992 + 1632586752 * s) = 108156496 + 816293376 * s := T_even_affine 816293376 108156496 s
  have h17 : T (108156496 + 816293376 * s) = 54078248 + 408146688 * s := T_even_affine 408146688 54078248 s
  have h18 : T (54078248 + 408146688 * s) = 27039124 + 204073344 * s := T_even_affine 204073344 27039124 s
  have h19 : T (27039124 + 204073344 * s) = 13519562 + 102036672 * s := T_even_affine 102036672 13519562 s
  have h20 : T (13519562 + 102036672 * s) = 6759781 + 51018336 * s := T_even_affine 51018336 6759781 s
  have h21 : T (6759781 + 51018336 * s) = 10139672 + 76527504 * s := T_odd_affine 25509168 3379890 s
  have h22 : T (10139672 + 76527504 * s) = 5069836 + 38263752 * s := T_even_affine 38263752 5069836 s
  have h23 : T (5069836 + 38263752 * s) = 2534918 + 19131876 * s := T_even_affine 19131876 2534918 s
  have h24 : T (2534918 + 19131876 * s) = 1267459 + 9565938 * s := T_even_affine 9565938 1267459 s
  have h25 : T (1267459 + 9565938 * s) = 1901189 + 14348907 * s := T_odd_affine 4782969 633729 s
  rw [iter_succ, h0, iter_succ, h1, iter_succ, h2, iter_succ, h3, iter_succ, h4, iter_succ, h5, iter_succ, h6, iter_succ, h7, iter_succ, h8, iter_succ, h9, iter_succ, h10, iter_succ, h11, iter_succ, h12, iter_succ, h13, iter_succ, h14, iter_succ, h15, iter_succ, h16, iter_succ, h17, iter_succ, h18, iter_succ, h19, iter_succ, h20, iter_succ, h21, iter_succ, h22, iter_succ, h23, iter_succ, h24, iter_succ, h25]
  rfl
theorem cyl17366_odd_upper (s : Nat) : oddCount 26 (720230057 + 5435817984 * s) = 11 := by
  have h0 : T (720230057 + 5435817984 * s) = 1080345086 + 8153726976 * s := T_odd_affine 2717908992 360115028 s
  have h1 : T (1080345086 + 8153726976 * s) = 540172543 + 4076863488 * s := T_even_affine 4076863488 540172543 s
  have h2 : T (540172543 + 4076863488 * s) = 810258815 + 6115295232 * s := T_odd_affine 2038431744 270086271 s
  have h3 : T (810258815 + 6115295232 * s) = 1215388223 + 9172942848 * s := T_odd_affine 3057647616 405129407 s
  have h4 : T (1215388223 + 9172942848 * s) = 1823082335 + 13759414272 * s := T_odd_affine 4586471424 607694111 s
  have h5 : T (1823082335 + 13759414272 * s) = 2734623503 + 20639121408 * s := T_odd_affine 6879707136 911541167 s
  have h6 : T (2734623503 + 20639121408 * s) = 4101935255 + 30958682112 * s := T_odd_affine 10319560704 1367311751 s
  have h7 : T (4101935255 + 30958682112 * s) = 6152902883 + 46438023168 * s := T_odd_affine 15479341056 2050967627 s
  have h8 : T (6152902883 + 46438023168 * s) = 9229354325 + 69657034752 * s := T_odd_affine 23219011584 3076451441 s
  have h9 : T (9229354325 + 69657034752 * s) = 13844031488 + 104485552128 * s := T_odd_affine 34828517376 4614677162 s
  have h10 : T (13844031488 + 104485552128 * s) = 6922015744 + 52242776064 * s := T_even_affine 52242776064 6922015744 s
  have h11 : T (6922015744 + 52242776064 * s) = 3461007872 + 26121388032 * s := T_even_affine 26121388032 3461007872 s
  have h12 : T (3461007872 + 26121388032 * s) = 1730503936 + 13060694016 * s := T_even_affine 13060694016 1730503936 s
  have h13 : T (1730503936 + 13060694016 * s) = 865251968 + 6530347008 * s := T_even_affine 6530347008 865251968 s
  have h14 : T (865251968 + 6530347008 * s) = 432625984 + 3265173504 * s := T_even_affine 3265173504 432625984 s
  have h15 : T (432625984 + 3265173504 * s) = 216312992 + 1632586752 * s := T_even_affine 1632586752 216312992 s
  have h16 : T (216312992 + 1632586752 * s) = 108156496 + 816293376 * s := T_even_affine 816293376 108156496 s
  have h17 : T (108156496 + 816293376 * s) = 54078248 + 408146688 * s := T_even_affine 408146688 54078248 s
  have h18 : T (54078248 + 408146688 * s) = 27039124 + 204073344 * s := T_even_affine 204073344 27039124 s
  have h19 : T (27039124 + 204073344 * s) = 13519562 + 102036672 * s := T_even_affine 102036672 13519562 s
  have h20 : T (13519562 + 102036672 * s) = 6759781 + 51018336 * s := T_even_affine 51018336 6759781 s
  have h21 : T (6759781 + 51018336 * s) = 10139672 + 76527504 * s := T_odd_affine 25509168 3379890 s
  have h22 : T (10139672 + 76527504 * s) = 5069836 + 38263752 * s := T_even_affine 38263752 5069836 s
  have h23 : T (5069836 + 38263752 * s) = 2534918 + 19131876 * s := T_even_affine 19131876 2534918 s
  have h24 : T (2534918 + 19131876 * s) = 1267459 + 9565938 * s := T_even_affine 9565938 1267459 s
  have h25 : T (1267459 + 9565938 * s) = 1901189 + 14348907 * s := T_odd_affine 4782969 633729 s
  rw [oddCount_succ, ite_eq_right (parity_odd_affine 2717908992 360115028 s), h0]
  rw [oddCount_succ, ite_eq_left (parity_even_affine 4076863488 540172543 s), h1]
  rw [oddCount_succ, ite_eq_right (parity_odd_affine 2038431744 270086271 s), h2]
  rw [oddCount_succ, ite_eq_right (parity_odd_affine 3057647616 405129407 s), h3]
  rw [oddCount_succ, ite_eq_right (parity_odd_affine 4586471424 607694111 s), h4]
  rw [oddCount_succ, ite_eq_right (parity_odd_affine 6879707136 911541167 s), h5]
  rw [oddCount_succ, ite_eq_right (parity_odd_affine 10319560704 1367311751 s), h6]
  rw [oddCount_succ, ite_eq_right (parity_odd_affine 15479341056 2050967627 s), h7]
  rw [oddCount_succ, ite_eq_right (parity_odd_affine 23219011584 3076451441 s), h8]
  rw [oddCount_succ, ite_eq_right (parity_odd_affine 34828517376 4614677162 s), h9]
  rw [oddCount_succ, ite_eq_left (parity_even_affine 52242776064 6922015744 s), h10]
  rw [oddCount_succ, ite_eq_left (parity_even_affine 26121388032 3461007872 s), h11]
  rw [oddCount_succ, ite_eq_left (parity_even_affine 13060694016 1730503936 s), h12]
  rw [oddCount_succ, ite_eq_left (parity_even_affine 6530347008 865251968 s), h13]
  rw [oddCount_succ, ite_eq_left (parity_even_affine 3265173504 432625984 s), h14]
  rw [oddCount_succ, ite_eq_left (parity_even_affine 1632586752 216312992 s), h15]
  rw [oddCount_succ, ite_eq_left (parity_even_affine 816293376 108156496 s), h16]
  rw [oddCount_succ, ite_eq_left (parity_even_affine 408146688 54078248 s), h17]
  rw [oddCount_succ, ite_eq_left (parity_even_affine 204073344 27039124 s), h18]
  rw [oddCount_succ, ite_eq_left (parity_even_affine 102036672 13519562 s), h19]
  rw [oddCount_succ, ite_eq_left (parity_even_affine 51018336 6759781 s), h20]
  rw [oddCount_succ, ite_eq_right (parity_odd_affine 25509168 3379890 s), h21]
  rw [oddCount_succ, ite_eq_left (parity_even_affine 38263752 5069836 s), h22]
  rw [oddCount_succ, ite_eq_left (parity_even_affine 19131876 2534918 s), h23]
  rw [oddCount_succ, ite_eq_left (parity_even_affine 9565938 1267459 s), h24]
  rw [oddCount_succ, ite_eq_right (parity_odd_affine 4782969 633729 s), h25]
  rw [oddCount_zero]
theorem cyl17366_meet (s : Nat) :
    iter 26 (80025562 + 603979776 * s) = iter 26 (9 * (80025562 + 603979776 * s) - 1) := by
  rw [cyl17366_lower s]
  have h : 9 * (80025562 + 603979776 * s) - 1 = 720230057 + 5435817984 * s := by omega
  rw [h, cyl17366_upper s]

/-- r = 19801: B = 91246042 + 603979776*s, beta = 2167757. -/
theorem cyl19801_lower (s : Nat) : iter 26 (91246042 + 603979776 * s) = 2167757 + 14348907 * s := by
  have h0 : T (91246042 + 603979776 * s) = 45623021 + 301989888 * s := T_even_affine 301989888 45623021 s
  have h1 : T (45623021 + 301989888 * s) = 68434532 + 452984832 * s := T_odd_affine 150994944 22811510 s
  have h2 : T (68434532 + 452984832 * s) = 34217266 + 226492416 * s := T_even_affine 226492416 34217266 s
  have h3 : T (34217266 + 226492416 * s) = 17108633 + 113246208 * s := T_even_affine 113246208 17108633 s
  have h4 : T (17108633 + 113246208 * s) = 25662950 + 169869312 * s := T_odd_affine 56623104 8554316 s
  have h5 : T (25662950 + 169869312 * s) = 12831475 + 84934656 * s := T_even_affine 84934656 12831475 s
  have h6 : T (12831475 + 84934656 * s) = 19247213 + 127401984 * s := T_odd_affine 42467328 6415737 s
  have h7 : T (19247213 + 127401984 * s) = 28870820 + 191102976 * s := T_odd_affine 63700992 9623606 s
  have h8 : T (28870820 + 191102976 * s) = 14435410 + 95551488 * s := T_even_affine 95551488 14435410 s
  have h9 : T (14435410 + 95551488 * s) = 7217705 + 47775744 * s := T_even_affine 47775744 7217705 s
  have h10 : T (7217705 + 47775744 * s) = 10826558 + 71663616 * s := T_odd_affine 23887872 3608852 s
  have h11 : T (10826558 + 71663616 * s) = 5413279 + 35831808 * s := T_even_affine 35831808 5413279 s
  have h12 : T (5413279 + 35831808 * s) = 8119919 + 53747712 * s := T_odd_affine 17915904 2706639 s
  have h13 : T (8119919 + 53747712 * s) = 12179879 + 80621568 * s := T_odd_affine 26873856 4059959 s
  have h14 : T (12179879 + 80621568 * s) = 18269819 + 120932352 * s := T_odd_affine 40310784 6089939 s
  have h15 : T (18269819 + 120932352 * s) = 27404729 + 181398528 * s := T_odd_affine 60466176 9134909 s
  have h16 : T (27404729 + 181398528 * s) = 41107094 + 272097792 * s := T_odd_affine 90699264 13702364 s
  have h17 : T (41107094 + 272097792 * s) = 20553547 + 136048896 * s := T_even_affine 136048896 20553547 s
  have h18 : T (20553547 + 136048896 * s) = 30830321 + 204073344 * s := T_odd_affine 68024448 10276773 s
  have h19 : T (30830321 + 204073344 * s) = 46245482 + 306110016 * s := T_odd_affine 102036672 15415160 s
  have h20 : T (46245482 + 306110016 * s) = 23122741 + 153055008 * s := T_even_affine 153055008 23122741 s
  have h21 : T (23122741 + 153055008 * s) = 34684112 + 229582512 * s := T_odd_affine 76527504 11561370 s
  have h22 : T (34684112 + 229582512 * s) = 17342056 + 114791256 * s := T_even_affine 114791256 17342056 s
  have h23 : T (17342056 + 114791256 * s) = 8671028 + 57395628 * s := T_even_affine 57395628 8671028 s
  have h24 : T (8671028 + 57395628 * s) = 4335514 + 28697814 * s := T_even_affine 28697814 4335514 s
  have h25 : T (4335514 + 28697814 * s) = 2167757 + 14348907 * s := T_even_affine 14348907 2167757 s
  rw [iter_succ, h0, iter_succ, h1, iter_succ, h2, iter_succ, h3, iter_succ, h4, iter_succ, h5, iter_succ, h6, iter_succ, h7, iter_succ, h8, iter_succ, h9, iter_succ, h10, iter_succ, h11, iter_succ, h12, iter_succ, h13, iter_succ, h14, iter_succ, h15, iter_succ, h16, iter_succ, h17, iter_succ, h18, iter_succ, h19, iter_succ, h20, iter_succ, h21, iter_succ, h22, iter_succ, h23, iter_succ, h24, iter_succ, h25]
  rfl
theorem cyl19801_odd_lower (s : Nat) : oddCount 26 (91246042 + 603979776 * s) = 13 := by
  have h0 : T (91246042 + 603979776 * s) = 45623021 + 301989888 * s := T_even_affine 301989888 45623021 s
  have h1 : T (45623021 + 301989888 * s) = 68434532 + 452984832 * s := T_odd_affine 150994944 22811510 s
  have h2 : T (68434532 + 452984832 * s) = 34217266 + 226492416 * s := T_even_affine 226492416 34217266 s
  have h3 : T (34217266 + 226492416 * s) = 17108633 + 113246208 * s := T_even_affine 113246208 17108633 s
  have h4 : T (17108633 + 113246208 * s) = 25662950 + 169869312 * s := T_odd_affine 56623104 8554316 s
  have h5 : T (25662950 + 169869312 * s) = 12831475 + 84934656 * s := T_even_affine 84934656 12831475 s
  have h6 : T (12831475 + 84934656 * s) = 19247213 + 127401984 * s := T_odd_affine 42467328 6415737 s
  have h7 : T (19247213 + 127401984 * s) = 28870820 + 191102976 * s := T_odd_affine 63700992 9623606 s
  have h8 : T (28870820 + 191102976 * s) = 14435410 + 95551488 * s := T_even_affine 95551488 14435410 s
  have h9 : T (14435410 + 95551488 * s) = 7217705 + 47775744 * s := T_even_affine 47775744 7217705 s
  have h10 : T (7217705 + 47775744 * s) = 10826558 + 71663616 * s := T_odd_affine 23887872 3608852 s
  have h11 : T (10826558 + 71663616 * s) = 5413279 + 35831808 * s := T_even_affine 35831808 5413279 s
  have h12 : T (5413279 + 35831808 * s) = 8119919 + 53747712 * s := T_odd_affine 17915904 2706639 s
  have h13 : T (8119919 + 53747712 * s) = 12179879 + 80621568 * s := T_odd_affine 26873856 4059959 s
  have h14 : T (12179879 + 80621568 * s) = 18269819 + 120932352 * s := T_odd_affine 40310784 6089939 s
  have h15 : T (18269819 + 120932352 * s) = 27404729 + 181398528 * s := T_odd_affine 60466176 9134909 s
  have h16 : T (27404729 + 181398528 * s) = 41107094 + 272097792 * s := T_odd_affine 90699264 13702364 s
  have h17 : T (41107094 + 272097792 * s) = 20553547 + 136048896 * s := T_even_affine 136048896 20553547 s
  have h18 : T (20553547 + 136048896 * s) = 30830321 + 204073344 * s := T_odd_affine 68024448 10276773 s
  have h19 : T (30830321 + 204073344 * s) = 46245482 + 306110016 * s := T_odd_affine 102036672 15415160 s
  have h20 : T (46245482 + 306110016 * s) = 23122741 + 153055008 * s := T_even_affine 153055008 23122741 s
  have h21 : T (23122741 + 153055008 * s) = 34684112 + 229582512 * s := T_odd_affine 76527504 11561370 s
  have h22 : T (34684112 + 229582512 * s) = 17342056 + 114791256 * s := T_even_affine 114791256 17342056 s
  have h23 : T (17342056 + 114791256 * s) = 8671028 + 57395628 * s := T_even_affine 57395628 8671028 s
  have h24 : T (8671028 + 57395628 * s) = 4335514 + 28697814 * s := T_even_affine 28697814 4335514 s
  have h25 : T (4335514 + 28697814 * s) = 2167757 + 14348907 * s := T_even_affine 14348907 2167757 s
  rw [oddCount_succ, ite_eq_left (parity_even_affine 301989888 45623021 s), h0]
  rw [oddCount_succ, ite_eq_right (parity_odd_affine 150994944 22811510 s), h1]
  rw [oddCount_succ, ite_eq_left (parity_even_affine 226492416 34217266 s), h2]
  rw [oddCount_succ, ite_eq_left (parity_even_affine 113246208 17108633 s), h3]
  rw [oddCount_succ, ite_eq_right (parity_odd_affine 56623104 8554316 s), h4]
  rw [oddCount_succ, ite_eq_left (parity_even_affine 84934656 12831475 s), h5]
  rw [oddCount_succ, ite_eq_right (parity_odd_affine 42467328 6415737 s), h6]
  rw [oddCount_succ, ite_eq_right (parity_odd_affine 63700992 9623606 s), h7]
  rw [oddCount_succ, ite_eq_left (parity_even_affine 95551488 14435410 s), h8]
  rw [oddCount_succ, ite_eq_left (parity_even_affine 47775744 7217705 s), h9]
  rw [oddCount_succ, ite_eq_right (parity_odd_affine 23887872 3608852 s), h10]
  rw [oddCount_succ, ite_eq_left (parity_even_affine 35831808 5413279 s), h11]
  rw [oddCount_succ, ite_eq_right (parity_odd_affine 17915904 2706639 s), h12]
  rw [oddCount_succ, ite_eq_right (parity_odd_affine 26873856 4059959 s), h13]
  rw [oddCount_succ, ite_eq_right (parity_odd_affine 40310784 6089939 s), h14]
  rw [oddCount_succ, ite_eq_right (parity_odd_affine 60466176 9134909 s), h15]
  rw [oddCount_succ, ite_eq_right (parity_odd_affine 90699264 13702364 s), h16]
  rw [oddCount_succ, ite_eq_left (parity_even_affine 136048896 20553547 s), h17]
  rw [oddCount_succ, ite_eq_right (parity_odd_affine 68024448 10276773 s), h18]
  rw [oddCount_succ, ite_eq_right (parity_odd_affine 102036672 15415160 s), h19]
  rw [oddCount_succ, ite_eq_left (parity_even_affine 153055008 23122741 s), h20]
  rw [oddCount_succ, ite_eq_right (parity_odd_affine 76527504 11561370 s), h21]
  rw [oddCount_succ, ite_eq_left (parity_even_affine 114791256 17342056 s), h22]
  rw [oddCount_succ, ite_eq_left (parity_even_affine 57395628 8671028 s), h23]
  rw [oddCount_succ, ite_eq_left (parity_even_affine 28697814 4335514 s), h24]
  rw [oddCount_succ, ite_eq_left (parity_even_affine 14348907 2167757 s), h25]
  rw [oddCount_zero]
theorem cyl19801_upper (s : Nat) : iter 26 (821214377 + 5435817984 * s) = 2167757 + 14348907 * s := by
  have h0 : T (821214377 + 5435817984 * s) = 1231821566 + 8153726976 * s := T_odd_affine 2717908992 410607188 s
  have h1 : T (1231821566 + 8153726976 * s) = 615910783 + 4076863488 * s := T_even_affine 4076863488 615910783 s
  have h2 : T (615910783 + 4076863488 * s) = 923866175 + 6115295232 * s := T_odd_affine 2038431744 307955391 s
  have h3 : T (923866175 + 6115295232 * s) = 1385799263 + 9172942848 * s := T_odd_affine 3057647616 461933087 s
  have h4 : T (1385799263 + 9172942848 * s) = 2078698895 + 13759414272 * s := T_odd_affine 4586471424 692899631 s
  have h5 : T (2078698895 + 13759414272 * s) = 3118048343 + 20639121408 * s := T_odd_affine 6879707136 1039349447 s
  have h6 : T (3118048343 + 20639121408 * s) = 4677072515 + 30958682112 * s := T_odd_affine 10319560704 1559024171 s
  have h7 : T (4677072515 + 30958682112 * s) = 7015608773 + 46438023168 * s := T_odd_affine 15479341056 2338536257 s
  have h8 : T (7015608773 + 46438023168 * s) = 10523413160 + 69657034752 * s := T_odd_affine 23219011584 3507804386 s
  have h9 : T (10523413160 + 69657034752 * s) = 5261706580 + 34828517376 * s := T_even_affine 34828517376 5261706580 s
  have h10 : T (5261706580 + 34828517376 * s) = 2630853290 + 17414258688 * s := T_even_affine 17414258688 2630853290 s
  have h11 : T (2630853290 + 17414258688 * s) = 1315426645 + 8707129344 * s := T_even_affine 8707129344 1315426645 s
  have h12 : T (1315426645 + 8707129344 * s) = 1973139968 + 13060694016 * s := T_odd_affine 4353564672 657713322 s
  have h13 : T (1973139968 + 13060694016 * s) = 986569984 + 6530347008 * s := T_even_affine 6530347008 986569984 s
  have h14 : T (986569984 + 6530347008 * s) = 493284992 + 3265173504 * s := T_even_affine 3265173504 493284992 s
  have h15 : T (493284992 + 3265173504 * s) = 246642496 + 1632586752 * s := T_even_affine 1632586752 246642496 s
  have h16 : T (246642496 + 1632586752 * s) = 123321248 + 816293376 * s := T_even_affine 816293376 123321248 s
  have h17 : T (123321248 + 816293376 * s) = 61660624 + 408146688 * s := T_even_affine 408146688 61660624 s
  have h18 : T (61660624 + 408146688 * s) = 30830312 + 204073344 * s := T_even_affine 204073344 30830312 s
  have h19 : T (30830312 + 204073344 * s) = 15415156 + 102036672 * s := T_even_affine 102036672 15415156 s
  have h20 : T (15415156 + 102036672 * s) = 7707578 + 51018336 * s := T_even_affine 51018336 7707578 s
  have h21 : T (7707578 + 51018336 * s) = 3853789 + 25509168 * s := T_even_affine 25509168 3853789 s
  have h22 : T (3853789 + 25509168 * s) = 5780684 + 38263752 * s := T_odd_affine 12754584 1926894 s
  have h23 : T (5780684 + 38263752 * s) = 2890342 + 19131876 * s := T_even_affine 19131876 2890342 s
  have h24 : T (2890342 + 19131876 * s) = 1445171 + 9565938 * s := T_even_affine 9565938 1445171 s
  have h25 : T (1445171 + 9565938 * s) = 2167757 + 14348907 * s := T_odd_affine 4782969 722585 s
  rw [iter_succ, h0, iter_succ, h1, iter_succ, h2, iter_succ, h3, iter_succ, h4, iter_succ, h5, iter_succ, h6, iter_succ, h7, iter_succ, h8, iter_succ, h9, iter_succ, h10, iter_succ, h11, iter_succ, h12, iter_succ, h13, iter_succ, h14, iter_succ, h15, iter_succ, h16, iter_succ, h17, iter_succ, h18, iter_succ, h19, iter_succ, h20, iter_succ, h21, iter_succ, h22, iter_succ, h23, iter_succ, h24, iter_succ, h25]
  rfl
theorem cyl19801_odd_upper (s : Nat) : oddCount 26 (821214377 + 5435817984 * s) = 11 := by
  have h0 : T (821214377 + 5435817984 * s) = 1231821566 + 8153726976 * s := T_odd_affine 2717908992 410607188 s
  have h1 : T (1231821566 + 8153726976 * s) = 615910783 + 4076863488 * s := T_even_affine 4076863488 615910783 s
  have h2 : T (615910783 + 4076863488 * s) = 923866175 + 6115295232 * s := T_odd_affine 2038431744 307955391 s
  have h3 : T (923866175 + 6115295232 * s) = 1385799263 + 9172942848 * s := T_odd_affine 3057647616 461933087 s
  have h4 : T (1385799263 + 9172942848 * s) = 2078698895 + 13759414272 * s := T_odd_affine 4586471424 692899631 s
  have h5 : T (2078698895 + 13759414272 * s) = 3118048343 + 20639121408 * s := T_odd_affine 6879707136 1039349447 s
  have h6 : T (3118048343 + 20639121408 * s) = 4677072515 + 30958682112 * s := T_odd_affine 10319560704 1559024171 s
  have h7 : T (4677072515 + 30958682112 * s) = 7015608773 + 46438023168 * s := T_odd_affine 15479341056 2338536257 s
  have h8 : T (7015608773 + 46438023168 * s) = 10523413160 + 69657034752 * s := T_odd_affine 23219011584 3507804386 s
  have h9 : T (10523413160 + 69657034752 * s) = 5261706580 + 34828517376 * s := T_even_affine 34828517376 5261706580 s
  have h10 : T (5261706580 + 34828517376 * s) = 2630853290 + 17414258688 * s := T_even_affine 17414258688 2630853290 s
  have h11 : T (2630853290 + 17414258688 * s) = 1315426645 + 8707129344 * s := T_even_affine 8707129344 1315426645 s
  have h12 : T (1315426645 + 8707129344 * s) = 1973139968 + 13060694016 * s := T_odd_affine 4353564672 657713322 s
  have h13 : T (1973139968 + 13060694016 * s) = 986569984 + 6530347008 * s := T_even_affine 6530347008 986569984 s
  have h14 : T (986569984 + 6530347008 * s) = 493284992 + 3265173504 * s := T_even_affine 3265173504 493284992 s
  have h15 : T (493284992 + 3265173504 * s) = 246642496 + 1632586752 * s := T_even_affine 1632586752 246642496 s
  have h16 : T (246642496 + 1632586752 * s) = 123321248 + 816293376 * s := T_even_affine 816293376 123321248 s
  have h17 : T (123321248 + 816293376 * s) = 61660624 + 408146688 * s := T_even_affine 408146688 61660624 s
  have h18 : T (61660624 + 408146688 * s) = 30830312 + 204073344 * s := T_even_affine 204073344 30830312 s
  have h19 : T (30830312 + 204073344 * s) = 15415156 + 102036672 * s := T_even_affine 102036672 15415156 s
  have h20 : T (15415156 + 102036672 * s) = 7707578 + 51018336 * s := T_even_affine 51018336 7707578 s
  have h21 : T (7707578 + 51018336 * s) = 3853789 + 25509168 * s := T_even_affine 25509168 3853789 s
  have h22 : T (3853789 + 25509168 * s) = 5780684 + 38263752 * s := T_odd_affine 12754584 1926894 s
  have h23 : T (5780684 + 38263752 * s) = 2890342 + 19131876 * s := T_even_affine 19131876 2890342 s
  have h24 : T (2890342 + 19131876 * s) = 1445171 + 9565938 * s := T_even_affine 9565938 1445171 s
  have h25 : T (1445171 + 9565938 * s) = 2167757 + 14348907 * s := T_odd_affine 4782969 722585 s
  rw [oddCount_succ, ite_eq_right (parity_odd_affine 2717908992 410607188 s), h0]
  rw [oddCount_succ, ite_eq_left (parity_even_affine 4076863488 615910783 s), h1]
  rw [oddCount_succ, ite_eq_right (parity_odd_affine 2038431744 307955391 s), h2]
  rw [oddCount_succ, ite_eq_right (parity_odd_affine 3057647616 461933087 s), h3]
  rw [oddCount_succ, ite_eq_right (parity_odd_affine 4586471424 692899631 s), h4]
  rw [oddCount_succ, ite_eq_right (parity_odd_affine 6879707136 1039349447 s), h5]
  rw [oddCount_succ, ite_eq_right (parity_odd_affine 10319560704 1559024171 s), h6]
  rw [oddCount_succ, ite_eq_right (parity_odd_affine 15479341056 2338536257 s), h7]
  rw [oddCount_succ, ite_eq_right (parity_odd_affine 23219011584 3507804386 s), h8]
  rw [oddCount_succ, ite_eq_left (parity_even_affine 34828517376 5261706580 s), h9]
  rw [oddCount_succ, ite_eq_left (parity_even_affine 17414258688 2630853290 s), h10]
  rw [oddCount_succ, ite_eq_left (parity_even_affine 8707129344 1315426645 s), h11]
  rw [oddCount_succ, ite_eq_right (parity_odd_affine 4353564672 657713322 s), h12]
  rw [oddCount_succ, ite_eq_left (parity_even_affine 6530347008 986569984 s), h13]
  rw [oddCount_succ, ite_eq_left (parity_even_affine 3265173504 493284992 s), h14]
  rw [oddCount_succ, ite_eq_left (parity_even_affine 1632586752 246642496 s), h15]
  rw [oddCount_succ, ite_eq_left (parity_even_affine 816293376 123321248 s), h16]
  rw [oddCount_succ, ite_eq_left (parity_even_affine 408146688 61660624 s), h17]
  rw [oddCount_succ, ite_eq_left (parity_even_affine 204073344 30830312 s), h18]
  rw [oddCount_succ, ite_eq_left (parity_even_affine 102036672 15415156 s), h19]
  rw [oddCount_succ, ite_eq_left (parity_even_affine 51018336 7707578 s), h20]
  rw [oddCount_succ, ite_eq_left (parity_even_affine 25509168 3853789 s), h21]
  rw [oddCount_succ, ite_eq_right (parity_odd_affine 12754584 1926894 s), h22]
  rw [oddCount_succ, ite_eq_left (parity_even_affine 19131876 2890342 s), h23]
  rw [oddCount_succ, ite_eq_left (parity_even_affine 9565938 1445171 s), h24]
  rw [oddCount_succ, ite_eq_right (parity_odd_affine 4782969 722585 s), h25]
  rw [oddCount_zero]
theorem cyl19801_meet (s : Nat) :
    iter 26 (91246042 + 603979776 * s) = iter 26 (9 * (91246042 + 603979776 * s) - 1) := by
  rw [cyl19801_lower s]
  have h : 9 * (91246042 + 603979776 * s) - 1 = 821214377 + 5435817984 * s := by omega
  rw [h, cyl19801_upper s]

/-- r = 71365: B = 328852954 + 603979776*s, beta = 7812647. -/
theorem cyl71365_lower (s : Nat) : iter 26 (328852954 + 603979776 * s) = 7812647 + 14348907 * s := by
  have h0 : T (328852954 + 603979776 * s) = 164426477 + 301989888 * s := T_even_affine 301989888 164426477 s
  have h1 : T (164426477 + 301989888 * s) = 246639716 + 452984832 * s := T_odd_affine 150994944 82213238 s
  have h2 : T (246639716 + 452984832 * s) = 123319858 + 226492416 * s := T_even_affine 226492416 123319858 s
  have h3 : T (123319858 + 226492416 * s) = 61659929 + 113246208 * s := T_even_affine 113246208 61659929 s
  have h4 : T (61659929 + 113246208 * s) = 92489894 + 169869312 * s := T_odd_affine 56623104 30829964 s
  have h5 : T (92489894 + 169869312 * s) = 46244947 + 84934656 * s := T_even_affine 84934656 46244947 s
  have h6 : T (46244947 + 84934656 * s) = 69367421 + 127401984 * s := T_odd_affine 42467328 23122473 s
  have h7 : T (69367421 + 127401984 * s) = 104051132 + 191102976 * s := T_odd_affine 63700992 34683710 s
  have h8 : T (104051132 + 191102976 * s) = 52025566 + 95551488 * s := T_even_affine 95551488 52025566 s
  have h9 : T (52025566 + 95551488 * s) = 26012783 + 47775744 * s := T_even_affine 47775744 26012783 s
  have h10 : T (26012783 + 47775744 * s) = 39019175 + 71663616 * s := T_odd_affine 23887872 13006391 s
  have h11 : T (39019175 + 71663616 * s) = 58528763 + 107495424 * s := T_odd_affine 35831808 19509587 s
  have h12 : T (58528763 + 107495424 * s) = 87793145 + 161243136 * s := T_odd_affine 53747712 29264381 s
  have h13 : T (87793145 + 161243136 * s) = 131689718 + 241864704 * s := T_odd_affine 80621568 43896572 s
  have h14 : T (131689718 + 241864704 * s) = 65844859 + 120932352 * s := T_even_affine 120932352 65844859 s
  have h15 : T (65844859 + 120932352 * s) = 98767289 + 181398528 * s := T_odd_affine 60466176 32922429 s
  have h16 : T (98767289 + 181398528 * s) = 148150934 + 272097792 * s := T_odd_affine 90699264 49383644 s
  have h17 : T (148150934 + 272097792 * s) = 74075467 + 136048896 * s := T_even_affine 136048896 74075467 s
  have h18 : T (74075467 + 136048896 * s) = 111113201 + 204073344 * s := T_odd_affine 68024448 37037733 s
  have h19 : T (111113201 + 204073344 * s) = 166669802 + 306110016 * s := T_odd_affine 102036672 55556600 s
  have h20 : T (166669802 + 306110016 * s) = 83334901 + 153055008 * s := T_even_affine 153055008 83334901 s
  have h21 : T (83334901 + 153055008 * s) = 125002352 + 229582512 * s := T_odd_affine 76527504 41667450 s
  have h22 : T (125002352 + 229582512 * s) = 62501176 + 114791256 * s := T_even_affine 114791256 62501176 s
  have h23 : T (62501176 + 114791256 * s) = 31250588 + 57395628 * s := T_even_affine 57395628 31250588 s
  have h24 : T (31250588 + 57395628 * s) = 15625294 + 28697814 * s := T_even_affine 28697814 15625294 s
  have h25 : T (15625294 + 28697814 * s) = 7812647 + 14348907 * s := T_even_affine 14348907 7812647 s
  rw [iter_succ, h0, iter_succ, h1, iter_succ, h2, iter_succ, h3, iter_succ, h4, iter_succ, h5, iter_succ, h6, iter_succ, h7, iter_succ, h8, iter_succ, h9, iter_succ, h10, iter_succ, h11, iter_succ, h12, iter_succ, h13, iter_succ, h14, iter_succ, h15, iter_succ, h16, iter_succ, h17, iter_succ, h18, iter_succ, h19, iter_succ, h20, iter_succ, h21, iter_succ, h22, iter_succ, h23, iter_succ, h24, iter_succ, h25]
  rfl
theorem cyl71365_odd_lower (s : Nat) : oddCount 26 (328852954 + 603979776 * s) = 13 := by
  have h0 : T (328852954 + 603979776 * s) = 164426477 + 301989888 * s := T_even_affine 301989888 164426477 s
  have h1 : T (164426477 + 301989888 * s) = 246639716 + 452984832 * s := T_odd_affine 150994944 82213238 s
  have h2 : T (246639716 + 452984832 * s) = 123319858 + 226492416 * s := T_even_affine 226492416 123319858 s
  have h3 : T (123319858 + 226492416 * s) = 61659929 + 113246208 * s := T_even_affine 113246208 61659929 s
  have h4 : T (61659929 + 113246208 * s) = 92489894 + 169869312 * s := T_odd_affine 56623104 30829964 s
  have h5 : T (92489894 + 169869312 * s) = 46244947 + 84934656 * s := T_even_affine 84934656 46244947 s
  have h6 : T (46244947 + 84934656 * s) = 69367421 + 127401984 * s := T_odd_affine 42467328 23122473 s
  have h7 : T (69367421 + 127401984 * s) = 104051132 + 191102976 * s := T_odd_affine 63700992 34683710 s
  have h8 : T (104051132 + 191102976 * s) = 52025566 + 95551488 * s := T_even_affine 95551488 52025566 s
  have h9 : T (52025566 + 95551488 * s) = 26012783 + 47775744 * s := T_even_affine 47775744 26012783 s
  have h10 : T (26012783 + 47775744 * s) = 39019175 + 71663616 * s := T_odd_affine 23887872 13006391 s
  have h11 : T (39019175 + 71663616 * s) = 58528763 + 107495424 * s := T_odd_affine 35831808 19509587 s
  have h12 : T (58528763 + 107495424 * s) = 87793145 + 161243136 * s := T_odd_affine 53747712 29264381 s
  have h13 : T (87793145 + 161243136 * s) = 131689718 + 241864704 * s := T_odd_affine 80621568 43896572 s
  have h14 : T (131689718 + 241864704 * s) = 65844859 + 120932352 * s := T_even_affine 120932352 65844859 s
  have h15 : T (65844859 + 120932352 * s) = 98767289 + 181398528 * s := T_odd_affine 60466176 32922429 s
  have h16 : T (98767289 + 181398528 * s) = 148150934 + 272097792 * s := T_odd_affine 90699264 49383644 s
  have h17 : T (148150934 + 272097792 * s) = 74075467 + 136048896 * s := T_even_affine 136048896 74075467 s
  have h18 : T (74075467 + 136048896 * s) = 111113201 + 204073344 * s := T_odd_affine 68024448 37037733 s
  have h19 : T (111113201 + 204073344 * s) = 166669802 + 306110016 * s := T_odd_affine 102036672 55556600 s
  have h20 : T (166669802 + 306110016 * s) = 83334901 + 153055008 * s := T_even_affine 153055008 83334901 s
  have h21 : T (83334901 + 153055008 * s) = 125002352 + 229582512 * s := T_odd_affine 76527504 41667450 s
  have h22 : T (125002352 + 229582512 * s) = 62501176 + 114791256 * s := T_even_affine 114791256 62501176 s
  have h23 : T (62501176 + 114791256 * s) = 31250588 + 57395628 * s := T_even_affine 57395628 31250588 s
  have h24 : T (31250588 + 57395628 * s) = 15625294 + 28697814 * s := T_even_affine 28697814 15625294 s
  have h25 : T (15625294 + 28697814 * s) = 7812647 + 14348907 * s := T_even_affine 14348907 7812647 s
  rw [oddCount_succ, ite_eq_left (parity_even_affine 301989888 164426477 s), h0]
  rw [oddCount_succ, ite_eq_right (parity_odd_affine 150994944 82213238 s), h1]
  rw [oddCount_succ, ite_eq_left (parity_even_affine 226492416 123319858 s), h2]
  rw [oddCount_succ, ite_eq_left (parity_even_affine 113246208 61659929 s), h3]
  rw [oddCount_succ, ite_eq_right (parity_odd_affine 56623104 30829964 s), h4]
  rw [oddCount_succ, ite_eq_left (parity_even_affine 84934656 46244947 s), h5]
  rw [oddCount_succ, ite_eq_right (parity_odd_affine 42467328 23122473 s), h6]
  rw [oddCount_succ, ite_eq_right (parity_odd_affine 63700992 34683710 s), h7]
  rw [oddCount_succ, ite_eq_left (parity_even_affine 95551488 52025566 s), h8]
  rw [oddCount_succ, ite_eq_left (parity_even_affine 47775744 26012783 s), h9]
  rw [oddCount_succ, ite_eq_right (parity_odd_affine 23887872 13006391 s), h10]
  rw [oddCount_succ, ite_eq_right (parity_odd_affine 35831808 19509587 s), h11]
  rw [oddCount_succ, ite_eq_right (parity_odd_affine 53747712 29264381 s), h12]
  rw [oddCount_succ, ite_eq_right (parity_odd_affine 80621568 43896572 s), h13]
  rw [oddCount_succ, ite_eq_left (parity_even_affine 120932352 65844859 s), h14]
  rw [oddCount_succ, ite_eq_right (parity_odd_affine 60466176 32922429 s), h15]
  rw [oddCount_succ, ite_eq_right (parity_odd_affine 90699264 49383644 s), h16]
  rw [oddCount_succ, ite_eq_left (parity_even_affine 136048896 74075467 s), h17]
  rw [oddCount_succ, ite_eq_right (parity_odd_affine 68024448 37037733 s), h18]
  rw [oddCount_succ, ite_eq_right (parity_odd_affine 102036672 55556600 s), h19]
  rw [oddCount_succ, ite_eq_left (parity_even_affine 153055008 83334901 s), h20]
  rw [oddCount_succ, ite_eq_right (parity_odd_affine 76527504 41667450 s), h21]
  rw [oddCount_succ, ite_eq_left (parity_even_affine 114791256 62501176 s), h22]
  rw [oddCount_succ, ite_eq_left (parity_even_affine 57395628 31250588 s), h23]
  rw [oddCount_succ, ite_eq_left (parity_even_affine 28697814 15625294 s), h24]
  rw [oddCount_succ, ite_eq_left (parity_even_affine 14348907 7812647 s), h25]
  rw [oddCount_zero]
theorem cyl71365_upper (s : Nat) : iter 26 (2959676585 + 5435817984 * s) = 7812647 + 14348907 * s := by
  have h0 : T (2959676585 + 5435817984 * s) = 4439514878 + 8153726976 * s := T_odd_affine 2717908992 1479838292 s
  have h1 : T (4439514878 + 8153726976 * s) = 2219757439 + 4076863488 * s := T_even_affine 4076863488 2219757439 s
  have h2 : T (2219757439 + 4076863488 * s) = 3329636159 + 6115295232 * s := T_odd_affine 2038431744 1109878719 s
  have h3 : T (3329636159 + 6115295232 * s) = 4994454239 + 9172942848 * s := T_odd_affine 3057647616 1664818079 s
  have h4 : T (4994454239 + 9172942848 * s) = 7491681359 + 13759414272 * s := T_odd_affine 4586471424 2497227119 s
  have h5 : T (7491681359 + 13759414272 * s) = 11237522039 + 20639121408 * s := T_odd_affine 6879707136 3745840679 s
  have h6 : T (11237522039 + 20639121408 * s) = 16856283059 + 30958682112 * s := T_odd_affine 10319560704 5618761019 s
  have h7 : T (16856283059 + 30958682112 * s) = 25284424589 + 46438023168 * s := T_odd_affine 15479341056 8428141529 s
  have h8 : T (25284424589 + 46438023168 * s) = 37926636884 + 69657034752 * s := T_odd_affine 23219011584 12642212294 s
  have h9 : T (37926636884 + 69657034752 * s) = 18963318442 + 34828517376 * s := T_even_affine 34828517376 18963318442 s
  have h10 : T (18963318442 + 34828517376 * s) = 9481659221 + 17414258688 * s := T_even_affine 17414258688 9481659221 s
  have h11 : T (9481659221 + 17414258688 * s) = 14222488832 + 26121388032 * s := T_odd_affine 8707129344 4740829610 s
  have h12 : T (14222488832 + 26121388032 * s) = 7111244416 + 13060694016 * s := T_even_affine 13060694016 7111244416 s
  have h13 : T (7111244416 + 13060694016 * s) = 3555622208 + 6530347008 * s := T_even_affine 6530347008 3555622208 s
  have h14 : T (3555622208 + 6530347008 * s) = 1777811104 + 3265173504 * s := T_even_affine 3265173504 1777811104 s
  have h15 : T (1777811104 + 3265173504 * s) = 888905552 + 1632586752 * s := T_even_affine 1632586752 888905552 s
  have h16 : T (888905552 + 1632586752 * s) = 444452776 + 816293376 * s := T_even_affine 816293376 444452776 s
  have h17 : T (444452776 + 816293376 * s) = 222226388 + 408146688 * s := T_even_affine 408146688 222226388 s
  have h18 : T (222226388 + 408146688 * s) = 111113194 + 204073344 * s := T_even_affine 204073344 111113194 s
  have h19 : T (111113194 + 204073344 * s) = 55556597 + 102036672 * s := T_even_affine 102036672 55556597 s
  have h20 : T (55556597 + 102036672 * s) = 83334896 + 153055008 * s := T_odd_affine 51018336 27778298 s
  have h21 : T (83334896 + 153055008 * s) = 41667448 + 76527504 * s := T_even_affine 76527504 41667448 s
  have h22 : T (41667448 + 76527504 * s) = 20833724 + 38263752 * s := T_even_affine 38263752 20833724 s
  have h23 : T (20833724 + 38263752 * s) = 10416862 + 19131876 * s := T_even_affine 19131876 10416862 s
  have h24 : T (10416862 + 19131876 * s) = 5208431 + 9565938 * s := T_even_affine 9565938 5208431 s
  have h25 : T (5208431 + 9565938 * s) = 7812647 + 14348907 * s := T_odd_affine 4782969 2604215 s
  rw [iter_succ, h0, iter_succ, h1, iter_succ, h2, iter_succ, h3, iter_succ, h4, iter_succ, h5, iter_succ, h6, iter_succ, h7, iter_succ, h8, iter_succ, h9, iter_succ, h10, iter_succ, h11, iter_succ, h12, iter_succ, h13, iter_succ, h14, iter_succ, h15, iter_succ, h16, iter_succ, h17, iter_succ, h18, iter_succ, h19, iter_succ, h20, iter_succ, h21, iter_succ, h22, iter_succ, h23, iter_succ, h24, iter_succ, h25]
  rfl
theorem cyl71365_odd_upper (s : Nat) : oddCount 26 (2959676585 + 5435817984 * s) = 11 := by
  have h0 : T (2959676585 + 5435817984 * s) = 4439514878 + 8153726976 * s := T_odd_affine 2717908992 1479838292 s
  have h1 : T (4439514878 + 8153726976 * s) = 2219757439 + 4076863488 * s := T_even_affine 4076863488 2219757439 s
  have h2 : T (2219757439 + 4076863488 * s) = 3329636159 + 6115295232 * s := T_odd_affine 2038431744 1109878719 s
  have h3 : T (3329636159 + 6115295232 * s) = 4994454239 + 9172942848 * s := T_odd_affine 3057647616 1664818079 s
  have h4 : T (4994454239 + 9172942848 * s) = 7491681359 + 13759414272 * s := T_odd_affine 4586471424 2497227119 s
  have h5 : T (7491681359 + 13759414272 * s) = 11237522039 + 20639121408 * s := T_odd_affine 6879707136 3745840679 s
  have h6 : T (11237522039 + 20639121408 * s) = 16856283059 + 30958682112 * s := T_odd_affine 10319560704 5618761019 s
  have h7 : T (16856283059 + 30958682112 * s) = 25284424589 + 46438023168 * s := T_odd_affine 15479341056 8428141529 s
  have h8 : T (25284424589 + 46438023168 * s) = 37926636884 + 69657034752 * s := T_odd_affine 23219011584 12642212294 s
  have h9 : T (37926636884 + 69657034752 * s) = 18963318442 + 34828517376 * s := T_even_affine 34828517376 18963318442 s
  have h10 : T (18963318442 + 34828517376 * s) = 9481659221 + 17414258688 * s := T_even_affine 17414258688 9481659221 s
  have h11 : T (9481659221 + 17414258688 * s) = 14222488832 + 26121388032 * s := T_odd_affine 8707129344 4740829610 s
  have h12 : T (14222488832 + 26121388032 * s) = 7111244416 + 13060694016 * s := T_even_affine 13060694016 7111244416 s
  have h13 : T (7111244416 + 13060694016 * s) = 3555622208 + 6530347008 * s := T_even_affine 6530347008 3555622208 s
  have h14 : T (3555622208 + 6530347008 * s) = 1777811104 + 3265173504 * s := T_even_affine 3265173504 1777811104 s
  have h15 : T (1777811104 + 3265173504 * s) = 888905552 + 1632586752 * s := T_even_affine 1632586752 888905552 s
  have h16 : T (888905552 + 1632586752 * s) = 444452776 + 816293376 * s := T_even_affine 816293376 444452776 s
  have h17 : T (444452776 + 816293376 * s) = 222226388 + 408146688 * s := T_even_affine 408146688 222226388 s
  have h18 : T (222226388 + 408146688 * s) = 111113194 + 204073344 * s := T_even_affine 204073344 111113194 s
  have h19 : T (111113194 + 204073344 * s) = 55556597 + 102036672 * s := T_even_affine 102036672 55556597 s
  have h20 : T (55556597 + 102036672 * s) = 83334896 + 153055008 * s := T_odd_affine 51018336 27778298 s
  have h21 : T (83334896 + 153055008 * s) = 41667448 + 76527504 * s := T_even_affine 76527504 41667448 s
  have h22 : T (41667448 + 76527504 * s) = 20833724 + 38263752 * s := T_even_affine 38263752 20833724 s
  have h23 : T (20833724 + 38263752 * s) = 10416862 + 19131876 * s := T_even_affine 19131876 10416862 s
  have h24 : T (10416862 + 19131876 * s) = 5208431 + 9565938 * s := T_even_affine 9565938 5208431 s
  have h25 : T (5208431 + 9565938 * s) = 7812647 + 14348907 * s := T_odd_affine 4782969 2604215 s
  rw [oddCount_succ, ite_eq_right (parity_odd_affine 2717908992 1479838292 s), h0]
  rw [oddCount_succ, ite_eq_left (parity_even_affine 4076863488 2219757439 s), h1]
  rw [oddCount_succ, ite_eq_right (parity_odd_affine 2038431744 1109878719 s), h2]
  rw [oddCount_succ, ite_eq_right (parity_odd_affine 3057647616 1664818079 s), h3]
  rw [oddCount_succ, ite_eq_right (parity_odd_affine 4586471424 2497227119 s), h4]
  rw [oddCount_succ, ite_eq_right (parity_odd_affine 6879707136 3745840679 s), h5]
  rw [oddCount_succ, ite_eq_right (parity_odd_affine 10319560704 5618761019 s), h6]
  rw [oddCount_succ, ite_eq_right (parity_odd_affine 15479341056 8428141529 s), h7]
  rw [oddCount_succ, ite_eq_right (parity_odd_affine 23219011584 12642212294 s), h8]
  rw [oddCount_succ, ite_eq_left (parity_even_affine 34828517376 18963318442 s), h9]
  rw [oddCount_succ, ite_eq_left (parity_even_affine 17414258688 9481659221 s), h10]
  rw [oddCount_succ, ite_eq_right (parity_odd_affine 8707129344 4740829610 s), h11]
  rw [oddCount_succ, ite_eq_left (parity_even_affine 13060694016 7111244416 s), h12]
  rw [oddCount_succ, ite_eq_left (parity_even_affine 6530347008 3555622208 s), h13]
  rw [oddCount_succ, ite_eq_left (parity_even_affine 3265173504 1777811104 s), h14]
  rw [oddCount_succ, ite_eq_left (parity_even_affine 1632586752 888905552 s), h15]
  rw [oddCount_succ, ite_eq_left (parity_even_affine 816293376 444452776 s), h16]
  rw [oddCount_succ, ite_eq_left (parity_even_affine 408146688 222226388 s), h17]
  rw [oddCount_succ, ite_eq_left (parity_even_affine 204073344 111113194 s), h18]
  rw [oddCount_succ, ite_eq_left (parity_even_affine 102036672 55556597 s), h19]
  rw [oddCount_succ, ite_eq_right (parity_odd_affine 51018336 27778298 s), h20]
  rw [oddCount_succ, ite_eq_left (parity_even_affine 76527504 41667448 s), h21]
  rw [oddCount_succ, ite_eq_left (parity_even_affine 38263752 20833724 s), h22]
  rw [oddCount_succ, ite_eq_left (parity_even_affine 19131876 10416862 s), h23]
  rw [oddCount_succ, ite_eq_left (parity_even_affine 9565938 5208431 s), h24]
  rw [oddCount_succ, ite_eq_right (parity_odd_affine 4782969 2604215 s), h25]
  rw [oddCount_zero]
theorem cyl71365_meet (s : Nat) :
    iter 26 (328852954 + 603979776 * s) = iter 26 (9 * (328852954 + 603979776 * s) - 1) := by
  rw [cyl71365_lower s]
  have h : 9 * (328852954 + 603979776 * s) - 1 = 2959676585 + 5435817984 * s := by omega
  rw [h, cyl71365_upper s]

theorem density_in_class : 4 * 32768 = 131072 := by decide

/-- Catalogue link as explicit hypothesis: if meeting arms at
clock 26 give Q(B) in the catalogue, then Q holds on all four
cylinders. S-coverage / StepOnS themselves are not proved here. -/
theorem q_of_catalogue {Q : Nat -> Prop}
    (hQ : ∀ B : Nat, iter 26 B = iter 26 (9 * B - 1) -> Q B)
    (s : Nat) :
    Q (3034 + 4608 * (2774 + 131072 * s)) ∧
    Q (3034 + 4608 * (17366 + 131072 * s)) ∧
    Q (3034 + 4608 * (19801 + 131072 * s)) ∧
    Q (3034 + 4608 * (71365 + 131072 * s)) := by
  have e1 : 3034 + 4608 * (2774 + 131072 * s) = 12785626 + 603979776 * s := by omega
  have e2 : 3034 + 4608 * (17366 + 131072 * s) = 80025562 + 603979776 * s := by omega
  have e3 : 3034 + 4608 * (19801 + 131072 * s) = 91246042 + 603979776 * s := by omega
  have e4 : 3034 + 4608 * (71365 + 131072 * s) = 328852954 + 603979776 * s := by omega
  rw [e1, e2, e3, e4]
  exact ⟨hQ _ (cyl2774_meet s), hQ _ (cyl17366_meet s), hQ _ (cyl19801_meet s), hQ _ (cyl71365_meet s)⟩

end K21Clock26Cylinders
