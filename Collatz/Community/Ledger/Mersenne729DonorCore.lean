import Collatz.Community.Ledger.SelectorThreeMergers

/- 0 mod 729 Mersenne helper donors (lean-cb0375826e0b), staged core.
   Parametrization: N r = 214990848 * r + 189792256
   (= 16384 * (11584 + 13122 * r)), X r = (2 * N r - 68) / 3 and
   Y r = (4096 * N r - 98860) / 6561 as exact affine forms below.
   The actual family N = 2^(770 + 54 * s), s = 729 * t, lies in this
   progression (N / 16384 even and 5023 mod 6561, exact-verified
   numerically); that membership, the 81000 fee/wallet bound, the
   EvenCoverActualParent.small_label cutoff at T^[456] Y, and the
   Below/P/Q identification are NOT established here. Collatz is
   not proved and neither open step is discharged. -/

set_option maxHeartbeats 0

namespace CollatzConjecture.Mersenne729DonorCore

/-- Shortcut map on naturals. -/
def T (n : ℕ) : ℕ := if n % 2 = 1 then (3 * n + 1) / 2 else n / 2

/-- The cofactor progression. -/
def N (r : ℕ) : ℕ := 214990848 * r + 189792256

/-- First donor, equal to (2 * N r - 68) / 3. -/
def X (r : ℕ) : ℕ := 143327232 * r + 126528148

/-- Second donor, equal to (4096 * N r - 98860) / 6561. -/
def Y (r : ℕ) : ℕ := 134217728 * r + 118486356

theorem three_mul_X (r : ℕ) : 3 * X r = 2 * N r - 68 := by
  unfold X N; omega

theorem donor_Y_eq (r : ℕ) : 6561 * Y r = 4096 * N r - 98860 := by
  unfold Y N; omega

theorem Y_lt_X (r : ℕ) : Y r < X r := by unfold X Y; omega

theorem X_lt_N (r : ℕ) : X r < N r := by unfold X N; omega

theorem Y_lt_N (r : ℕ) : Y r < N r := by unfold Y N; omega


theorem x_six (r : ℕ) : T^[6] (143327232 * r + 126528148) = 6718464 * r + 5931007 := by
  have h0 : T^[0] (143327232 * r + 126528148) = 143327232 * r + 126528148 := rfl
  have h1 : T^[1] (143327232 * r + 126528148) = 71663616 * r + 63264074 := by
    rw [Function.iterate_succ_apply', h0]
    unfold T; split_ifs <;> omega
  have h2 : T^[2] (143327232 * r + 126528148) = 35831808 * r + 31632037 := by
    rw [Function.iterate_succ_apply', h1]
    unfold T; split_ifs <;> omega
  have h3 : T^[3] (143327232 * r + 126528148) = 53747712 * r + 47448056 := by
    rw [Function.iterate_succ_apply', h2]
    unfold T; split_ifs <;> omega
  have h4 : T^[4] (143327232 * r + 126528148) = 26873856 * r + 23724028 := by
    rw [Function.iterate_succ_apply', h3]
    unfold T; split_ifs <;> omega
  have h5 : T^[5] (143327232 * r + 126528148) = 13436928 * r + 11862014 := by
    rw [Function.iterate_succ_apply', h4]
    unfold T; split_ifs <;> omega
  have h6 : T^[6] (143327232 * r + 126528148) = 6718464 * r + 5931007 := by
    rw [Function.iterate_succ_apply', h5]
    unfold T; split_ifs <;> omega
  exact h6

theorem nine_x_fifteen (r : ℕ) : T^[15] (1289945088 * r + 1138753331) = 9565938 * r + 8444735 := by
  have h0 : T^[0] (1289945088 * r + 1138753331) = 1289945088 * r + 1138753331 := rfl
  have h1 : T^[1] (1289945088 * r + 1138753331) = 1934917632 * r + 1708129997 := by
    rw [Function.iterate_succ_apply', h0]
    unfold T; split_ifs <;> omega
  have h2 : T^[2] (1289945088 * r + 1138753331) = 2902376448 * r + 2562194996 := by
    rw [Function.iterate_succ_apply', h1]
    unfold T; split_ifs <;> omega
  have h3 : T^[3] (1289945088 * r + 1138753331) = 1451188224 * r + 1281097498 := by
    rw [Function.iterate_succ_apply', h2]
    unfold T; split_ifs <;> omega
  have h4 : T^[4] (1289945088 * r + 1138753331) = 725594112 * r + 640548749 := by
    rw [Function.iterate_succ_apply', h3]
    unfold T; split_ifs <;> omega
  have h5 : T^[5] (1289945088 * r + 1138753331) = 1088391168 * r + 960823124 := by
    rw [Function.iterate_succ_apply', h4]
    unfold T; split_ifs <;> omega
  have h6 : T^[6] (1289945088 * r + 1138753331) = 544195584 * r + 480411562 := by
    rw [Function.iterate_succ_apply', h5]
    unfold T; split_ifs <;> omega
  have h7 : T^[7] (1289945088 * r + 1138753331) = 272097792 * r + 240205781 := by
    rw [Function.iterate_succ_apply', h6]
    unfold T; split_ifs <;> omega
  have h8 : T^[8] (1289945088 * r + 1138753331) = 408146688 * r + 360308672 := by
    rw [Function.iterate_succ_apply', h7]
    unfold T; split_ifs <;> omega
  have h9 : T^[9] (1289945088 * r + 1138753331) = 204073344 * r + 180154336 := by
    rw [Function.iterate_succ_apply', h8]
    unfold T; split_ifs <;> omega
  have h10 : T^[10] (1289945088 * r + 1138753331) = 102036672 * r + 90077168 := by
    rw [Function.iterate_succ_apply', h9]
    unfold T; split_ifs <;> omega
  have h11 : T^[11] (1289945088 * r + 1138753331) = 51018336 * r + 45038584 := by
    rw [Function.iterate_succ_apply', h10]
    unfold T; split_ifs <;> omega
  have h12 : T^[12] (1289945088 * r + 1138753331) = 25509168 * r + 22519292 := by
    rw [Function.iterate_succ_apply', h11]
    unfold T; split_ifs <;> omega
  have h13 : T^[13] (1289945088 * r + 1138753331) = 12754584 * r + 11259646 := by
    rw [Function.iterate_succ_apply', h12]
    unfold T; split_ifs <;> omega
  have h14 : T^[14] (1289945088 * r + 1138753331) = 6377292 * r + 5629823 := by
    rw [Function.iterate_succ_apply', h13]
    unfold T; split_ifs <;> omega
  have h15 : T^[15] (1289945088 * r + 1138753331) = 9565938 * r + 8444735 := by
    rw [Function.iterate_succ_apply', h14]
    unfold T; split_ifs <;> omega
  exact h15

theorem y_twentyfour (r : ℕ) : T^[24] (134217728 * r + 118486356) = 52488 * r + 46337 := by
  have h0 : T^[0] (134217728 * r + 118486356) = 134217728 * r + 118486356 := rfl
  have h1 : T^[1] (134217728 * r + 118486356) = 67108864 * r + 59243178 := by
    rw [Function.iterate_succ_apply', h0]
    unfold T; split_ifs <;> omega
  have h2 : T^[2] (134217728 * r + 118486356) = 33554432 * r + 29621589 := by
    rw [Function.iterate_succ_apply', h1]
    unfold T; split_ifs <;> omega
  have h3 : T^[3] (134217728 * r + 118486356) = 50331648 * r + 44432384 := by
    rw [Function.iterate_succ_apply', h2]
    unfold T; split_ifs <;> omega
  have h4 : T^[4] (134217728 * r + 118486356) = 25165824 * r + 22216192 := by
    rw [Function.iterate_succ_apply', h3]
    unfold T; split_ifs <;> omega
  have h5 : T^[5] (134217728 * r + 118486356) = 12582912 * r + 11108096 := by
    rw [Function.iterate_succ_apply', h4]
    unfold T; split_ifs <;> omega
  have h6 : T^[6] (134217728 * r + 118486356) = 6291456 * r + 5554048 := by
    rw [Function.iterate_succ_apply', h5]
    unfold T; split_ifs <;> omega
  have h7 : T^[7] (134217728 * r + 118486356) = 3145728 * r + 2777024 := by
    rw [Function.iterate_succ_apply', h6]
    unfold T; split_ifs <;> omega
  have h8 : T^[8] (134217728 * r + 118486356) = 1572864 * r + 1388512 := by
    rw [Function.iterate_succ_apply', h7]
    unfold T; split_ifs <;> omega
  have h9 : T^[9] (134217728 * r + 118486356) = 786432 * r + 694256 := by
    rw [Function.iterate_succ_apply', h8]
    unfold T; split_ifs <;> omega
  have h10 : T^[10] (134217728 * r + 118486356) = 393216 * r + 347128 := by
    rw [Function.iterate_succ_apply', h9]
    unfold T; split_ifs <;> omega
  have h11 : T^[11] (134217728 * r + 118486356) = 196608 * r + 173564 := by
    rw [Function.iterate_succ_apply', h10]
    unfold T; split_ifs <;> omega
  have h12 : T^[12] (134217728 * r + 118486356) = 98304 * r + 86782 := by
    rw [Function.iterate_succ_apply', h11]
    unfold T; split_ifs <;> omega
  have h13 : T^[13] (134217728 * r + 118486356) = 49152 * r + 43391 := by
    rw [Function.iterate_succ_apply', h12]
    unfold T; split_ifs <;> omega
  have h14 : T^[14] (134217728 * r + 118486356) = 73728 * r + 65087 := by
    rw [Function.iterate_succ_apply', h13]
    unfold T; split_ifs <;> omega
  have h15 : T^[15] (134217728 * r + 118486356) = 110592 * r + 97631 := by
    rw [Function.iterate_succ_apply', h14]
    unfold T; split_ifs <;> omega
  have h16 : T^[16] (134217728 * r + 118486356) = 165888 * r + 146447 := by
    rw [Function.iterate_succ_apply', h15]
    unfold T; split_ifs <;> omega
  have h17 : T^[17] (134217728 * r + 118486356) = 248832 * r + 219671 := by
    rw [Function.iterate_succ_apply', h16]
    unfold T; split_ifs <;> omega
  have h18 : T^[18] (134217728 * r + 118486356) = 373248 * r + 329507 := by
    rw [Function.iterate_succ_apply', h17]
    unfold T; split_ifs <;> omega
  have h19 : T^[19] (134217728 * r + 118486356) = 559872 * r + 494261 := by
    rw [Function.iterate_succ_apply', h18]
    unfold T; split_ifs <;> omega
  have h20 : T^[20] (134217728 * r + 118486356) = 839808 * r + 741392 := by
    rw [Function.iterate_succ_apply', h19]
    unfold T; split_ifs <;> omega
  have h21 : T^[21] (134217728 * r + 118486356) = 419904 * r + 370696 := by
    rw [Function.iterate_succ_apply', h20]
    unfold T; split_ifs <;> omega
  have h22 : T^[22] (134217728 * r + 118486356) = 209952 * r + 185348 := by
    rw [Function.iterate_succ_apply', h21]
    unfold T; split_ifs <;> omega
  have h23 : T^[23] (134217728 * r + 118486356) = 104976 * r + 92674 := by
    rw [Function.iterate_succ_apply', h22]
    unfold T; split_ifs <;> omega
  have h24 : T^[24] (134217728 * r + 118486356) = 52488 * r + 46337 := by
    rw [Function.iterate_succ_apply', h23]
    unfold T; split_ifs <;> omega
  exact h24

theorem nine_y_twentysix (r : ℕ) : T^[26] (1207959552 * r + 1066377203) = 9565938 * r + 8444735 := by
  have h0 : T^[0] (1207959552 * r + 1066377203) = 1207959552 * r + 1066377203 := rfl
  have h1 : T^[1] (1207959552 * r + 1066377203) = 1811939328 * r + 1599565805 := by
    rw [Function.iterate_succ_apply', h0]
    unfold T; split_ifs <;> omega
  have h2 : T^[2] (1207959552 * r + 1066377203) = 2717908992 * r + 2399348708 := by
    rw [Function.iterate_succ_apply', h1]
    unfold T; split_ifs <;> omega
  have h3 : T^[3] (1207959552 * r + 1066377203) = 1358954496 * r + 1199674354 := by
    rw [Function.iterate_succ_apply', h2]
    unfold T; split_ifs <;> omega
  have h4 : T^[4] (1207959552 * r + 1066377203) = 679477248 * r + 599837177 := by
    rw [Function.iterate_succ_apply', h3]
    unfold T; split_ifs <;> omega
  have h5 : T^[5] (1207959552 * r + 1066377203) = 1019215872 * r + 899755766 := by
    rw [Function.iterate_succ_apply', h4]
    unfold T; split_ifs <;> omega
  have h6 : T^[6] (1207959552 * r + 1066377203) = 509607936 * r + 449877883 := by
    rw [Function.iterate_succ_apply', h5]
    unfold T; split_ifs <;> omega
  have h7 : T^[7] (1207959552 * r + 1066377203) = 764411904 * r + 674816825 := by
    rw [Function.iterate_succ_apply', h6]
    unfold T; split_ifs <;> omega
  have h8 : T^[8] (1207959552 * r + 1066377203) = 1146617856 * r + 1012225238 := by
    rw [Function.iterate_succ_apply', h7]
    unfold T; split_ifs <;> omega
  have h9 : T^[9] (1207959552 * r + 1066377203) = 573308928 * r + 506112619 := by
    rw [Function.iterate_succ_apply', h8]
    unfold T; split_ifs <;> omega
  have h10 : T^[10] (1207959552 * r + 1066377203) = 859963392 * r + 759168929 := by
    rw [Function.iterate_succ_apply', h9]
    unfold T; split_ifs <;> omega
  have h11 : T^[11] (1207959552 * r + 1066377203) = 1289945088 * r + 1138753394 := by
    rw [Function.iterate_succ_apply', h10]
    unfold T; split_ifs <;> omega
  have h12 : T^[12] (1207959552 * r + 1066377203) = 644972544 * r + 569376697 := by
    rw [Function.iterate_succ_apply', h11]
    unfold T; split_ifs <;> omega
  have h13 : T^[13] (1207959552 * r + 1066377203) = 967458816 * r + 854065046 := by
    rw [Function.iterate_succ_apply', h12]
    unfold T; split_ifs <;> omega
  have h14 : T^[14] (1207959552 * r + 1066377203) = 483729408 * r + 427032523 := by
    rw [Function.iterate_succ_apply', h13]
    unfold T; split_ifs <;> omega
  have h15 : T^[15] (1207959552 * r + 1066377203) = 725594112 * r + 640548785 := by
    rw [Function.iterate_succ_apply', h14]
    unfold T; split_ifs <;> omega
  have h16 : T^[16] (1207959552 * r + 1066377203) = 1088391168 * r + 960823178 := by
    rw [Function.iterate_succ_apply', h15]
    unfold T; split_ifs <;> omega
  have h17 : T^[17] (1207959552 * r + 1066377203) = 544195584 * r + 480411589 := by
    rw [Function.iterate_succ_apply', h16]
    unfold T; split_ifs <;> omega
  have h18 : T^[18] (1207959552 * r + 1066377203) = 816293376 * r + 720617384 := by
    rw [Function.iterate_succ_apply', h17]
    unfold T; split_ifs <;> omega
  have h19 : T^[19] (1207959552 * r + 1066377203) = 408146688 * r + 360308692 := by
    rw [Function.iterate_succ_apply', h18]
    unfold T; split_ifs <;> omega
  have h20 : T^[20] (1207959552 * r + 1066377203) = 204073344 * r + 180154346 := by
    rw [Function.iterate_succ_apply', h19]
    unfold T; split_ifs <;> omega
  have h21 : T^[21] (1207959552 * r + 1066377203) = 102036672 * r + 90077173 := by
    rw [Function.iterate_succ_apply', h20]
    unfold T; split_ifs <;> omega
  have h22 : T^[22] (1207959552 * r + 1066377203) = 153055008 * r + 135115760 := by
    rw [Function.iterate_succ_apply', h21]
    unfold T; split_ifs <;> omega
  have h23 : T^[23] (1207959552 * r + 1066377203) = 76527504 * r + 67557880 := by
    rw [Function.iterate_succ_apply', h22]
    unfold T; split_ifs <;> omega
  have h24 : T^[24] (1207959552 * r + 1066377203) = 38263752 * r + 33778940 := by
    rw [Function.iterate_succ_apply', h23]
    unfold T; split_ifs <;> omega
  have h25 : T^[25] (1207959552 * r + 1066377203) = 19131876 * r + 16889470 := by
    rw [Function.iterate_succ_apply', h24]
    unfold T; split_ifs <;> omega
  have h26 : T^[26] (1207959552 * r + 1066377203) = 9565938 * r + 8444735 := by
    rw [Function.iterate_succ_apply', h25]
    unfold T; split_ifs <;> omega
  exact h26

theorem x_six_eq (r : ℕ) : T^[6] (X r) = N r / 32 - 1 := by
  have h := x_six r
  have e2 : N r / 32 - 1 = 6718464 * r + 5931007 := by unfold N; omega
  rw [e2]; exact h

theorem y_twentyfour_eq (r : ℕ) : T^[24] (Y r) = N r / 4096 + 1 := by
  have h := y_twentyfour r
  have e2 : N r / 4096 + 1 = 52488 * r + 46337 := by unfold N; omega
  rw [e2]; exact h

/-- The two nine-shifted donors meet: T^[15] (9 * X r - 1) and
    T^[26] (9 * Y r - 1) agree on the whole progression. -/
theorem nine_donors_meet (r : ℕ) :
    T^[15] (9 * X r - 1) = T^[26] (9 * Y r - 1) := by
  have h1 := nine_x_fifteen r
  have h2 := nine_y_twentysix r
  have e1 : 9 * X r - 1 = 1289945088 * r + 1138753331 := by unfold X; omega
  have e2 : 9 * Y r - 1 = 1207959552 * r + 1066377203 := by unfold Y; omega
  rw [e1, e2, h1, h2]

end CollatzConjecture.Mersenne729DonorCore
