import Mathlib

/-!
Lagged helper family at the centre -494.
Source part `lean-0533dfc4bdde`, note `n-1fa22e3332` §2.
Shortcut map `T` on ℤ (emod/ediv). For every `t : ℤ`,
`b = -494 + 4831838208 t`, `c = -296 + 2902376448 t`:
`T^[29] b = T^[14] c = -37 + 387420489 t` and
`T^[20] (9b-1) = T^[5] (9c-1) = -2248 + 22039921152 t`.
Also `b % 576 = 82`, `c % 9 = 1`, and for `t ≥ 1`,
`0 < c ∧ c < b`. Every intermediate affine coefficient
of `t` is even, so parity is that of the constant term;
all constants exact-verified by independent recomputation.
Exclusion content: every row-82-mod-576 caller in this
family has a strictly smaller helper meeting both arms;
rank comparison and covering every Source h remain open.
Neither open Collatz step is discharged.
-/

namespace CollatzConjecture.LaggedHelper494

def T : ℤ → ℤ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2

theorem T_even_affine {A B t : ℤ} (hA : ∃ a, A = 2 * a)
    (hB : ∃ b, B = 2 * b) : T (A + B * t) = A / 2 + (B / 2) * t := by
  obtain ⟨a, rfl⟩ := hA
  obtain ⟨b, rfl⟩ := hB
  simp only [T]
  have hmod : (2 * a + 2 * b * t) % 2 = 0 := by
    rw [show (2 * a + 2 * b * t) = 2 * (a + b * t) by ring]
    exact Int.mul_emod_right 2 _
  rw [if_pos hmod]
  have hdiv : (2 * a + 2 * b * t) / 2 = a + b * t := by
    rw [show (2 * a + 2 * b * t) = 2 * (a + b * t) by ring]
    exact Int.mul_ediv_cancel_left _ (by norm_num)
  rw [hdiv, Int.mul_ediv_cancel_left a (by norm_num : (2 : ℤ) ≠ 0),
    Int.mul_ediv_cancel_left b (by norm_num : (2 : ℤ) ≠ 0)]

theorem T_odd_affine {A B t : ℤ} (hA : ∃ a, A = 2 * a + 1)
    (hB : ∃ b, B = 2 * b) :
    T (A + B * t) = (3 * A + 1) / 2 + (3 * B / 2) * t := by
  obtain ⟨a, rfl⟩ := hA
  obtain ⟨b, rfl⟩ := hB
  simp only [T]
  have hmod : (2 * a + 1 + 2 * b * t) % 2 = 1 := by
    rw [show (2 * a + 1 + 2 * b * t) = 1 + 2 * (a + b * t) by ring,
      Int.add_mul_emod_self_left]
    norm_num
  rw [if_neg (by rw [hmod]; norm_num)]
  have hdiv : (3 * (2 * a + 1 + 2 * b * t) + 1) / 2 = 3 * a + 2 + 3 * b * t := by
    rw [show (3 * (2 * a + 1 + 2 * b * t) + 1) = 2 * (3 * a + 2 + 3 * b * t) by ring]
    exact Int.mul_ediv_cancel_left _ (by norm_num)
  have hdiv2 : (3 * (2 * a + 1) + 1) / 2 = 3 * a + 2 := by
    rw [show (3 * (2 * a + 1) + 1) = 2 * (3 * a + 2) by ring]
    exact Int.mul_ediv_cancel_left _ (by norm_num)
  have hdiv3 : 3 * (2 * b) / 2 = 3 * b := by
    rw [show (3 * (2 * b)) = 2 * (3 * b) by ring]
    exact Int.mul_ediv_cancel_left _ (by norm_num)
  rw [hdiv, hdiv2, hdiv3]

theorem iter_b (t : ℤ) : T^[ 29] (-494 + 4831838208 * t) = (-37 + 387420489 * t) := by
  have h0 : T^[0] (-494 + 4831838208 * t) = (-494 + 4831838208 * t) := by simp only [Function.iterate_zero_apply]
  have h1 : T^[ 1] (-494 + 4831838208 * t) = (-247 + 2415919104 * t) := by
    rw [Function.iterate_succ_apply', h0]
    have := T_even_affine (A := (-494 : ℤ)) (B := (4831838208 : ℤ)) (t := t) ⟨-247, by norm_num⟩ ⟨2415919104, by norm_num⟩
    convert this using 1 <;> norm_num <;> ring
  have h2 : T^[ 2] (-494 + 4831838208 * t) = (-370 + 3623878656 * t) := by
    rw [Function.iterate_succ_apply', h1]
    have := T_odd_affine (A := (-247 : ℤ)) (B := (2415919104 : ℤ)) (t := t) ⟨-124, by norm_num⟩ ⟨1207959552, by norm_num⟩
    convert this using 1 <;> norm_num <;> ring
  have h3 : T^[ 3] (-494 + 4831838208 * t) = (-185 + 1811939328 * t) := by
    rw [Function.iterate_succ_apply', h2]
    have := T_even_affine (A := (-370 : ℤ)) (B := (3623878656 : ℤ)) (t := t) ⟨-185, by norm_num⟩ ⟨1811939328, by norm_num⟩
    convert this using 1 <;> norm_num <;> ring
  have h4 : T^[ 4] (-494 + 4831838208 * t) = (-277 + 2717908992 * t) := by
    rw [Function.iterate_succ_apply', h3]
    have := T_odd_affine (A := (-185 : ℤ)) (B := (1811939328 : ℤ)) (t := t) ⟨-93, by norm_num⟩ ⟨905969664, by norm_num⟩
    convert this using 1 <;> norm_num <;> ring
  have h5 : T^[ 5] (-494 + 4831838208 * t) = (-415 + 4076863488 * t) := by
    rw [Function.iterate_succ_apply', h4]
    have := T_odd_affine (A := (-277 : ℤ)) (B := (2717908992 : ℤ)) (t := t) ⟨-139, by norm_num⟩ ⟨1358954496, by norm_num⟩
    convert this using 1 <;> norm_num <;> ring
  have h6 : T^[ 6] (-494 + 4831838208 * t) = (-622 + 6115295232 * t) := by
    rw [Function.iterate_succ_apply', h5]
    have := T_odd_affine (A := (-415 : ℤ)) (B := (4076863488 : ℤ)) (t := t) ⟨-208, by norm_num⟩ ⟨2038431744, by norm_num⟩
    convert this using 1 <;> norm_num <;> ring
  have h7 : T^[ 7] (-494 + 4831838208 * t) = (-311 + 3057647616 * t) := by
    rw [Function.iterate_succ_apply', h6]
    have := T_even_affine (A := (-622 : ℤ)) (B := (6115295232 : ℤ)) (t := t) ⟨-311, by norm_num⟩ ⟨3057647616, by norm_num⟩
    convert this using 1 <;> norm_num <;> ring
  have h8 : T^[ 8] (-494 + 4831838208 * t) = (-466 + 4586471424 * t) := by
    rw [Function.iterate_succ_apply', h7]
    have := T_odd_affine (A := (-311 : ℤ)) (B := (3057647616 : ℤ)) (t := t) ⟨-156, by norm_num⟩ ⟨1528823808, by norm_num⟩
    convert this using 1 <;> norm_num <;> ring
  have h9 : T^[ 9] (-494 + 4831838208 * t) = (-233 + 2293235712 * t) := by
    rw [Function.iterate_succ_apply', h8]
    have := T_even_affine (A := (-466 : ℤ)) (B := (4586471424 : ℤ)) (t := t) ⟨-233, by norm_num⟩ ⟨2293235712, by norm_num⟩
    convert this using 1 <;> norm_num <;> ring
  have h10 : T^[ 10] (-494 + 4831838208 * t) = (-349 + 3439853568 * t) := by
    rw [Function.iterate_succ_apply', h9]
    have := T_odd_affine (A := (-233 : ℤ)) (B := (2293235712 : ℤ)) (t := t) ⟨-117, by norm_num⟩ ⟨1146617856, by norm_num⟩
    convert this using 1 <;> norm_num <;> ring
  have h11 : T^[ 11] (-494 + 4831838208 * t) = (-523 + 5159780352 * t) := by
    rw [Function.iterate_succ_apply', h10]
    have := T_odd_affine (A := (-349 : ℤ)) (B := (3439853568 : ℤ)) (t := t) ⟨-175, by norm_num⟩ ⟨1719926784, by norm_num⟩
    convert this using 1 <;> norm_num <;> ring
  have h12 : T^[ 12] (-494 + 4831838208 * t) = (-784 + 7739670528 * t) := by
    rw [Function.iterate_succ_apply', h11]
    have := T_odd_affine (A := (-523 : ℤ)) (B := (5159780352 : ℤ)) (t := t) ⟨-262, by norm_num⟩ ⟨2579890176, by norm_num⟩
    convert this using 1 <;> norm_num <;> ring
  have h13 : T^[ 13] (-494 + 4831838208 * t) = (-392 + 3869835264 * t) := by
    rw [Function.iterate_succ_apply', h12]
    have := T_even_affine (A := (-784 : ℤ)) (B := (7739670528 : ℤ)) (t := t) ⟨-392, by norm_num⟩ ⟨3869835264, by norm_num⟩
    convert this using 1 <;> norm_num <;> ring
  have h14 : T^[ 14] (-494 + 4831838208 * t) = (-196 + 1934917632 * t) := by
    rw [Function.iterate_succ_apply', h13]
    have := T_even_affine (A := (-392 : ℤ)) (B := (3869835264 : ℤ)) (t := t) ⟨-196, by norm_num⟩ ⟨1934917632, by norm_num⟩
    convert this using 1 <;> norm_num <;> ring
  have h15 : T^[ 15] (-494 + 4831838208 * t) = (-98 + 967458816 * t) := by
    rw [Function.iterate_succ_apply', h14]
    have := T_even_affine (A := (-196 : ℤ)) (B := (1934917632 : ℤ)) (t := t) ⟨-98, by norm_num⟩ ⟨967458816, by norm_num⟩
    convert this using 1 <;> norm_num <;> ring
  have h16 : T^[ 16] (-494 + 4831838208 * t) = (-49 + 483729408 * t) := by
    rw [Function.iterate_succ_apply', h15]
    have := T_even_affine (A := (-98 : ℤ)) (B := (967458816 : ℤ)) (t := t) ⟨-49, by norm_num⟩ ⟨483729408, by norm_num⟩
    convert this using 1 <;> norm_num <;> ring
  have h17 : T^[ 17] (-494 + 4831838208 * t) = (-73 + 725594112 * t) := by
    rw [Function.iterate_succ_apply', h16]
    have := T_odd_affine (A := (-49 : ℤ)) (B := (483729408 : ℤ)) (t := t) ⟨-25, by norm_num⟩ ⟨241864704, by norm_num⟩
    convert this using 1 <;> norm_num <;> ring
  have h18 : T^[ 18] (-494 + 4831838208 * t) = (-109 + 1088391168 * t) := by
    rw [Function.iterate_succ_apply', h17]
    have := T_odd_affine (A := (-73 : ℤ)) (B := (725594112 : ℤ)) (t := t) ⟨-37, by norm_num⟩ ⟨362797056, by norm_num⟩
    convert this using 1 <;> norm_num <;> ring
  have h19 : T^[ 19] (-494 + 4831838208 * t) = (-163 + 1632586752 * t) := by
    rw [Function.iterate_succ_apply', h18]
    have := T_odd_affine (A := (-109 : ℤ)) (B := (1088391168 : ℤ)) (t := t) ⟨-55, by norm_num⟩ ⟨544195584, by norm_num⟩
    convert this using 1 <;> norm_num <;> ring
  have h20 : T^[ 20] (-494 + 4831838208 * t) = (-244 + 2448880128 * t) := by
    rw [Function.iterate_succ_apply', h19]
    have := T_odd_affine (A := (-163 : ℤ)) (B := (1632586752 : ℤ)) (t := t) ⟨-82, by norm_num⟩ ⟨816293376, by norm_num⟩
    convert this using 1 <;> norm_num <;> ring
  have h21 : T^[ 21] (-494 + 4831838208 * t) = (-122 + 1224440064 * t) := by
    rw [Function.iterate_succ_apply', h20]
    have := T_even_affine (A := (-244 : ℤ)) (B := (2448880128 : ℤ)) (t := t) ⟨-122, by norm_num⟩ ⟨1224440064, by norm_num⟩
    convert this using 1 <;> norm_num <;> ring
  have h22 : T^[ 22] (-494 + 4831838208 * t) = (-61 + 612220032 * t) := by
    rw [Function.iterate_succ_apply', h21]
    have := T_even_affine (A := (-122 : ℤ)) (B := (1224440064 : ℤ)) (t := t) ⟨-61, by norm_num⟩ ⟨612220032, by norm_num⟩
    convert this using 1 <;> norm_num <;> ring
  have h23 : T^[ 23] (-494 + 4831838208 * t) = (-91 + 918330048 * t) := by
    rw [Function.iterate_succ_apply', h22]
    have := T_odd_affine (A := (-61 : ℤ)) (B := (612220032 : ℤ)) (t := t) ⟨-31, by norm_num⟩ ⟨306110016, by norm_num⟩
    convert this using 1 <;> norm_num <;> ring
  have h24 : T^[ 24] (-494 + 4831838208 * t) = (-136 + 1377495072 * t) := by
    rw [Function.iterate_succ_apply', h23]
    have := T_odd_affine (A := (-91 : ℤ)) (B := (918330048 : ℤ)) (t := t) ⟨-46, by norm_num⟩ ⟨459165024, by norm_num⟩
    convert this using 1 <;> norm_num <;> ring
  have h25 : T^[ 25] (-494 + 4831838208 * t) = (-68 + 688747536 * t) := by
    rw [Function.iterate_succ_apply', h24]
    have := T_even_affine (A := (-136 : ℤ)) (B := (1377495072 : ℤ)) (t := t) ⟨-68, by norm_num⟩ ⟨688747536, by norm_num⟩
    convert this using 1 <;> norm_num <;> ring
  have h26 : T^[ 26] (-494 + 4831838208 * t) = (-34 + 344373768 * t) := by
    rw [Function.iterate_succ_apply', h25]
    have := T_even_affine (A := (-68 : ℤ)) (B := (688747536 : ℤ)) (t := t) ⟨-34, by norm_num⟩ ⟨344373768, by norm_num⟩
    convert this using 1 <;> norm_num <;> ring
  have h27 : T^[ 27] (-494 + 4831838208 * t) = (-17 + 172186884 * t) := by
    rw [Function.iterate_succ_apply', h26]
    have := T_even_affine (A := (-34 : ℤ)) (B := (344373768 : ℤ)) (t := t) ⟨-17, by norm_num⟩ ⟨172186884, by norm_num⟩
    convert this using 1 <;> norm_num <;> ring
  have h28 : T^[ 28] (-494 + 4831838208 * t) = (-25 + 258280326 * t) := by
    rw [Function.iterate_succ_apply', h27]
    have := T_odd_affine (A := (-17 : ℤ)) (B := (172186884 : ℤ)) (t := t) ⟨-9, by norm_num⟩ ⟨86093442, by norm_num⟩
    convert this using 1 <;> norm_num <;> ring
  have h29 : T^[ 29] (-494 + 4831838208 * t) = (-37 + 387420489 * t) := by
    rw [Function.iterate_succ_apply', h28]
    have := T_odd_affine (A := (-25 : ℤ)) (B := (258280326 : ℤ)) (t := t) ⟨-13, by norm_num⟩ ⟨129140163, by norm_num⟩
    convert this using 1 <;> norm_num <;> ring
  exact h29

theorem iter_c (t : ℤ) : T^[ 14] (-296 + 2902376448 * t) = (-37 + 387420489 * t) := by
  have h0 : T^[0] (-296 + 2902376448 * t) = (-296 + 2902376448 * t) := by simp only [Function.iterate_zero_apply]
  have h1 : T^[ 1] (-296 + 2902376448 * t) = (-148 + 1451188224 * t) := by
    rw [Function.iterate_succ_apply', h0]
    have := T_even_affine (A := (-296 : ℤ)) (B := (2902376448 : ℤ)) (t := t) ⟨-148, by norm_num⟩ ⟨1451188224, by norm_num⟩
    convert this using 1 <;> norm_num <;> ring
  have h2 : T^[ 2] (-296 + 2902376448 * t) = (-74 + 725594112 * t) := by
    rw [Function.iterate_succ_apply', h1]
    have := T_even_affine (A := (-148 : ℤ)) (B := (1451188224 : ℤ)) (t := t) ⟨-74, by norm_num⟩ ⟨725594112, by norm_num⟩
    convert this using 1 <;> norm_num <;> ring
  have h3 : T^[ 3] (-296 + 2902376448 * t) = (-37 + 362797056 * t) := by
    rw [Function.iterate_succ_apply', h2]
    have := T_even_affine (A := (-74 : ℤ)) (B := (725594112 : ℤ)) (t := t) ⟨-37, by norm_num⟩ ⟨362797056, by norm_num⟩
    convert this using 1 <;> norm_num <;> ring
  have h4 : T^[ 4] (-296 + 2902376448 * t) = (-55 + 544195584 * t) := by
    rw [Function.iterate_succ_apply', h3]
    have := T_odd_affine (A := (-37 : ℤ)) (B := (362797056 : ℤ)) (t := t) ⟨-19, by norm_num⟩ ⟨181398528, by norm_num⟩
    convert this using 1 <;> norm_num <;> ring
  have h5 : T^[ 5] (-296 + 2902376448 * t) = (-82 + 816293376 * t) := by
    rw [Function.iterate_succ_apply', h4]
    have := T_odd_affine (A := (-55 : ℤ)) (B := (544195584 : ℤ)) (t := t) ⟨-28, by norm_num⟩ ⟨272097792, by norm_num⟩
    convert this using 1 <;> norm_num <;> ring
  have h6 : T^[ 6] (-296 + 2902376448 * t) = (-41 + 408146688 * t) := by
    rw [Function.iterate_succ_apply', h5]
    have := T_even_affine (A := (-82 : ℤ)) (B := (816293376 : ℤ)) (t := t) ⟨-41, by norm_num⟩ ⟨408146688, by norm_num⟩
    convert this using 1 <;> norm_num <;> ring
  have h7 : T^[ 7] (-296 + 2902376448 * t) = (-61 + 612220032 * t) := by
    rw [Function.iterate_succ_apply', h6]
    have := T_odd_affine (A := (-41 : ℤ)) (B := (408146688 : ℤ)) (t := t) ⟨-21, by norm_num⟩ ⟨204073344, by norm_num⟩
    convert this using 1 <;> norm_num <;> ring
  have h8 : T^[ 8] (-296 + 2902376448 * t) = (-91 + 918330048 * t) := by
    rw [Function.iterate_succ_apply', h7]
    have := T_odd_affine (A := (-61 : ℤ)) (B := (612220032 : ℤ)) (t := t) ⟨-31, by norm_num⟩ ⟨306110016, by norm_num⟩
    convert this using 1 <;> norm_num <;> ring
  have h9 : T^[ 9] (-296 + 2902376448 * t) = (-136 + 1377495072 * t) := by
    rw [Function.iterate_succ_apply', h8]
    have := T_odd_affine (A := (-91 : ℤ)) (B := (918330048 : ℤ)) (t := t) ⟨-46, by norm_num⟩ ⟨459165024, by norm_num⟩
    convert this using 1 <;> norm_num <;> ring
  have h10 : T^[ 10] (-296 + 2902376448 * t) = (-68 + 688747536 * t) := by
    rw [Function.iterate_succ_apply', h9]
    have := T_even_affine (A := (-136 : ℤ)) (B := (1377495072 : ℤ)) (t := t) ⟨-68, by norm_num⟩ ⟨688747536, by norm_num⟩
    convert this using 1 <;> norm_num <;> ring
  have h11 : T^[ 11] (-296 + 2902376448 * t) = (-34 + 344373768 * t) := by
    rw [Function.iterate_succ_apply', h10]
    have := T_even_affine (A := (-68 : ℤ)) (B := (688747536 : ℤ)) (t := t) ⟨-34, by norm_num⟩ ⟨344373768, by norm_num⟩
    convert this using 1 <;> norm_num <;> ring
  have h12 : T^[ 12] (-296 + 2902376448 * t) = (-17 + 172186884 * t) := by
    rw [Function.iterate_succ_apply', h11]
    have := T_even_affine (A := (-34 : ℤ)) (B := (344373768 : ℤ)) (t := t) ⟨-17, by norm_num⟩ ⟨172186884, by norm_num⟩
    convert this using 1 <;> norm_num <;> ring
  have h13 : T^[ 13] (-296 + 2902376448 * t) = (-25 + 258280326 * t) := by
    rw [Function.iterate_succ_apply', h12]
    have := T_odd_affine (A := (-17 : ℤ)) (B := (172186884 : ℤ)) (t := t) ⟨-9, by norm_num⟩ ⟨86093442, by norm_num⟩
    convert this using 1 <;> norm_num <;> ring
  have h14 : T^[ 14] (-296 + 2902376448 * t) = (-37 + 387420489 * t) := by
    rw [Function.iterate_succ_apply', h13]
    have := T_odd_affine (A := (-25 : ℤ)) (B := (258280326 : ℤ)) (t := t) ⟨-13, by norm_num⟩ ⟨129140163, by norm_num⟩
    convert this using 1 <;> norm_num <;> ring
  exact h14

theorem iter_b9 (t : ℤ) : T^[ 20] (9 * (-494 + 4831838208 * t) - 1) = (-2248 + 22039921152 * t) := by
  have h0 : T^[0] (9 * (-494 + 4831838208 * t) - 1) = (-4447 + 43486543872 * t) := by simp only [Function.iterate_zero_apply]; ring
  have h1 : T^[ 1] (9 * (-494 + 4831838208 * t) - 1) = (-6670 + 65229815808 * t) := by
    rw [Function.iterate_succ_apply', h0]
    have := T_odd_affine (A := (-4447 : ℤ)) (B := (43486543872 : ℤ)) (t := t) ⟨-2224, by norm_num⟩ ⟨21743271936, by norm_num⟩
    convert this using 1 <;> norm_num <;> ring
  have h2 : T^[ 2] (9 * (-494 + 4831838208 * t) - 1) = (-3335 + 32614907904 * t) := by
    rw [Function.iterate_succ_apply', h1]
    have := T_even_affine (A := (-6670 : ℤ)) (B := (65229815808 : ℤ)) (t := t) ⟨-3335, by norm_num⟩ ⟨32614907904, by norm_num⟩
    convert this using 1 <;> norm_num <;> ring
  have h3 : T^[ 3] (9 * (-494 + 4831838208 * t) - 1) = (-5002 + 48922361856 * t) := by
    rw [Function.iterate_succ_apply', h2]
    have := T_odd_affine (A := (-3335 : ℤ)) (B := (32614907904 : ℤ)) (t := t) ⟨-1668, by norm_num⟩ ⟨16307453952, by norm_num⟩
    convert this using 1 <;> norm_num <;> ring
  have h4 : T^[ 4] (9 * (-494 + 4831838208 * t) - 1) = (-2501 + 24461180928 * t) := by
    rw [Function.iterate_succ_apply', h3]
    have := T_even_affine (A := (-5002 : ℤ)) (B := (48922361856 : ℤ)) (t := t) ⟨-2501, by norm_num⟩ ⟨24461180928, by norm_num⟩
    convert this using 1 <;> norm_num <;> ring
  have h5 : T^[ 5] (9 * (-494 + 4831838208 * t) - 1) = (-3751 + 36691771392 * t) := by
    rw [Function.iterate_succ_apply', h4]
    have := T_odd_affine (A := (-2501 : ℤ)) (B := (24461180928 : ℤ)) (t := t) ⟨-1251, by norm_num⟩ ⟨12230590464, by norm_num⟩
    convert this using 1 <;> norm_num <;> ring
  have h6 : T^[ 6] (9 * (-494 + 4831838208 * t) - 1) = (-5626 + 55037657088 * t) := by
    rw [Function.iterate_succ_apply', h5]
    have := T_odd_affine (A := (-3751 : ℤ)) (B := (36691771392 : ℤ)) (t := t) ⟨-1876, by norm_num⟩ ⟨18345885696, by norm_num⟩
    convert this using 1 <;> norm_num <;> ring
  have h7 : T^[ 7] (9 * (-494 + 4831838208 * t) - 1) = (-2813 + 27518828544 * t) := by
    rw [Function.iterate_succ_apply', h6]
    have := T_even_affine (A := (-5626 : ℤ)) (B := (55037657088 : ℤ)) (t := t) ⟨-2813, by norm_num⟩ ⟨27518828544, by norm_num⟩
    convert this using 1 <;> norm_num <;> ring
  have h8 : T^[ 8] (9 * (-494 + 4831838208 * t) - 1) = (-4219 + 41278242816 * t) := by
    rw [Function.iterate_succ_apply', h7]
    have := T_odd_affine (A := (-2813 : ℤ)) (B := (27518828544 : ℤ)) (t := t) ⟨-1407, by norm_num⟩ ⟨13759414272, by norm_num⟩
    convert this using 1 <;> norm_num <;> ring
  have h9 : T^[ 9] (9 * (-494 + 4831838208 * t) - 1) = (-6328 + 61917364224 * t) := by
    rw [Function.iterate_succ_apply', h8]
    have := T_odd_affine (A := (-4219 : ℤ)) (B := (41278242816 : ℤ)) (t := t) ⟨-2110, by norm_num⟩ ⟨20639121408, by norm_num⟩
    convert this using 1 <;> norm_num <;> ring
  have h10 : T^[ 10] (9 * (-494 + 4831838208 * t) - 1) = (-3164 + 30958682112 * t) := by
    rw [Function.iterate_succ_apply', h9]
    have := T_even_affine (A := (-6328 : ℤ)) (B := (61917364224 : ℤ)) (t := t) ⟨-3164, by norm_num⟩ ⟨30958682112, by norm_num⟩
    convert this using 1 <;> norm_num <;> ring
  have h11 : T^[ 11] (9 * (-494 + 4831838208 * t) - 1) = (-1582 + 15479341056 * t) := by
    rw [Function.iterate_succ_apply', h10]
    have := T_even_affine (A := (-3164 : ℤ)) (B := (30958682112 : ℤ)) (t := t) ⟨-1582, by norm_num⟩ ⟨15479341056, by norm_num⟩
    convert this using 1 <;> norm_num <;> ring
  have h12 : T^[ 12] (9 * (-494 + 4831838208 * t) - 1) = (-791 + 7739670528 * t) := by
    rw [Function.iterate_succ_apply', h11]
    have := T_even_affine (A := (-1582 : ℤ)) (B := (15479341056 : ℤ)) (t := t) ⟨-791, by norm_num⟩ ⟨7739670528, by norm_num⟩
    convert this using 1 <;> norm_num <;> ring
  have h13 : T^[ 13] (9 * (-494 + 4831838208 * t) - 1) = (-1186 + 11609505792 * t) := by
    rw [Function.iterate_succ_apply', h12]
    have := T_odd_affine (A := (-791 : ℤ)) (B := (7739670528 : ℤ)) (t := t) ⟨-396, by norm_num⟩ ⟨3869835264, by norm_num⟩
    convert this using 1 <;> norm_num <;> ring
  have h14 : T^[ 14] (9 * (-494 + 4831838208 * t) - 1) = (-593 + 5804752896 * t) := by
    rw [Function.iterate_succ_apply', h13]
    have := T_even_affine (A := (-1186 : ℤ)) (B := (11609505792 : ℤ)) (t := t) ⟨-593, by norm_num⟩ ⟨5804752896, by norm_num⟩
    convert this using 1 <;> norm_num <;> ring
  have h15 : T^[ 15] (9 * (-494 + 4831838208 * t) - 1) = (-889 + 8707129344 * t) := by
    rw [Function.iterate_succ_apply', h14]
    have := T_odd_affine (A := (-593 : ℤ)) (B := (5804752896 : ℤ)) (t := t) ⟨-297, by norm_num⟩ ⟨2902376448, by norm_num⟩
    convert this using 1 <;> norm_num <;> ring
  have h16 : T^[ 16] (9 * (-494 + 4831838208 * t) - 1) = (-1333 + 13060694016 * t) := by
    rw [Function.iterate_succ_apply', h15]
    have := T_odd_affine (A := (-889 : ℤ)) (B := (8707129344 : ℤ)) (t := t) ⟨-445, by norm_num⟩ ⟨4353564672, by norm_num⟩
    convert this using 1 <;> norm_num <;> ring
  have h17 : T^[ 17] (9 * (-494 + 4831838208 * t) - 1) = (-1999 + 19591041024 * t) := by
    rw [Function.iterate_succ_apply', h16]
    have := T_odd_affine (A := (-1333 : ℤ)) (B := (13060694016 : ℤ)) (t := t) ⟨-667, by norm_num⟩ ⟨6530347008, by norm_num⟩
    convert this using 1 <;> norm_num <;> ring
  have h18 : T^[ 18] (9 * (-494 + 4831838208 * t) - 1) = (-2998 + 29386561536 * t) := by
    rw [Function.iterate_succ_apply', h17]
    have := T_odd_affine (A := (-1999 : ℤ)) (B := (19591041024 : ℤ)) (t := t) ⟨-1000, by norm_num⟩ ⟨9795520512, by norm_num⟩
    convert this using 1 <;> norm_num <;> ring
  have h19 : T^[ 19] (9 * (-494 + 4831838208 * t) - 1) = (-1499 + 14693280768 * t) := by
    rw [Function.iterate_succ_apply', h18]
    have := T_even_affine (A := (-2998 : ℤ)) (B := (29386561536 : ℤ)) (t := t) ⟨-1499, by norm_num⟩ ⟨14693280768, by norm_num⟩
    convert this using 1 <;> norm_num <;> ring
  have h20 : T^[ 20] (9 * (-494 + 4831838208 * t) - 1) = (-2248 + 22039921152 * t) := by
    rw [Function.iterate_succ_apply', h19]
    have := T_odd_affine (A := (-1499 : ℤ)) (B := (14693280768 : ℤ)) (t := t) ⟨-750, by norm_num⟩ ⟨7346640384, by norm_num⟩
    convert this using 1 <;> norm_num <;> ring
  exact h20

theorem iter_c9 (t : ℤ) : T^[ 5] (9 * (-296 + 2902376448 * t) - 1) = (-2248 + 22039921152 * t) := by
  have h0 : T^[0] (9 * (-296 + 2902376448 * t) - 1) = (-2665 + 26121388032 * t) := by simp only [Function.iterate_zero_apply]; ring
  have h1 : T^[ 1] (9 * (-296 + 2902376448 * t) - 1) = (-3997 + 39182082048 * t) := by
    rw [Function.iterate_succ_apply', h0]
    have := T_odd_affine (A := (-2665 : ℤ)) (B := (26121388032 : ℤ)) (t := t) ⟨-1333, by norm_num⟩ ⟨13060694016, by norm_num⟩
    convert this using 1 <;> norm_num <;> ring
  have h2 : T^[ 2] (9 * (-296 + 2902376448 * t) - 1) = (-5995 + 58773123072 * t) := by
    rw [Function.iterate_succ_apply', h1]
    have := T_odd_affine (A := (-3997 : ℤ)) (B := (39182082048 : ℤ)) (t := t) ⟨-1999, by norm_num⟩ ⟨19591041024, by norm_num⟩
    convert this using 1 <;> norm_num <;> ring
  have h3 : T^[ 3] (9 * (-296 + 2902376448 * t) - 1) = (-8992 + 88159684608 * t) := by
    rw [Function.iterate_succ_apply', h2]
    have := T_odd_affine (A := (-5995 : ℤ)) (B := (58773123072 : ℤ)) (t := t) ⟨-2998, by norm_num⟩ ⟨29386561536, by norm_num⟩
    convert this using 1 <;> norm_num <;> ring
  have h4 : T^[ 4] (9 * (-296 + 2902376448 * t) - 1) = (-4496 + 44079842304 * t) := by
    rw [Function.iterate_succ_apply', h3]
    have := T_even_affine (A := (-8992 : ℤ)) (B := (88159684608 : ℤ)) (t := t) ⟨-4496, by norm_num⟩ ⟨44079842304, by norm_num⟩
    convert this using 1 <;> norm_num <;> ring
  have h5 : T^[ 5] (9 * (-296 + 2902376448 * t) - 1) = (-2248 + 22039921152 * t) := by
    rw [Function.iterate_succ_apply', h4]
    have := T_even_affine (A := (-4496 : ℤ)) (B := (44079842304 : ℤ)) (t := t) ⟨-2248, by norm_num⟩ ⟨22039921152, by norm_num⟩
    convert this using 1 <;> norm_num <;> ring
  exact h5

theorem lagged_helper (t : ℤ) :
    (T^[29] (-494 + 4831838208 * t) = -37 + 387420489 * t) ∧
    (T^[14] (-296 + 2902376448 * t) = -37 + 387420489 * t) ∧
    (T^[20] (9 * (-494 + 4831838208 * t) - 1) =
      -2248 + 22039921152 * t) ∧
    (T^[5] (9 * (-296 + 2902376448 * t) - 1) =
      -2248 + 22039921152 * t) ∧
    ((-494 + 4831838208 * t) % 576 = 82) ∧
    ((-296 + 2902376448 * t) % 9 = 1) := by
  refine ⟨iter_b t, iter_c t, iter_b9 t, iter_c9 t, by omega, by omega⟩

theorem helper_lt (t : ℤ) (ht : 1 ≤ t) :
    0 < -296 + 2902376448 * t ∧
    -296 + 2902376448 * t < -494 + 4831838208 * t := by
  constructor <;> omega

end CollatzConjecture.LaggedHelper494
