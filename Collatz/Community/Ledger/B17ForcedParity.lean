import Mathlib

/-! B17 forced parity to step 11 (delegate lean-28db74cc826b;
source n-8cbed7d4b3 profile + thinking-d low-bit note).
Shortcut map T x = x/2 if x even, (3x+1)/2 if x odd. Both arms have
even slope at each of the first 11 steps, so parities are forced and
T^11 is affine in w with the stated forms; step-11 parity is 1+w
mod 2 on both arms and arm2 = 3*arm1 - 2. -/

namespace CollatzConjecture.B17ForcedParity

/-- Shortcut Collatz map. -/
def T (x : ℤ) : ℤ :=
  if Even x then x / 2 else (3 * x + 1) / 2

theorem T_even {x : ℤ} (hx : Even x) : T x = x / 2 := if_pos hx

theorem T_odd {x : ℤ} (hx : Odd x) : T x = (3 * x + 1) / 2 :=
  if_neg (Int.not_even_iff_odd.mpr hx)

/-- One forced step on an affine form `a + b * w` with `b` even and
`a` even. -/
theorem T_affine_even {a b w : ℤ} (hb : Even b) (ha : Even a) :
    T (a + b * w) = a / 2 + (b / 2) * w := by
  have heven : Even (a + b * w) := ha.add (hb.mul_right w)
  rw [T_even heven]
  obtain ⟨s, hs⟩ := ha
  obtain ⟨t, ht⟩ := hb
  have h1 : a / 2 = s := by omega
  have h2 : b / 2 = t := by omega
  rw [h1, h2]
  have hfact : a + b * w = 2 * (s + t * w) := by
    rw [hs, ht]; ring
  rw [hfact]
  omega

/-- One forced step on an affine form `a + b * w` with `b` even and
`a` odd. -/
theorem T_affine_odd {a b w : ℤ} (hb : Even b) (ha : Odd a) :
    T (a + b * w) = (3 * a + 1) / 2 + (3 * b / 2) * w := by
  have hodd : Odd (a + b * w) := ha.add_even (hb.mul_right w)
  rw [T_odd hodd]
  obtain ⟨s, hs⟩ := ha
  obtain ⟨t, ht⟩ := hb
  have h1 : (3 * a + 1) / 2 = 3 * s + 2 := by omega
  have h2 : 3 * b / 2 = 3 * t := by omega
  rw [h1, h2]
  have hfact : 3 * (a + b * w) + 1 = 2 * (3 * s + 2 + 3 * t * w) := by
    rw [hs, ht]; ring
  rw [hfact]
  omega

/-- arm1: `T^11 (1442098 + 4478976 * w) = 171109 + 531441 * w`. -/
theorem arm1 (w : ℤ) :
    T^[11] (1442098 + 4478976 * w) = 171109 + 531441 * w := by
  have h0 : T (1442098 + 4478976 * w) = 721049 + 2239488 * w := by
    rw [T_affine_even (a := 1442098) (b := 4478976) (by norm_num) (by norm_num)]
    omega
  have h1 : T (721049 + 2239488 * w) = 1081574 + 3359232 * w := by
    rw [T_affine_odd (a := 721049) (b := 2239488) (by norm_num) (by norm_num)]
    omega
  have h2 : T (1081574 + 3359232 * w) = 540787 + 1679616 * w := by
    rw [T_affine_even (a := 1081574) (b := 3359232) (by norm_num) (by norm_num)]
    omega
  have h3 : T (540787 + 1679616 * w) = 811181 + 2519424 * w := by
    rw [T_affine_odd (a := 540787) (b := 1679616) (by norm_num) (by norm_num)]
    omega
  have h4 : T (811181 + 2519424 * w) = 1216772 + 3779136 * w := by
    rw [T_affine_odd (a := 811181) (b := 2519424) (by norm_num) (by norm_num)]
    omega
  have h5 : T (1216772 + 3779136 * w) = 608386 + 1889568 * w := by
    rw [T_affine_even (a := 1216772) (b := 3779136) (by norm_num) (by norm_num)]
    omega
  have h6 : T (608386 + 1889568 * w) = 304193 + 944784 * w := by
    rw [T_affine_even (a := 608386) (b := 1889568) (by norm_num) (by norm_num)]
    omega
  have h7 : T (304193 + 944784 * w) = 456290 + 1417176 * w := by
    rw [T_affine_odd (a := 304193) (b := 944784) (by norm_num) (by norm_num)]
    omega
  have h8 : T (456290 + 1417176 * w) = 228145 + 708588 * w := by
    rw [T_affine_even (a := 456290) (b := 1417176) (by norm_num) (by norm_num)]
    omega
  have h9 : T (228145 + 708588 * w) = 342218 + 1062882 * w := by
    rw [T_affine_odd (a := 228145) (b := 708588) (by norm_num) (by norm_num)]
    omega
  have h10 : T (342218 + 1062882 * w) = 171109 + 531441 * w := by
    rw [T_affine_even (a := 342218) (b := 1062882) (by norm_num) (by norm_num)]
    omega
  rw [Function.iterate_succ_apply, h0,
    Function.iterate_succ_apply, h1,
    Function.iterate_succ_apply, h2,
    Function.iterate_succ_apply, h3,
    Function.iterate_succ_apply, h4,
    Function.iterate_succ_apply, h5,
    Function.iterate_succ_apply, h6,
    Function.iterate_succ_apply, h7,
    Function.iterate_succ_apply, h8,
    Function.iterate_succ_apply, h9,
    Function.iterate_succ_apply, h10]
  simp

/-- arm2: `T^11 (12978881 + 40310784 * w) = 513325 + 1594323 * w`. -/
theorem arm2 (w : ℤ) :
    T^[11] (12978881 + 40310784 * w) = 513325 + 1594323 * w := by
  have h0 : T (12978881 + 40310784 * w) = 19468322 + 60466176 * w := by
    rw [T_affine_odd (a := 12978881) (b := 40310784) (by norm_num) (by norm_num)]
    omega
  have h1 : T (19468322 + 60466176 * w) = 9734161 + 30233088 * w := by
    rw [T_affine_even (a := 19468322) (b := 60466176) (by norm_num) (by norm_num)]
    omega
  have h2 : T (9734161 + 30233088 * w) = 14601242 + 45349632 * w := by
    rw [T_affine_odd (a := 9734161) (b := 30233088) (by norm_num) (by norm_num)]
    omega
  have h3 : T (14601242 + 45349632 * w) = 7300621 + 22674816 * w := by
    rw [T_affine_even (a := 14601242) (b := 45349632) (by norm_num) (by norm_num)]
    omega
  have h4 : T (7300621 + 22674816 * w) = 10950932 + 34012224 * w := by
    rw [T_affine_odd (a := 7300621) (b := 22674816) (by norm_num) (by norm_num)]
    omega
  have h5 : T (10950932 + 34012224 * w) = 5475466 + 17006112 * w := by
    rw [T_affine_even (a := 10950932) (b := 34012224) (by norm_num) (by norm_num)]
    omega
  have h6 : T (5475466 + 17006112 * w) = 2737733 + 8503056 * w := by
    rw [T_affine_even (a := 5475466) (b := 17006112) (by norm_num) (by norm_num)]
    omega
  have h7 : T (2737733 + 8503056 * w) = 4106600 + 12754584 * w := by
    rw [T_affine_odd (a := 2737733) (b := 8503056) (by norm_num) (by norm_num)]
    omega
  have h8 : T (4106600 + 12754584 * w) = 2053300 + 6377292 * w := by
    rw [T_affine_even (a := 4106600) (b := 12754584) (by norm_num) (by norm_num)]
    omega
  have h9 : T (2053300 + 6377292 * w) = 1026650 + 3188646 * w := by
    rw [T_affine_even (a := 2053300) (b := 6377292) (by norm_num) (by norm_num)]
    omega
  have h10 : T (1026650 + 3188646 * w) = 513325 + 1594323 * w := by
    rw [T_affine_even (a := 1026650) (b := 3188646) (by norm_num) (by norm_num)]
    omega
  rw [Function.iterate_succ_apply, h0,
    Function.iterate_succ_apply, h1,
    Function.iterate_succ_apply, h2,
    Function.iterate_succ_apply, h3,
    Function.iterate_succ_apply, h4,
    Function.iterate_succ_apply, h5,
    Function.iterate_succ_apply, h6,
    Function.iterate_succ_apply, h7,
    Function.iterate_succ_apply, h8,
    Function.iterate_succ_apply, h9,
    Function.iterate_succ_apply, h10]
  simp

/-- Step-11 parity on both arms equals `1 + w` mod 2. -/
theorem arm1_parity (w : ℤ) :
    (171109 + 531441 * w) % 2 = (1 + w) % 2 := by omega

theorem arm2_parity (w : ℤ) :
    (513325 + 1594323 * w) % 2 = (1 + w) % 2 := by omega

/-- Arm 2 step-11 value is `3 * arm1 - 2`. -/
theorem arm2_eq (w : ℤ) :
    513325 + 1594323 * w = 3 * (171109 + 531441 * w) - 2 := by ring

#print axioms arm1
#print axioms arm2
#print axioms arm1_parity
#print axioms arm2_parity
#print axioms arm2_eq

end CollatzConjecture.B17ForcedParity
