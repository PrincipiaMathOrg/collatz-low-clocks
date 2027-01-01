import Mathlib

namespace CollatzConjecture.B17D7Merging

/-! B17 D7 adjacent-pair affine clock forms and X/X+4 merging classes
(delegate lean-d2b274b70ee3, source note n-caf182db73, script
audit/verify_thinking_d_b17_adjacent.py; exact mirror
audit/verify_lean_d_b17_d7_merging.py ALL PASS).

AUDIT CORRECTION to delegate part (3) as stated: the class r = 108
mod 256 does NOT merge within 13 steps for all class members
(w = 620 first merges at step 156). It is dropped here and the
counterexample is proved below; the remaining 20 classes merge in
at most 8 steps. Delegate part (1) (Shield catalogue reflection)
is NOT proved in this file and remains open on the part. -/

/-- Shortcut Collatz step, as in the source scripts. -/
def T (x : ℕ) : ℕ := if x % 2 = 1 then (3 * x + 1) / 2 else x / 2

def bForm (w : ℕ) : ℕ := 3111415570 + 9663676416 * w
def d7Form (w : ℕ) : ℕ := 777854098 + 2415919104 * w
def xForm (w : ℕ) : ℕ := 13859761 + 43046721 * w

theorem T_affine_even {a b t : ℕ} (ha : a % 2 = 0) (hb : b % 2 = 0) :
    T (a + b * t) = a / 2 + (b / 2) * t := by
  obtain ⟨a', rfl⟩ : ∃ a', a = 2 * a' := ⟨a / 2, by omega⟩
  obtain ⟨b', rfl⟩ : ∃ b', b = 2 * b' := ⟨b / 2, by omega⟩
  unfold T
  have hpar : (2 * a' + 2 * b' * t) % 2 = 0 := by
    rw [show 2 * a' + 2 * b' * t = 2 * (a' + b' * t) from by ring]
    omega
  rw [ite_eq_right (by omega : ¬ (2 * a' + 2 * b' * t) % 2 = 1)]
  rw [show 2 * a' + 2 * b' * t = 2 * (a' + b' * t) from by ring,
    Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]
  simp [Nat.mul_div_cancel_left]

theorem T_affine_odd {a b t : ℕ} (ha : a % 2 = 1) (hb : b % 2 = 0) :
    T (a + b * t) = (3 * a + 1) / 2 + (3 * b / 2) * t := by
  obtain ⟨a', rfl⟩ : ∃ a', a = 2 * a' + 1 := ⟨a / 2, by omega⟩
  obtain ⟨b', rfl⟩ : ∃ b', b = 2 * b' := ⟨b / 2, by omega⟩
  unfold T
  have hpar : (2 * a' + 1 + 2 * b' * t) % 2 = 1 := by
    rw [show 2 * a' + 1 + 2 * b' * t = 2 * (a' + b' * t) + 1 from by ring]
    omega
  rw [ite_eq_left hpar]
  rw [show 3 * (2 * a' + 1 + 2 * b' * t) + 1 = 2 * (3 * a' + 2 + 3 * b' * t) from by ring,
    Nat.mul_div_cancel_left _ (by norm_num : 0 < 2),
    show 3 * (2 * a' + 1) + 1 = 2 * (3 * a' + 2) from by ring,
    Nat.mul_div_cancel_left _ (by norm_num : 0 < 2),
    show 3 * (2 * b') = 2 * (3 * b') from by ring,
    Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]

theorem d7_between (w : ℕ) :
    1442098 + 4478976 * w < d7Form w ∧ d7Form w < bForm w := by
  unfold d7Form bForm
  constructor <;> omega


theorem b_clock (w : ℕ) : T^[30] (bForm w) = 1539974 + 4782969 * w := by
  unfold bForm
  have h0 : T (3111415570 + 9663676416 * w) = 1555707785 + 4831838208 * w :=
    T_affine_even (by norm_num) (by norm_num)
  have h1 : T (1555707785 + 4831838208 * w) = 2333561678 + 7247757312 * w :=
    T_affine_odd (by norm_num) (by norm_num)
  have h2 : T (2333561678 + 7247757312 * w) = 1166780839 + 3623878656 * w :=
    T_affine_even (by norm_num) (by norm_num)
  have h3 : T (1166780839 + 3623878656 * w) = 1750171259 + 5435817984 * w :=
    T_affine_odd (by norm_num) (by norm_num)
  have h4 : T (1750171259 + 5435817984 * w) = 2625256889 + 8153726976 * w :=
    T_affine_odd (by norm_num) (by norm_num)
  have h5 : T (2625256889 + 8153726976 * w) = 3937885334 + 12230590464 * w :=
    T_affine_odd (by norm_num) (by norm_num)
  have h6 : T (3937885334 + 12230590464 * w) = 1968942667 + 6115295232 * w :=
    T_affine_even (by norm_num) (by norm_num)
  have h7 : T (1968942667 + 6115295232 * w) = 2953414001 + 9172942848 * w :=
    T_affine_odd (by norm_num) (by norm_num)
  have h8 : T (2953414001 + 9172942848 * w) = 4430121002 + 13759414272 * w :=
    T_affine_odd (by norm_num) (by norm_num)
  have h9 : T (4430121002 + 13759414272 * w) = 2215060501 + 6879707136 * w :=
    T_affine_even (by norm_num) (by norm_num)
  have h10 : T (2215060501 + 6879707136 * w) = 3322590752 + 10319560704 * w :=
    T_affine_odd (by norm_num) (by norm_num)
  have h11 : T (3322590752 + 10319560704 * w) = 1661295376 + 5159780352 * w :=
    T_affine_even (by norm_num) (by norm_num)
  have h12 : T (1661295376 + 5159780352 * w) = 830647688 + 2579890176 * w :=
    T_affine_even (by norm_num) (by norm_num)
  have h13 : T (830647688 + 2579890176 * w) = 415323844 + 1289945088 * w :=
    T_affine_even (by norm_num) (by norm_num)
  have h14 : T (415323844 + 1289945088 * w) = 207661922 + 644972544 * w :=
    T_affine_even (by norm_num) (by norm_num)
  have h15 : T (207661922 + 644972544 * w) = 103830961 + 322486272 * w :=
    T_affine_even (by norm_num) (by norm_num)
  have h16 : T (103830961 + 322486272 * w) = 155746442 + 483729408 * w :=
    T_affine_odd (by norm_num) (by norm_num)
  have h17 : T (155746442 + 483729408 * w) = 77873221 + 241864704 * w :=
    T_affine_even (by norm_num) (by norm_num)
  have h18 : T (77873221 + 241864704 * w) = 116809832 + 362797056 * w :=
    T_affine_odd (by norm_num) (by norm_num)
  have h19 : T (116809832 + 362797056 * w) = 58404916 + 181398528 * w :=
    T_affine_even (by norm_num) (by norm_num)
  have h20 : T (58404916 + 181398528 * w) = 29202458 + 90699264 * w :=
    T_affine_even (by norm_num) (by norm_num)
  have h21 : T (29202458 + 90699264 * w) = 14601229 + 45349632 * w :=
    T_affine_even (by norm_num) (by norm_num)
  have h22 : T (14601229 + 45349632 * w) = 21901844 + 68024448 * w :=
    T_affine_odd (by norm_num) (by norm_num)
  have h23 : T (21901844 + 68024448 * w) = 10950922 + 34012224 * w :=
    T_affine_even (by norm_num) (by norm_num)
  have h24 : T (10950922 + 34012224 * w) = 5475461 + 17006112 * w :=
    T_affine_even (by norm_num) (by norm_num)
  have h25 : T (5475461 + 17006112 * w) = 8213192 + 25509168 * w :=
    T_affine_odd (by norm_num) (by norm_num)
  have h26 : T (8213192 + 25509168 * w) = 4106596 + 12754584 * w :=
    T_affine_even (by norm_num) (by norm_num)
  have h27 : T (4106596 + 12754584 * w) = 2053298 + 6377292 * w :=
    T_affine_even (by norm_num) (by norm_num)
  have h28 : T (2053298 + 6377292 * w) = 1026649 + 3188646 * w :=
    T_affine_even (by norm_num) (by norm_num)
  have h29 : T (1026649 + 3188646 * w) = 1539974 + 4782969 * w :=
    T_affine_odd (by norm_num) (by norm_num)
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29]

theorem d7_clock (w : ℕ) : T^[28] (d7Form w) = 1539974 + 4782969 * w := by
  unfold d7Form
  have h0 : T (777854098 + 2415919104 * w) = 388927049 + 1207959552 * w :=
    T_affine_even (by norm_num) (by norm_num)
  have h1 : T (388927049 + 1207959552 * w) = 583390574 + 1811939328 * w :=
    T_affine_odd (by norm_num) (by norm_num)
  have h2 : T (583390574 + 1811939328 * w) = 291695287 + 905969664 * w :=
    T_affine_even (by norm_num) (by norm_num)
  have h3 : T (291695287 + 905969664 * w) = 437542931 + 1358954496 * w :=
    T_affine_odd (by norm_num) (by norm_num)
  have h4 : T (437542931 + 1358954496 * w) = 656314397 + 2038431744 * w :=
    T_affine_odd (by norm_num) (by norm_num)
  have h5 : T (656314397 + 2038431744 * w) = 984471596 + 3057647616 * w :=
    T_affine_odd (by norm_num) (by norm_num)
  have h6 : T (984471596 + 3057647616 * w) = 492235798 + 1528823808 * w :=
    T_affine_even (by norm_num) (by norm_num)
  have h7 : T (492235798 + 1528823808 * w) = 246117899 + 764411904 * w :=
    T_affine_even (by norm_num) (by norm_num)
  have h8 : T (246117899 + 764411904 * w) = 369176849 + 1146617856 * w :=
    T_affine_odd (by norm_num) (by norm_num)
  have h9 : T (369176849 + 1146617856 * w) = 553765274 + 1719926784 * w :=
    T_affine_odd (by norm_num) (by norm_num)
  have h10 : T (553765274 + 1719926784 * w) = 276882637 + 859963392 * w :=
    T_affine_even (by norm_num) (by norm_num)
  have h11 : T (276882637 + 859963392 * w) = 415323956 + 1289945088 * w :=
    T_affine_odd (by norm_num) (by norm_num)
  have h12 : T (415323956 + 1289945088 * w) = 207661978 + 644972544 * w :=
    T_affine_even (by norm_num) (by norm_num)
  have h13 : T (207661978 + 644972544 * w) = 103830989 + 322486272 * w :=
    T_affine_even (by norm_num) (by norm_num)
  have h14 : T (103830989 + 322486272 * w) = 155746484 + 483729408 * w :=
    T_affine_odd (by norm_num) (by norm_num)
  have h15 : T (155746484 + 483729408 * w) = 77873242 + 241864704 * w :=
    T_affine_even (by norm_num) (by norm_num)
  have h16 : T (77873242 + 241864704 * w) = 38936621 + 120932352 * w :=
    T_affine_even (by norm_num) (by norm_num)
  have h17 : T (38936621 + 120932352 * w) = 58404932 + 181398528 * w :=
    T_affine_odd (by norm_num) (by norm_num)
  have h18 : T (58404932 + 181398528 * w) = 29202466 + 90699264 * w :=
    T_affine_even (by norm_num) (by norm_num)
  have h19 : T (29202466 + 90699264 * w) = 14601233 + 45349632 * w :=
    T_affine_even (by norm_num) (by norm_num)
  have h20 : T (14601233 + 45349632 * w) = 21901850 + 68024448 * w :=
    T_affine_odd (by norm_num) (by norm_num)
  have h21 : T (21901850 + 68024448 * w) = 10950925 + 34012224 * w :=
    T_affine_even (by norm_num) (by norm_num)
  have h22 : T (10950925 + 34012224 * w) = 16426388 + 51018336 * w :=
    T_affine_odd (by norm_num) (by norm_num)
  have h23 : T (16426388 + 51018336 * w) = 8213194 + 25509168 * w :=
    T_affine_even (by norm_num) (by norm_num)
  have h24 : T (8213194 + 25509168 * w) = 4106597 + 12754584 * w :=
    T_affine_even (by norm_num) (by norm_num)
  have h25 : T (4106597 + 12754584 * w) = 6159896 + 19131876 * w :=
    T_affine_odd (by norm_num) (by norm_num)
  have h26 : T (6159896 + 19131876 * w) = 3079948 + 9565938 * w :=
    T_affine_even (by norm_num) (by norm_num)
  have h27 : T (3079948 + 9565938 * w) = 1539974 + 4782969 * w :=
    T_affine_even (by norm_num) (by norm_num)
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27]

theorem b_upper_clock (w : ℕ) : T^[30] (9 * bForm w - 1) = xForm w := by
  have e : 9 * bForm w - 1 = 28002740129 + 86973087744 * w := by unfold bForm; omega
  rw [e]
  have h0 : T (28002740129 + 86973087744 * w) = 42004110194 + 130459631616 * w :=
    T_affine_odd (by norm_num) (by norm_num)
  have h1 : T (42004110194 + 130459631616 * w) = 21002055097 + 65229815808 * w :=
    T_affine_even (by norm_num) (by norm_num)
  have h2 : T (21002055097 + 65229815808 * w) = 31503082646 + 97844723712 * w :=
    T_affine_odd (by norm_num) (by norm_num)
  have h3 : T (31503082646 + 97844723712 * w) = 15751541323 + 48922361856 * w :=
    T_affine_even (by norm_num) (by norm_num)
  have h4 : T (15751541323 + 48922361856 * w) = 23627311985 + 73383542784 * w :=
    T_affine_odd (by norm_num) (by norm_num)
  have h5 : T (23627311985 + 73383542784 * w) = 35440967978 + 110075314176 * w :=
    T_affine_odd (by norm_num) (by norm_num)
  have h6 : T (35440967978 + 110075314176 * w) = 17720483989 + 55037657088 * w :=
    T_affine_even (by norm_num) (by norm_num)
  have h7 : T (17720483989 + 55037657088 * w) = 26580725984 + 82556485632 * w :=
    T_affine_odd (by norm_num) (by norm_num)
  have h8 : T (26580725984 + 82556485632 * w) = 13290362992 + 41278242816 * w :=
    T_affine_even (by norm_num) (by norm_num)
  have h9 : T (13290362992 + 41278242816 * w) = 6645181496 + 20639121408 * w :=
    T_affine_even (by norm_num) (by norm_num)
  have h10 : T (6645181496 + 20639121408 * w) = 3322590748 + 10319560704 * w :=
    T_affine_even (by norm_num) (by norm_num)
  have h11 : T (3322590748 + 10319560704 * w) = 1661295374 + 5159780352 * w :=
    T_affine_even (by norm_num) (by norm_num)
  have h12 : T (1661295374 + 5159780352 * w) = 830647687 + 2579890176 * w :=
    T_affine_even (by norm_num) (by norm_num)
  have h13 : T (830647687 + 2579890176 * w) = 1245971531 + 3869835264 * w :=
    T_affine_odd (by norm_num) (by norm_num)
  have h14 : T (1245971531 + 3869835264 * w) = 1868957297 + 5804752896 * w :=
    T_affine_odd (by norm_num) (by norm_num)
  have h15 : T (1868957297 + 5804752896 * w) = 2803435946 + 8707129344 * w :=
    T_affine_odd (by norm_num) (by norm_num)
  have h16 : T (2803435946 + 8707129344 * w) = 1401717973 + 4353564672 * w :=
    T_affine_even (by norm_num) (by norm_num)
  have h17 : T (1401717973 + 4353564672 * w) = 2102576960 + 6530347008 * w :=
    T_affine_odd (by norm_num) (by norm_num)
  have h18 : T (2102576960 + 6530347008 * w) = 1051288480 + 3265173504 * w :=
    T_affine_even (by norm_num) (by norm_num)
  have h19 : T (1051288480 + 3265173504 * w) = 525644240 + 1632586752 * w :=
    T_affine_even (by norm_num) (by norm_num)
  have h20 : T (525644240 + 1632586752 * w) = 262822120 + 816293376 * w :=
    T_affine_even (by norm_num) (by norm_num)
  have h21 : T (262822120 + 816293376 * w) = 131411060 + 408146688 * w :=
    T_affine_even (by norm_num) (by norm_num)
  have h22 : T (131411060 + 408146688 * w) = 65705530 + 204073344 * w :=
    T_affine_even (by norm_num) (by norm_num)
  have h23 : T (65705530 + 204073344 * w) = 32852765 + 102036672 * w :=
    T_affine_even (by norm_num) (by norm_num)
  have h24 : T (32852765 + 102036672 * w) = 49279148 + 153055008 * w :=
    T_affine_odd (by norm_num) (by norm_num)
  have h25 : T (49279148 + 153055008 * w) = 24639574 + 76527504 * w :=
    T_affine_even (by norm_num) (by norm_num)
  have h26 : T (24639574 + 76527504 * w) = 12319787 + 38263752 * w :=
    T_affine_even (by norm_num) (by norm_num)
  have h27 : T (12319787 + 38263752 * w) = 18479681 + 57395628 * w :=
    T_affine_odd (by norm_num) (by norm_num)
  have h28 : T (18479681 + 57395628 * w) = 27719522 + 86093442 * w :=
    T_affine_odd (by norm_num) (by norm_num)
  have h29 : T (27719522 + 86093442 * w) = 13859761 + 43046721 * w :=
    T_affine_even (by norm_num) (by norm_num)
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29]
  unfold xForm
  ring

theorem d7_upper_clock (w : ℕ) : T^[28] (9 * d7Form w - 1) = xForm w + 4 := by
  have e : 9 * d7Form w - 1 = 7000686881 + 21743271936 * w := by unfold d7Form; omega
  rw [e]
  have h0 : T (7000686881 + 21743271936 * w) = 10501030322 + 32614907904 * w :=
    T_affine_odd (by norm_num) (by norm_num)
  have h1 : T (10501030322 + 32614907904 * w) = 5250515161 + 16307453952 * w :=
    T_affine_even (by norm_num) (by norm_num)
  have h2 : T (5250515161 + 16307453952 * w) = 7875772742 + 24461180928 * w :=
    T_affine_odd (by norm_num) (by norm_num)
  have h3 : T (7875772742 + 24461180928 * w) = 3937886371 + 12230590464 * w :=
    T_affine_even (by norm_num) (by norm_num)
  have h4 : T (3937886371 + 12230590464 * w) = 5906829557 + 18345885696 * w :=
    T_affine_odd (by norm_num) (by norm_num)
  have h5 : T (5906829557 + 18345885696 * w) = 8860244336 + 27518828544 * w :=
    T_affine_odd (by norm_num) (by norm_num)
  have h6 : T (8860244336 + 27518828544 * w) = 4430122168 + 13759414272 * w :=
    T_affine_even (by norm_num) (by norm_num)
  have h7 : T (4430122168 + 13759414272 * w) = 2215061084 + 6879707136 * w :=
    T_affine_even (by norm_num) (by norm_num)
  have h8 : T (2215061084 + 6879707136 * w) = 1107530542 + 3439853568 * w :=
    T_affine_even (by norm_num) (by norm_num)
  have h9 : T (1107530542 + 3439853568 * w) = 553765271 + 1719926784 * w :=
    T_affine_even (by norm_num) (by norm_num)
  have h10 : T (553765271 + 1719926784 * w) = 830647907 + 2579890176 * w :=
    T_affine_odd (by norm_num) (by norm_num)
  have h11 : T (830647907 + 2579890176 * w) = 1245971861 + 3869835264 * w :=
    T_affine_odd (by norm_num) (by norm_num)
  have h12 : T (1245971861 + 3869835264 * w) = 1868957792 + 5804752896 * w :=
    T_affine_odd (by norm_num) (by norm_num)
  have h13 : T (1868957792 + 5804752896 * w) = 934478896 + 2902376448 * w :=
    T_affine_even (by norm_num) (by norm_num)
  have h14 : T (934478896 + 2902376448 * w) = 467239448 + 1451188224 * w :=
    T_affine_even (by norm_num) (by norm_num)
  have h15 : T (467239448 + 1451188224 * w) = 233619724 + 725594112 * w :=
    T_affine_even (by norm_num) (by norm_num)
  have h16 : T (233619724 + 725594112 * w) = 116809862 + 362797056 * w :=
    T_affine_even (by norm_num) (by norm_num)
  have h17 : T (116809862 + 362797056 * w) = 58404931 + 181398528 * w :=
    T_affine_even (by norm_num) (by norm_num)
  have h18 : T (58404931 + 181398528 * w) = 87607397 + 272097792 * w :=
    T_affine_odd (by norm_num) (by norm_num)
  have h19 : T (87607397 + 272097792 * w) = 131411096 + 408146688 * w :=
    T_affine_odd (by norm_num) (by norm_num)
  have h20 : T (131411096 + 408146688 * w) = 65705548 + 204073344 * w :=
    T_affine_even (by norm_num) (by norm_num)
  have h21 : T (65705548 + 204073344 * w) = 32852774 + 102036672 * w :=
    T_affine_even (by norm_num) (by norm_num)
  have h22 : T (32852774 + 102036672 * w) = 16426387 + 51018336 * w :=
    T_affine_even (by norm_num) (by norm_num)
  have h23 : T (16426387 + 51018336 * w) = 24639581 + 76527504 * w :=
    T_affine_odd (by norm_num) (by norm_num)
  have h24 : T (24639581 + 76527504 * w) = 36959372 + 114791256 * w :=
    T_affine_odd (by norm_num) (by norm_num)
  have h25 : T (36959372 + 114791256 * w) = 18479686 + 57395628 * w :=
    T_affine_even (by norm_num) (by norm_num)
  have h26 : T (18479686 + 57395628 * w) = 9239843 + 28697814 * w :=
    T_affine_even (by norm_num) (by norm_num)
  have h27 : T (9239843 + 28697814 * w) = 13859765 + 43046721 * w :=
    T_affine_odd (by norm_num) (by norm_num)
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27]
  unfold xForm
  omega

theorem clocks_meet (w : ℕ) :
    T^[30] (bForm w) = T^[28] (d7Form w) ∧
    T^[30] (9 * bForm w - 1) = xForm w ∧
    T^[28] (9 * d7Form w - 1) = xForm w + 4 :=
  ⟨by rw [b_clock, d7_clock], b_upper_clock w, d7_upper_clock w⟩


/-- Corrected merging classes: 20 of the 21 delegated classes
(r = 108 dropped, see counterexample below); each merges in at
most 8 synchronous shortcut steps, as affine forms in t. -/
theorem merging_of_mem {r t : ℕ}
    (hr : r ∈ [23, 31, 35, 63, 67, 87, 92, 95, 103, 113, 127, 151, 159, 163, 191, 199, 215, 223, 231, 255]) :
    ∃ k ≤ 13, T^[k] (xForm (r + 256 * t)) = T^[k] (xForm (r + 256 * t) + 4) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨6, by norm_num, ?_⟩
    have e1 : xForm (23 + 256 * t) = 1003934344 + 11019960576 * t := by unfold xForm; ring
    have e2 : xForm (23 + 256 * t) + 4 = 1003934348 + 11019960576 * t := by unfold xForm; ring
    rw [e2, e1]
    have ha0 : T (1003934344 + 11019960576 * t) = 501967172 + 5509980288 * t :=
      T_affine_even (by norm_num) (by norm_num)
    have ha1 : T (501967172 + 5509980288 * t) = 250983586 + 2754990144 * t :=
      T_affine_even (by norm_num) (by norm_num)
    have ha2 : T (250983586 + 2754990144 * t) = 125491793 + 1377495072 * t :=
      T_affine_even (by norm_num) (by norm_num)
    have ha3 : T (125491793 + 1377495072 * t) = 188237690 + 2066242608 * t :=
      T_affine_odd (by norm_num) (by norm_num)
    have ha4 : T (188237690 + 2066242608 * t) = 94118845 + 1033121304 * t :=
      T_affine_even (by norm_num) (by norm_num)
    have ha5 : T (94118845 + 1033121304 * t) = 141178268 + 1549681956 * t :=
      T_affine_odd (by norm_num) (by norm_num)
    have hb0 : T (1003934348 + 11019960576 * t) = 501967174 + 5509980288 * t :=
      T_affine_even (by norm_num) (by norm_num)
    have hb1 : T (501967174 + 5509980288 * t) = 250983587 + 2754990144 * t :=
      T_affine_even (by norm_num) (by norm_num)
    have hb2 : T (250983587 + 2754990144 * t) = 376475381 + 4132485216 * t :=
      T_affine_odd (by norm_num) (by norm_num)
    have hb3 : T (376475381 + 4132485216 * t) = 564713072 + 6198727824 * t :=
      T_affine_odd (by norm_num) (by norm_num)
    have hb4 : T (564713072 + 6198727824 * t) = 282356536 + 3099363912 * t :=
      T_affine_even (by norm_num) (by norm_num)
    have hb5 : T (282356536 + 3099363912 * t) = 141178268 + 1549681956 * t :=
      T_affine_even (by norm_num) (by norm_num)
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [ha0, ha1, ha2, ha3, ha4, ha5, hb0, hb1, hb2, hb3, hb4, hb5]
  · refine ⟨5, by norm_num, ?_⟩
    have e1 : xForm (31 + 256 * t) = 1348308112 + 11019960576 * t := by unfold xForm; ring
    have e2 : xForm (31 + 256 * t) + 4 = 1348308116 + 11019960576 * t := by unfold xForm; ring
    rw [e2, e1]
    have ha0 : T (1348308112 + 11019960576 * t) = 674154056 + 5509980288 * t :=
      T_affine_even (by norm_num) (by norm_num)
    have ha1 : T (674154056 + 5509980288 * t) = 337077028 + 2754990144 * t :=
      T_affine_even (by norm_num) (by norm_num)
    have ha2 : T (337077028 + 2754990144 * t) = 168538514 + 1377495072 * t :=
      T_affine_even (by norm_num) (by norm_num)
    have ha3 : T (168538514 + 1377495072 * t) = 84269257 + 688747536 * t :=
      T_affine_even (by norm_num) (by norm_num)
    have ha4 : T (84269257 + 688747536 * t) = 126403886 + 1033121304 * t :=
      T_affine_odd (by norm_num) (by norm_num)
    have hb0 : T (1348308116 + 11019960576 * t) = 674154058 + 5509980288 * t :=
      T_affine_even (by norm_num) (by norm_num)
    have hb1 : T (674154058 + 5509980288 * t) = 337077029 + 2754990144 * t :=
      T_affine_even (by norm_num) (by norm_num)
    have hb2 : T (337077029 + 2754990144 * t) = 505615544 + 4132485216 * t :=
      T_affine_odd (by norm_num) (by norm_num)
    have hb3 : T (505615544 + 4132485216 * t) = 252807772 + 2066242608 * t :=
      T_affine_even (by norm_num) (by norm_num)
    have hb4 : T (252807772 + 2066242608 * t) = 126403886 + 1033121304 * t :=
      T_affine_even (by norm_num) (by norm_num)
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [ha0, ha1, ha2, ha3, ha4, hb0, hb1, hb2, hb3, hb4]
  · refine ⟨7, by norm_num, ?_⟩
    have e1 : xForm (35 + 256 * t) = 1520494996 + 11019960576 * t := by unfold xForm; ring
    have e2 : xForm (35 + 256 * t) + 4 = 1520495000 + 11019960576 * t := by unfold xForm; ring
    rw [e2, e1]
    have ha0 : T (1520494996 + 11019960576 * t) = 760247498 + 5509980288 * t :=
      T_affine_even (by norm_num) (by norm_num)
    have ha1 : T (760247498 + 5509980288 * t) = 380123749 + 2754990144 * t :=
      T_affine_even (by norm_num) (by norm_num)
    have ha2 : T (380123749 + 2754990144 * t) = 570185624 + 4132485216 * t :=
      T_affine_odd (by norm_num) (by norm_num)
    have ha3 : T (570185624 + 4132485216 * t) = 285092812 + 2066242608 * t :=
      T_affine_even (by norm_num) (by norm_num)
    have ha4 : T (285092812 + 2066242608 * t) = 142546406 + 1033121304 * t :=
      T_affine_even (by norm_num) (by norm_num)
    have ha5 : T (142546406 + 1033121304 * t) = 71273203 + 516560652 * t :=
      T_affine_even (by norm_num) (by norm_num)
    have ha6 : T (71273203 + 516560652 * t) = 106909805 + 774840978 * t :=
      T_affine_odd (by norm_num) (by norm_num)
    have hb0 : T (1520495000 + 11019960576 * t) = 760247500 + 5509980288 * t :=
      T_affine_even (by norm_num) (by norm_num)
    have hb1 : T (760247500 + 5509980288 * t) = 380123750 + 2754990144 * t :=
      T_affine_even (by norm_num) (by norm_num)
    have hb2 : T (380123750 + 2754990144 * t) = 190061875 + 1377495072 * t :=
      T_affine_even (by norm_num) (by norm_num)
    have hb3 : T (190061875 + 1377495072 * t) = 285092813 + 2066242608 * t :=
      T_affine_odd (by norm_num) (by norm_num)
    have hb4 : T (285092813 + 2066242608 * t) = 427639220 + 3099363912 * t :=
      T_affine_odd (by norm_num) (by norm_num)
    have hb5 : T (427639220 + 3099363912 * t) = 213819610 + 1549681956 * t :=
      T_affine_even (by norm_num) (by norm_num)
    have hb6 : T (213819610 + 1549681956 * t) = 106909805 + 774840978 * t :=
      T_affine_even (by norm_num) (by norm_num)
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [ha0, ha1, ha2, ha3, ha4, ha5, ha6, hb0, hb1, hb2, hb3, hb4, hb5, hb6]
  · refine ⟨5, by norm_num, ?_⟩
    have e1 : xForm (63 + 256 * t) = 2725803184 + 11019960576 * t := by unfold xForm; ring
    have e2 : xForm (63 + 256 * t) + 4 = 2725803188 + 11019960576 * t := by unfold xForm; ring
    rw [e2, e1]
    have ha0 : T (2725803184 + 11019960576 * t) = 1362901592 + 5509980288 * t :=
      T_affine_even (by norm_num) (by norm_num)
    have ha1 : T (1362901592 + 5509980288 * t) = 681450796 + 2754990144 * t :=
      T_affine_even (by norm_num) (by norm_num)
    have ha2 : T (681450796 + 2754990144 * t) = 340725398 + 1377495072 * t :=
      T_affine_even (by norm_num) (by norm_num)
    have ha3 : T (340725398 + 1377495072 * t) = 170362699 + 688747536 * t :=
      T_affine_even (by norm_num) (by norm_num)
    have ha4 : T (170362699 + 688747536 * t) = 255544049 + 1033121304 * t :=
      T_affine_odd (by norm_num) (by norm_num)
    have hb0 : T (2725803188 + 11019960576 * t) = 1362901594 + 5509980288 * t :=
      T_affine_even (by norm_num) (by norm_num)
    have hb1 : T (1362901594 + 5509980288 * t) = 681450797 + 2754990144 * t :=
      T_affine_even (by norm_num) (by norm_num)
    have hb2 : T (681450797 + 2754990144 * t) = 1022176196 + 4132485216 * t :=
      T_affine_odd (by norm_num) (by norm_num)
    have hb3 : T (1022176196 + 4132485216 * t) = 511088098 + 2066242608 * t :=
      T_affine_even (by norm_num) (by norm_num)
    have hb4 : T (511088098 + 2066242608 * t) = 255544049 + 1033121304 * t :=
      T_affine_even (by norm_num) (by norm_num)
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [ha0, ha1, ha2, ha3, ha4, hb0, hb1, hb2, hb3, hb4]
  · refine ⟨8, by norm_num, ?_⟩
    have e1 : xForm (67 + 256 * t) = 2897990068 + 11019960576 * t := by unfold xForm; ring
    have e2 : xForm (67 + 256 * t) + 4 = 2897990072 + 11019960576 * t := by unfold xForm; ring
    rw [e2, e1]
    have ha0 : T (2897990068 + 11019960576 * t) = 1448995034 + 5509980288 * t :=
      T_affine_even (by norm_num) (by norm_num)
    have ha1 : T (1448995034 + 5509980288 * t) = 724497517 + 2754990144 * t :=
      T_affine_even (by norm_num) (by norm_num)
    have ha2 : T (724497517 + 2754990144 * t) = 1086746276 + 4132485216 * t :=
      T_affine_odd (by norm_num) (by norm_num)
    have ha3 : T (1086746276 + 4132485216 * t) = 543373138 + 2066242608 * t :=
      T_affine_even (by norm_num) (by norm_num)
    have ha4 : T (543373138 + 2066242608 * t) = 271686569 + 1033121304 * t :=
      T_affine_even (by norm_num) (by norm_num)
    have ha5 : T (271686569 + 1033121304 * t) = 407529854 + 1549681956 * t :=
      T_affine_odd (by norm_num) (by norm_num)
    have ha6 : T (407529854 + 1549681956 * t) = 203764927 + 774840978 * t :=
      T_affine_even (by norm_num) (by norm_num)
    have ha7 : T (203764927 + 774840978 * t) = 305647391 + 1162261467 * t :=
      T_affine_odd (by norm_num) (by norm_num)
    have hb0 : T (2897990072 + 11019960576 * t) = 1448995036 + 5509980288 * t :=
      T_affine_even (by norm_num) (by norm_num)
    have hb1 : T (1448995036 + 5509980288 * t) = 724497518 + 2754990144 * t :=
      T_affine_even (by norm_num) (by norm_num)
    have hb2 : T (724497518 + 2754990144 * t) = 362248759 + 1377495072 * t :=
      T_affine_even (by norm_num) (by norm_num)
    have hb3 : T (362248759 + 1377495072 * t) = 543373139 + 2066242608 * t :=
      T_affine_odd (by norm_num) (by norm_num)
    have hb4 : T (543373139 + 2066242608 * t) = 815059709 + 3099363912 * t :=
      T_affine_odd (by norm_num) (by norm_num)
    have hb5 : T (815059709 + 3099363912 * t) = 1222589564 + 4649045868 * t :=
      T_affine_odd (by norm_num) (by norm_num)
    have hb6 : T (1222589564 + 4649045868 * t) = 611294782 + 2324522934 * t :=
      T_affine_even (by norm_num) (by norm_num)
    have hb7 : T (611294782 + 2324522934 * t) = 305647391 + 1162261467 * t :=
      T_affine_even (by norm_num) (by norm_num)
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7, hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7]
  · refine ⟨6, by norm_num, ?_⟩
    have e1 : xForm (87 + 256 * t) = 3758924488 + 11019960576 * t := by unfold xForm; ring
    have e2 : xForm (87 + 256 * t) + 4 = 3758924492 + 11019960576 * t := by unfold xForm; ring
    rw [e2, e1]
    have ha0 : T (3758924488 + 11019960576 * t) = 1879462244 + 5509980288 * t :=
      T_affine_even (by norm_num) (by norm_num)
    have ha1 : T (1879462244 + 5509980288 * t) = 939731122 + 2754990144 * t :=
      T_affine_even (by norm_num) (by norm_num)
    have ha2 : T (939731122 + 2754990144 * t) = 469865561 + 1377495072 * t :=
      T_affine_even (by norm_num) (by norm_num)
    have ha3 : T (469865561 + 1377495072 * t) = 704798342 + 2066242608 * t :=
      T_affine_odd (by norm_num) (by norm_num)
    have ha4 : T (704798342 + 2066242608 * t) = 352399171 + 1033121304 * t :=
      T_affine_even (by norm_num) (by norm_num)
    have ha5 : T (352399171 + 1033121304 * t) = 528598757 + 1549681956 * t :=
      T_affine_odd (by norm_num) (by norm_num)
    have hb0 : T (3758924492 + 11019960576 * t) = 1879462246 + 5509980288 * t :=
      T_affine_even (by norm_num) (by norm_num)
    have hb1 : T (1879462246 + 5509980288 * t) = 939731123 + 2754990144 * t :=
      T_affine_even (by norm_num) (by norm_num)
    have hb2 : T (939731123 + 2754990144 * t) = 1409596685 + 4132485216 * t :=
      T_affine_odd (by norm_num) (by norm_num)
    have hb3 : T (1409596685 + 4132485216 * t) = 2114395028 + 6198727824 * t :=
      T_affine_odd (by norm_num) (by norm_num)
    have hb4 : T (2114395028 + 6198727824 * t) = 1057197514 + 3099363912 * t :=
      T_affine_even (by norm_num) (by norm_num)
    have hb5 : T (1057197514 + 3099363912 * t) = 528598757 + 1549681956 * t :=
      T_affine_even (by norm_num) (by norm_num)
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [ha0, ha1, ha2, ha3, ha4, ha5, hb0, hb1, hb2, hb3, hb4, hb5]
  · refine ⟨8, by norm_num, ?_⟩
    have e1 : xForm (92 + 256 * t) = 3974158093 + 11019960576 * t := by unfold xForm; ring
    have e2 : xForm (92 + 256 * t) + 4 = 3974158097 + 11019960576 * t := by unfold xForm; ring
    rw [e2, e1]
    have ha0 : T (3974158093 + 11019960576 * t) = 5961237140 + 16529940864 * t :=
      T_affine_odd (by norm_num) (by norm_num)
    have ha1 : T (5961237140 + 16529940864 * t) = 2980618570 + 8264970432 * t :=
      T_affine_even (by norm_num) (by norm_num)
    have ha2 : T (2980618570 + 8264970432 * t) = 1490309285 + 4132485216 * t :=
      T_affine_even (by norm_num) (by norm_num)
    have ha3 : T (1490309285 + 4132485216 * t) = 2235463928 + 6198727824 * t :=
      T_affine_odd (by norm_num) (by norm_num)
    have ha4 : T (2235463928 + 6198727824 * t) = 1117731964 + 3099363912 * t :=
      T_affine_even (by norm_num) (by norm_num)
    have ha5 : T (1117731964 + 3099363912 * t) = 558865982 + 1549681956 * t :=
      T_affine_even (by norm_num) (by norm_num)
    have ha6 : T (558865982 + 1549681956 * t) = 279432991 + 774840978 * t :=
      T_affine_even (by norm_num) (by norm_num)
    have ha7 : T (279432991 + 774840978 * t) = 419149487 + 1162261467 * t :=
      T_affine_odd (by norm_num) (by norm_num)
    have hb0 : T (3974158097 + 11019960576 * t) = 5961237146 + 16529940864 * t :=
      T_affine_odd (by norm_num) (by norm_num)
    have hb1 : T (5961237146 + 16529940864 * t) = 2980618573 + 8264970432 * t :=
      T_affine_even (by norm_num) (by norm_num)
    have hb2 : T (2980618573 + 8264970432 * t) = 4470927860 + 12397455648 * t :=
      T_affine_odd (by norm_num) (by norm_num)
    have hb3 : T (4470927860 + 12397455648 * t) = 2235463930 + 6198727824 * t :=
      T_affine_even (by norm_num) (by norm_num)
    have hb4 : T (2235463930 + 6198727824 * t) = 1117731965 + 3099363912 * t :=
      T_affine_even (by norm_num) (by norm_num)
    have hb5 : T (1117731965 + 3099363912 * t) = 1676597948 + 4649045868 * t :=
      T_affine_odd (by norm_num) (by norm_num)
    have hb6 : T (1676597948 + 4649045868 * t) = 838298974 + 2324522934 * t :=
      T_affine_even (by norm_num) (by norm_num)
    have hb7 : T (838298974 + 2324522934 * t) = 419149487 + 1162261467 * t :=
      T_affine_even (by norm_num) (by norm_num)
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7, hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7]
  · refine ⟨5, by norm_num, ?_⟩
    have e1 : xForm (95 + 256 * t) = 4103298256 + 11019960576 * t := by unfold xForm; ring
    have e2 : xForm (95 + 256 * t) + 4 = 4103298260 + 11019960576 * t := by unfold xForm; ring
    rw [e2, e1]
    have ha0 : T (4103298256 + 11019960576 * t) = 2051649128 + 5509980288 * t :=
      T_affine_even (by norm_num) (by norm_num)
    have ha1 : T (2051649128 + 5509980288 * t) = 1025824564 + 2754990144 * t :=
      T_affine_even (by norm_num) (by norm_num)
    have ha2 : T (1025824564 + 2754990144 * t) = 512912282 + 1377495072 * t :=
      T_affine_even (by norm_num) (by norm_num)
    have ha3 : T (512912282 + 1377495072 * t) = 256456141 + 688747536 * t :=
      T_affine_even (by norm_num) (by norm_num)
    have ha4 : T (256456141 + 688747536 * t) = 384684212 + 1033121304 * t :=
      T_affine_odd (by norm_num) (by norm_num)
    have hb0 : T (4103298260 + 11019960576 * t) = 2051649130 + 5509980288 * t :=
      T_affine_even (by norm_num) (by norm_num)
    have hb1 : T (2051649130 + 5509980288 * t) = 1025824565 + 2754990144 * t :=
      T_affine_even (by norm_num) (by norm_num)
    have hb2 : T (1025824565 + 2754990144 * t) = 1538736848 + 4132485216 * t :=
      T_affine_odd (by norm_num) (by norm_num)
    have hb3 : T (1538736848 + 4132485216 * t) = 769368424 + 2066242608 * t :=
      T_affine_even (by norm_num) (by norm_num)
    have hb4 : T (769368424 + 2066242608 * t) = 384684212 + 1033121304 * t :=
      T_affine_even (by norm_num) (by norm_num)
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [ha0, ha1, ha2, ha3, ha4, hb0, hb1, hb2, hb3, hb4]
  · refine ⟨7, by norm_num, ?_⟩
    have e1 : xForm (103 + 256 * t) = 4447672024 + 11019960576 * t := by unfold xForm; ring
    have e2 : xForm (103 + 256 * t) + 4 = 4447672028 + 11019960576 * t := by unfold xForm; ring
    rw [e2, e1]
    have ha0 : T (4447672024 + 11019960576 * t) = 2223836012 + 5509980288 * t :=
      T_affine_even (by norm_num) (by norm_num)
    have ha1 : T (2223836012 + 5509980288 * t) = 1111918006 + 2754990144 * t :=
      T_affine_even (by norm_num) (by norm_num)
    have ha2 : T (1111918006 + 2754990144 * t) = 555959003 + 1377495072 * t :=
      T_affine_even (by norm_num) (by norm_num)
    have ha3 : T (555959003 + 1377495072 * t) = 833938505 + 2066242608 * t :=
      T_affine_odd (by norm_num) (by norm_num)
    have ha4 : T (833938505 + 2066242608 * t) = 1250907758 + 3099363912 * t :=
      T_affine_odd (by norm_num) (by norm_num)
    have ha5 : T (1250907758 + 3099363912 * t) = 625453879 + 1549681956 * t :=
      T_affine_even (by norm_num) (by norm_num)
    have ha6 : T (625453879 + 1549681956 * t) = 938180819 + 2324522934 * t :=
      T_affine_odd (by norm_num) (by norm_num)
    have hb0 : T (4447672028 + 11019960576 * t) = 2223836014 + 5509980288 * t :=
      T_affine_even (by norm_num) (by norm_num)
    have hb1 : T (2223836014 + 5509980288 * t) = 1111918007 + 2754990144 * t :=
      T_affine_even (by norm_num) (by norm_num)
    have hb2 : T (1111918007 + 2754990144 * t) = 1667877011 + 4132485216 * t :=
      T_affine_odd (by norm_num) (by norm_num)
    have hb3 : T (1667877011 + 4132485216 * t) = 2501815517 + 6198727824 * t :=
      T_affine_odd (by norm_num) (by norm_num)
    have hb4 : T (2501815517 + 6198727824 * t) = 3752723276 + 9298091736 * t :=
      T_affine_odd (by norm_num) (by norm_num)
    have hb5 : T (3752723276 + 9298091736 * t) = 1876361638 + 4649045868 * t :=
      T_affine_even (by norm_num) (by norm_num)
    have hb6 : T (1876361638 + 4649045868 * t) = 938180819 + 2324522934 * t :=
      T_affine_even (by norm_num) (by norm_num)
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [ha0, ha1, ha2, ha3, ha4, ha5, ha6, hb0, hb1, hb2, hb3, hb4, hb5, hb6]
  · refine ⟨8, by norm_num, ?_⟩
    have e1 : xForm (113 + 256 * t) = 4878139234 + 11019960576 * t := by unfold xForm; ring
    have e2 : xForm (113 + 256 * t) + 4 = 4878139238 + 11019960576 * t := by unfold xForm; ring
    rw [e2, e1]
    have ha0 : T (4878139234 + 11019960576 * t) = 2439069617 + 5509980288 * t :=
      T_affine_even (by norm_num) (by norm_num)
    have ha1 : T (2439069617 + 5509980288 * t) = 3658604426 + 8264970432 * t :=
      T_affine_odd (by norm_num) (by norm_num)
    have ha2 : T (3658604426 + 8264970432 * t) = 1829302213 + 4132485216 * t :=
      T_affine_even (by norm_num) (by norm_num)
    have ha3 : T (1829302213 + 4132485216 * t) = 2743953320 + 6198727824 * t :=
      T_affine_odd (by norm_num) (by norm_num)
    have ha4 : T (2743953320 + 6198727824 * t) = 1371976660 + 3099363912 * t :=
      T_affine_even (by norm_num) (by norm_num)
    have ha5 : T (1371976660 + 3099363912 * t) = 685988330 + 1549681956 * t :=
      T_affine_even (by norm_num) (by norm_num)
    have ha6 : T (685988330 + 1549681956 * t) = 342994165 + 774840978 * t :=
      T_affine_even (by norm_num) (by norm_num)
    have ha7 : T (342994165 + 774840978 * t) = 514491248 + 1162261467 * t :=
      T_affine_odd (by norm_num) (by norm_num)
    have hb0 : T (4878139238 + 11019960576 * t) = 2439069619 + 5509980288 * t :=
      T_affine_even (by norm_num) (by norm_num)
    have hb1 : T (2439069619 + 5509980288 * t) = 3658604429 + 8264970432 * t :=
      T_affine_odd (by norm_num) (by norm_num)
    have hb2 : T (3658604429 + 8264970432 * t) = 5487906644 + 12397455648 * t :=
      T_affine_odd (by norm_num) (by norm_num)
    have hb3 : T (5487906644 + 12397455648 * t) = 2743953322 + 6198727824 * t :=
      T_affine_even (by norm_num) (by norm_num)
    have hb4 : T (2743953322 + 6198727824 * t) = 1371976661 + 3099363912 * t :=
      T_affine_even (by norm_num) (by norm_num)
    have hb5 : T (1371976661 + 3099363912 * t) = 2057964992 + 4649045868 * t :=
      T_affine_odd (by norm_num) (by norm_num)
    have hb6 : T (2057964992 + 4649045868 * t) = 1028982496 + 2324522934 * t :=
      T_affine_even (by norm_num) (by norm_num)
    have hb7 : T (1028982496 + 2324522934 * t) = 514491248 + 1162261467 * t :=
      T_affine_even (by norm_num) (by norm_num)
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7, hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7]
  · refine ⟨5, by norm_num, ?_⟩
    have e1 : xForm (127 + 256 * t) = 5480793328 + 11019960576 * t := by unfold xForm; ring
    have e2 : xForm (127 + 256 * t) + 4 = 5480793332 + 11019960576 * t := by unfold xForm; ring
    rw [e2, e1]
    have ha0 : T (5480793328 + 11019960576 * t) = 2740396664 + 5509980288 * t :=
      T_affine_even (by norm_num) (by norm_num)
    have ha1 : T (2740396664 + 5509980288 * t) = 1370198332 + 2754990144 * t :=
      T_affine_even (by norm_num) (by norm_num)
    have ha2 : T (1370198332 + 2754990144 * t) = 685099166 + 1377495072 * t :=
      T_affine_even (by norm_num) (by norm_num)
    have ha3 : T (685099166 + 1377495072 * t) = 342549583 + 688747536 * t :=
      T_affine_even (by norm_num) (by norm_num)
    have ha4 : T (342549583 + 688747536 * t) = 513824375 + 1033121304 * t :=
      T_affine_odd (by norm_num) (by norm_num)
    have hb0 : T (5480793332 + 11019960576 * t) = 2740396666 + 5509980288 * t :=
      T_affine_even (by norm_num) (by norm_num)
    have hb1 : T (2740396666 + 5509980288 * t) = 1370198333 + 2754990144 * t :=
      T_affine_even (by norm_num) (by norm_num)
    have hb2 : T (1370198333 + 2754990144 * t) = 2055297500 + 4132485216 * t :=
      T_affine_odd (by norm_num) (by norm_num)
    have hb3 : T (2055297500 + 4132485216 * t) = 1027648750 + 2066242608 * t :=
      T_affine_even (by norm_num) (by norm_num)
    have hb4 : T (1027648750 + 2066242608 * t) = 513824375 + 1033121304 * t :=
      T_affine_even (by norm_num) (by norm_num)
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [ha0, ha1, ha2, ha3, ha4, hb0, hb1, hb2, hb3, hb4]
  · refine ⟨6, by norm_num, ?_⟩
    have e1 : xForm (151 + 256 * t) = 6513914632 + 11019960576 * t := by unfold xForm; ring
    have e2 : xForm (151 + 256 * t) + 4 = 6513914636 + 11019960576 * t := by unfold xForm; ring
    rw [e2, e1]
    have ha0 : T (6513914632 + 11019960576 * t) = 3256957316 + 5509980288 * t :=
      T_affine_even (by norm_num) (by norm_num)
    have ha1 : T (3256957316 + 5509980288 * t) = 1628478658 + 2754990144 * t :=
      T_affine_even (by norm_num) (by norm_num)
    have ha2 : T (1628478658 + 2754990144 * t) = 814239329 + 1377495072 * t :=
      T_affine_even (by norm_num) (by norm_num)
    have ha3 : T (814239329 + 1377495072 * t) = 1221358994 + 2066242608 * t :=
      T_affine_odd (by norm_num) (by norm_num)
    have ha4 : T (1221358994 + 2066242608 * t) = 610679497 + 1033121304 * t :=
      T_affine_even (by norm_num) (by norm_num)
    have ha5 : T (610679497 + 1033121304 * t) = 916019246 + 1549681956 * t :=
      T_affine_odd (by norm_num) (by norm_num)
    have hb0 : T (6513914636 + 11019960576 * t) = 3256957318 + 5509980288 * t :=
      T_affine_even (by norm_num) (by norm_num)
    have hb1 : T (3256957318 + 5509980288 * t) = 1628478659 + 2754990144 * t :=
      T_affine_even (by norm_num) (by norm_num)
    have hb2 : T (1628478659 + 2754990144 * t) = 2442717989 + 4132485216 * t :=
      T_affine_odd (by norm_num) (by norm_num)
    have hb3 : T (2442717989 + 4132485216 * t) = 3664076984 + 6198727824 * t :=
      T_affine_odd (by norm_num) (by norm_num)
    have hb4 : T (3664076984 + 6198727824 * t) = 1832038492 + 3099363912 * t :=
      T_affine_even (by norm_num) (by norm_num)
    have hb5 : T (1832038492 + 3099363912 * t) = 916019246 + 1549681956 * t :=
      T_affine_even (by norm_num) (by norm_num)
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [ha0, ha1, ha2, ha3, ha4, ha5, hb0, hb1, hb2, hb3, hb4, hb5]
  · refine ⟨5, by norm_num, ?_⟩
    have e1 : xForm (159 + 256 * t) = 6858288400 + 11019960576 * t := by unfold xForm; ring
    have e2 : xForm (159 + 256 * t) + 4 = 6858288404 + 11019960576 * t := by unfold xForm; ring
    rw [e2, e1]
    have ha0 : T (6858288400 + 11019960576 * t) = 3429144200 + 5509980288 * t :=
      T_affine_even (by norm_num) (by norm_num)
    have ha1 : T (3429144200 + 5509980288 * t) = 1714572100 + 2754990144 * t :=
      T_affine_even (by norm_num) (by norm_num)
    have ha2 : T (1714572100 + 2754990144 * t) = 857286050 + 1377495072 * t :=
      T_affine_even (by norm_num) (by norm_num)
    have ha3 : T (857286050 + 1377495072 * t) = 428643025 + 688747536 * t :=
      T_affine_even (by norm_num) (by norm_num)
    have ha4 : T (428643025 + 688747536 * t) = 642964538 + 1033121304 * t :=
      T_affine_odd (by norm_num) (by norm_num)
    have hb0 : T (6858288404 + 11019960576 * t) = 3429144202 + 5509980288 * t :=
      T_affine_even (by norm_num) (by norm_num)
    have hb1 : T (3429144202 + 5509980288 * t) = 1714572101 + 2754990144 * t :=
      T_affine_even (by norm_num) (by norm_num)
    have hb2 : T (1714572101 + 2754990144 * t) = 2571858152 + 4132485216 * t :=
      T_affine_odd (by norm_num) (by norm_num)
    have hb3 : T (2571858152 + 4132485216 * t) = 1285929076 + 2066242608 * t :=
      T_affine_even (by norm_num) (by norm_num)
    have hb4 : T (1285929076 + 2066242608 * t) = 642964538 + 1033121304 * t :=
      T_affine_even (by norm_num) (by norm_num)
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [ha0, ha1, ha2, ha3, ha4, hb0, hb1, hb2, hb3, hb4]
  · refine ⟨7, by norm_num, ?_⟩
    have e1 : xForm (163 + 256 * t) = 7030475284 + 11019960576 * t := by unfold xForm; ring
    have e2 : xForm (163 + 256 * t) + 4 = 7030475288 + 11019960576 * t := by unfold xForm; ring
    rw [e2, e1]
    have ha0 : T (7030475284 + 11019960576 * t) = 3515237642 + 5509980288 * t :=
      T_affine_even (by norm_num) (by norm_num)
    have ha1 : T (3515237642 + 5509980288 * t) = 1757618821 + 2754990144 * t :=
      T_affine_even (by norm_num) (by norm_num)
    have ha2 : T (1757618821 + 2754990144 * t) = 2636428232 + 4132485216 * t :=
      T_affine_odd (by norm_num) (by norm_num)
    have ha3 : T (2636428232 + 4132485216 * t) = 1318214116 + 2066242608 * t :=
      T_affine_even (by norm_num) (by norm_num)
    have ha4 : T (1318214116 + 2066242608 * t) = 659107058 + 1033121304 * t :=
      T_affine_even (by norm_num) (by norm_num)
    have ha5 : T (659107058 + 1033121304 * t) = 329553529 + 516560652 * t :=
      T_affine_even (by norm_num) (by norm_num)
    have ha6 : T (329553529 + 516560652 * t) = 494330294 + 774840978 * t :=
      T_affine_odd (by norm_num) (by norm_num)
    have hb0 : T (7030475288 + 11019960576 * t) = 3515237644 + 5509980288 * t :=
      T_affine_even (by norm_num) (by norm_num)
    have hb1 : T (3515237644 + 5509980288 * t) = 1757618822 + 2754990144 * t :=
      T_affine_even (by norm_num) (by norm_num)
    have hb2 : T (1757618822 + 2754990144 * t) = 878809411 + 1377495072 * t :=
      T_affine_even (by norm_num) (by norm_num)
    have hb3 : T (878809411 + 1377495072 * t) = 1318214117 + 2066242608 * t :=
      T_affine_odd (by norm_num) (by norm_num)
    have hb4 : T (1318214117 + 2066242608 * t) = 1977321176 + 3099363912 * t :=
      T_affine_odd (by norm_num) (by norm_num)
    have hb5 : T (1977321176 + 3099363912 * t) = 988660588 + 1549681956 * t :=
      T_affine_even (by norm_num) (by norm_num)
    have hb6 : T (988660588 + 1549681956 * t) = 494330294 + 774840978 * t :=
      T_affine_even (by norm_num) (by norm_num)
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [ha0, ha1, ha2, ha3, ha4, ha5, ha6, hb0, hb1, hb2, hb3, hb4, hb5, hb6]
  · refine ⟨5, by norm_num, ?_⟩
    have e1 : xForm (191 + 256 * t) = 8235783472 + 11019960576 * t := by unfold xForm; ring
    have e2 : xForm (191 + 256 * t) + 4 = 8235783476 + 11019960576 * t := by unfold xForm; ring
    rw [e2, e1]
    have ha0 : T (8235783472 + 11019960576 * t) = 4117891736 + 5509980288 * t :=
      T_affine_even (by norm_num) (by norm_num)
    have ha1 : T (4117891736 + 5509980288 * t) = 2058945868 + 2754990144 * t :=
      T_affine_even (by norm_num) (by norm_num)
    have ha2 : T (2058945868 + 2754990144 * t) = 1029472934 + 1377495072 * t :=
      T_affine_even (by norm_num) (by norm_num)
    have ha3 : T (1029472934 + 1377495072 * t) = 514736467 + 688747536 * t :=
      T_affine_even (by norm_num) (by norm_num)
    have ha4 : T (514736467 + 688747536 * t) = 772104701 + 1033121304 * t :=
      T_affine_odd (by norm_num) (by norm_num)
    have hb0 : T (8235783476 + 11019960576 * t) = 4117891738 + 5509980288 * t :=
      T_affine_even (by norm_num) (by norm_num)
    have hb1 : T (4117891738 + 5509980288 * t) = 2058945869 + 2754990144 * t :=
      T_affine_even (by norm_num) (by norm_num)
    have hb2 : T (2058945869 + 2754990144 * t) = 3088418804 + 4132485216 * t :=
      T_affine_odd (by norm_num) (by norm_num)
    have hb3 : T (3088418804 + 4132485216 * t) = 1544209402 + 2066242608 * t :=
      T_affine_even (by norm_num) (by norm_num)
    have hb4 : T (1544209402 + 2066242608 * t) = 772104701 + 1033121304 * t :=
      T_affine_even (by norm_num) (by norm_num)
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [ha0, ha1, ha2, ha3, ha4, hb0, hb1, hb2, hb3, hb4]
  · refine ⟨8, by norm_num, ?_⟩
    have e1 : xForm (199 + 256 * t) = 8580157240 + 11019960576 * t := by unfold xForm; ring
    have e2 : xForm (199 + 256 * t) + 4 = 8580157244 + 11019960576 * t := by unfold xForm; ring
    rw [e2, e1]
    have ha0 : T (8580157240 + 11019960576 * t) = 4290078620 + 5509980288 * t :=
      T_affine_even (by norm_num) (by norm_num)
    have ha1 : T (4290078620 + 5509980288 * t) = 2145039310 + 2754990144 * t :=
      T_affine_even (by norm_num) (by norm_num)
    have ha2 : T (2145039310 + 2754990144 * t) = 1072519655 + 1377495072 * t :=
      T_affine_even (by norm_num) (by norm_num)
    have ha3 : T (1072519655 + 1377495072 * t) = 1608779483 + 2066242608 * t :=
      T_affine_odd (by norm_num) (by norm_num)
    have ha4 : T (1608779483 + 2066242608 * t) = 2413169225 + 3099363912 * t :=
      T_affine_odd (by norm_num) (by norm_num)
    have ha5 : T (2413169225 + 3099363912 * t) = 3619753838 + 4649045868 * t :=
      T_affine_odd (by norm_num) (by norm_num)
    have ha6 : T (3619753838 + 4649045868 * t) = 1809876919 + 2324522934 * t :=
      T_affine_even (by norm_num) (by norm_num)
    have ha7 : T (1809876919 + 2324522934 * t) = 2714815379 + 3486784401 * t :=
      T_affine_odd (by norm_num) (by norm_num)
    have hb0 : T (8580157244 + 11019960576 * t) = 4290078622 + 5509980288 * t :=
      T_affine_even (by norm_num) (by norm_num)
    have hb1 : T (4290078622 + 5509980288 * t) = 2145039311 + 2754990144 * t :=
      T_affine_even (by norm_num) (by norm_num)
    have hb2 : T (2145039311 + 2754990144 * t) = 3217558967 + 4132485216 * t :=
      T_affine_odd (by norm_num) (by norm_num)
    have hb3 : T (3217558967 + 4132485216 * t) = 4826338451 + 6198727824 * t :=
      T_affine_odd (by norm_num) (by norm_num)
    have hb4 : T (4826338451 + 6198727824 * t) = 7239507677 + 9298091736 * t :=
      T_affine_odd (by norm_num) (by norm_num)
    have hb5 : T (7239507677 + 9298091736 * t) = 10859261516 + 13947137604 * t :=
      T_affine_odd (by norm_num) (by norm_num)
    have hb6 : T (10859261516 + 13947137604 * t) = 5429630758 + 6973568802 * t :=
      T_affine_even (by norm_num) (by norm_num)
    have hb7 : T (5429630758 + 6973568802 * t) = 2714815379 + 3486784401 * t :=
      T_affine_even (by norm_num) (by norm_num)
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7, hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7]
  · refine ⟨6, by norm_num, ?_⟩
    have e1 : xForm (215 + 256 * t) = 9268904776 + 11019960576 * t := by unfold xForm; ring
    have e2 : xForm (215 + 256 * t) + 4 = 9268904780 + 11019960576 * t := by unfold xForm; ring
    rw [e2, e1]
    have ha0 : T (9268904776 + 11019960576 * t) = 4634452388 + 5509980288 * t :=
      T_affine_even (by norm_num) (by norm_num)
    have ha1 : T (4634452388 + 5509980288 * t) = 2317226194 + 2754990144 * t :=
      T_affine_even (by norm_num) (by norm_num)
    have ha2 : T (2317226194 + 2754990144 * t) = 1158613097 + 1377495072 * t :=
      T_affine_even (by norm_num) (by norm_num)
    have ha3 : T (1158613097 + 1377495072 * t) = 1737919646 + 2066242608 * t :=
      T_affine_odd (by norm_num) (by norm_num)
    have ha4 : T (1737919646 + 2066242608 * t) = 868959823 + 1033121304 * t :=
      T_affine_even (by norm_num) (by norm_num)
    have ha5 : T (868959823 + 1033121304 * t) = 1303439735 + 1549681956 * t :=
      T_affine_odd (by norm_num) (by norm_num)
    have hb0 : T (9268904780 + 11019960576 * t) = 4634452390 + 5509980288 * t :=
      T_affine_even (by norm_num) (by norm_num)
    have hb1 : T (4634452390 + 5509980288 * t) = 2317226195 + 2754990144 * t :=
      T_affine_even (by norm_num) (by norm_num)
    have hb2 : T (2317226195 + 2754990144 * t) = 3475839293 + 4132485216 * t :=
      T_affine_odd (by norm_num) (by norm_num)
    have hb3 : T (3475839293 + 4132485216 * t) = 5213758940 + 6198727824 * t :=
      T_affine_odd (by norm_num) (by norm_num)
    have hb4 : T (5213758940 + 6198727824 * t) = 2606879470 + 3099363912 * t :=
      T_affine_even (by norm_num) (by norm_num)
    have hb5 : T (2606879470 + 3099363912 * t) = 1303439735 + 1549681956 * t :=
      T_affine_even (by norm_num) (by norm_num)
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [ha0, ha1, ha2, ha3, ha4, ha5, hb0, hb1, hb2, hb3, hb4, hb5]
  · refine ⟨5, by norm_num, ?_⟩
    have e1 : xForm (223 + 256 * t) = 9613278544 + 11019960576 * t := by unfold xForm; ring
    have e2 : xForm (223 + 256 * t) + 4 = 9613278548 + 11019960576 * t := by unfold xForm; ring
    rw [e2, e1]
    have ha0 : T (9613278544 + 11019960576 * t) = 4806639272 + 5509980288 * t :=
      T_affine_even (by norm_num) (by norm_num)
    have ha1 : T (4806639272 + 5509980288 * t) = 2403319636 + 2754990144 * t :=
      T_affine_even (by norm_num) (by norm_num)
    have ha2 : T (2403319636 + 2754990144 * t) = 1201659818 + 1377495072 * t :=
      T_affine_even (by norm_num) (by norm_num)
    have ha3 : T (1201659818 + 1377495072 * t) = 600829909 + 688747536 * t :=
      T_affine_even (by norm_num) (by norm_num)
    have ha4 : T (600829909 + 688747536 * t) = 901244864 + 1033121304 * t :=
      T_affine_odd (by norm_num) (by norm_num)
    have hb0 : T (9613278548 + 11019960576 * t) = 4806639274 + 5509980288 * t :=
      T_affine_even (by norm_num) (by norm_num)
    have hb1 : T (4806639274 + 5509980288 * t) = 2403319637 + 2754990144 * t :=
      T_affine_even (by norm_num) (by norm_num)
    have hb2 : T (2403319637 + 2754990144 * t) = 3604979456 + 4132485216 * t :=
      T_affine_odd (by norm_num) (by norm_num)
    have hb3 : T (3604979456 + 4132485216 * t) = 1802489728 + 2066242608 * t :=
      T_affine_even (by norm_num) (by norm_num)
    have hb4 : T (1802489728 + 2066242608 * t) = 901244864 + 1033121304 * t :=
      T_affine_even (by norm_num) (by norm_num)
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [ha0, ha1, ha2, ha3, ha4, hb0, hb1, hb2, hb3, hb4]
  · refine ⟨7, by norm_num, ?_⟩
    have e1 : xForm (231 + 256 * t) = 9957652312 + 11019960576 * t := by unfold xForm; ring
    have e2 : xForm (231 + 256 * t) + 4 = 9957652316 + 11019960576 * t := by unfold xForm; ring
    rw [e2, e1]
    have ha0 : T (9957652312 + 11019960576 * t) = 4978826156 + 5509980288 * t :=
      T_affine_even (by norm_num) (by norm_num)
    have ha1 : T (4978826156 + 5509980288 * t) = 2489413078 + 2754990144 * t :=
      T_affine_even (by norm_num) (by norm_num)
    have ha2 : T (2489413078 + 2754990144 * t) = 1244706539 + 1377495072 * t :=
      T_affine_even (by norm_num) (by norm_num)
    have ha3 : T (1244706539 + 1377495072 * t) = 1867059809 + 2066242608 * t :=
      T_affine_odd (by norm_num) (by norm_num)
    have ha4 : T (1867059809 + 2066242608 * t) = 2800589714 + 3099363912 * t :=
      T_affine_odd (by norm_num) (by norm_num)
    have ha5 : T (2800589714 + 3099363912 * t) = 1400294857 + 1549681956 * t :=
      T_affine_even (by norm_num) (by norm_num)
    have ha6 : T (1400294857 + 1549681956 * t) = 2100442286 + 2324522934 * t :=
      T_affine_odd (by norm_num) (by norm_num)
    have hb0 : T (9957652316 + 11019960576 * t) = 4978826158 + 5509980288 * t :=
      T_affine_even (by norm_num) (by norm_num)
    have hb1 : T (4978826158 + 5509980288 * t) = 2489413079 + 2754990144 * t :=
      T_affine_even (by norm_num) (by norm_num)
    have hb2 : T (2489413079 + 2754990144 * t) = 3734119619 + 4132485216 * t :=
      T_affine_odd (by norm_num) (by norm_num)
    have hb3 : T (3734119619 + 4132485216 * t) = 5601179429 + 6198727824 * t :=
      T_affine_odd (by norm_num) (by norm_num)
    have hb4 : T (5601179429 + 6198727824 * t) = 8401769144 + 9298091736 * t :=
      T_affine_odd (by norm_num) (by norm_num)
    have hb5 : T (8401769144 + 9298091736 * t) = 4200884572 + 4649045868 * t :=
      T_affine_even (by norm_num) (by norm_num)
    have hb6 : T (4200884572 + 4649045868 * t) = 2100442286 + 2324522934 * t :=
      T_affine_even (by norm_num) (by norm_num)
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [ha0, ha1, ha2, ha3, ha4, ha5, ha6, hb0, hb1, hb2, hb3, hb4, hb5, hb6]
  · refine ⟨5, by norm_num, ?_⟩
    have e1 : xForm (255 + 256 * t) = 10990773616 + 11019960576 * t := by unfold xForm; ring
    have e2 : xForm (255 + 256 * t) + 4 = 10990773620 + 11019960576 * t := by unfold xForm; ring
    rw [e2, e1]
    have ha0 : T (10990773616 + 11019960576 * t) = 5495386808 + 5509980288 * t :=
      T_affine_even (by norm_num) (by norm_num)
    have ha1 : T (5495386808 + 5509980288 * t) = 2747693404 + 2754990144 * t :=
      T_affine_even (by norm_num) (by norm_num)
    have ha2 : T (2747693404 + 2754990144 * t) = 1373846702 + 1377495072 * t :=
      T_affine_even (by norm_num) (by norm_num)
    have ha3 : T (1373846702 + 1377495072 * t) = 686923351 + 688747536 * t :=
      T_affine_even (by norm_num) (by norm_num)
    have ha4 : T (686923351 + 688747536 * t) = 1030385027 + 1033121304 * t :=
      T_affine_odd (by norm_num) (by norm_num)
    have hb0 : T (10990773620 + 11019960576 * t) = 5495386810 + 5509980288 * t :=
      T_affine_even (by norm_num) (by norm_num)
    have hb1 : T (5495386810 + 5509980288 * t) = 2747693405 + 2754990144 * t :=
      T_affine_even (by norm_num) (by norm_num)
    have hb2 : T (2747693405 + 2754990144 * t) = 4121540108 + 4132485216 * t :=
      T_affine_odd (by norm_num) (by norm_num)
    have hb3 : T (4121540108 + 4132485216 * t) = 2060770054 + 2066242608 * t :=
      T_affine_even (by norm_num) (by norm_num)
    have hb4 : T (2060770054 + 2066242608 * t) = 1030385027 + 1033121304 * t :=
      T_affine_even (by norm_num) (by norm_num)
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [ha0, ha1, ha2, ha3, ha4, hb0, hb1, hb2, hb3, hb4]

/-- The dropped class: w = 620 (r = 108 mod 256) does not merge
within 13 steps, refuting delegate part (3) as stated for r = 108. -/
theorem r108_counterexample :
    ∀ k ≤ 13, T^[k] (xForm 620) ≠ T^[k] (xForm 620 + 4) := by
  intro k hk
  interval_cases k <;> decide

#print axioms clocks_meet
#print axioms merging_of_mem
#print axioms r108_counterexample

end CollatzConjecture.B17D7Merging
