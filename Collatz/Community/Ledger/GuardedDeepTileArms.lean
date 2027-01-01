/-!
# Guarded deep-tile arm relations (n-e024dbb2c8)

Clock-13 consecutive arms on `u = 163 + 256j` and the odd-slope arm
relations for Guarded tiles B17, B18, B19 and the T3.1 residual line.
These are the exact affine identities behind the absorption input;
they do not close any tile pointwise, discharge a callback, or prove
Collatz. Residual integers, Guarded Below transport, and payment remain
separate. Attribution: kolpakovalexander board, mali shell form, anton
T3.1 line; formalization target stated in n-e024dbb2c8.
-/

namespace CollatzConjecture.GuardedDeepTileArms

/-- Shortcut Collatz step. -/
def T (n : Nat) : Nat := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- Iterated shortcut step. -/
def iter : Nat → Nat → Nat
  | 0, n => n
  | k + 1, n => T (iter k n)

theorem iter_succ (k n : Nat) : iter (k + 1) n = T (iter k n) := rfl

theorem step_even_form {a b : Nat} (ha : a % 2 = 0) (hb : b % 2 = 0) (j : Nat) :
    T (a + b * j) = a / 2 + (b / 2) * j := by
  obtain ⟨a', rfl⟩ : ∃ a', a = 2 * a' := ⟨a / 2, by omega⟩
  obtain ⟨b', rfl⟩ : ∃ b', b = 2 * b' := ⟨b / 2, by omega⟩
  have hsum : 2 * a' + 2 * b' * j = 2 * (a' + b' * j) := by
    rw [Nat.mul_add, Nat.mul_assoc]
  unfold T
  rw [if_pos (by omega), hsum, Nat.mul_div_cancel_left _ (by decide : 0 < 2), Nat.mul_div_cancel_left _ (by decide : 0 < 2), Nat.mul_div_cancel_left _ (by decide : 0 < 2)]

theorem step_odd_form {a b : Nat} (ha : a % 2 = 1) (hb : b % 2 = 0) (j : Nat) :
    T (a + b * j) = (3 * a + 1) / 2 + (3 * b / 2) * j := by
  obtain ⟨a', rfl⟩ : ∃ a', a = 2 * a' + 1 := ⟨a / 2, by omega⟩
  obtain ⟨b', rfl⟩ : ∃ b', b = 2 * b' := ⟨b / 2, by omega⟩
  have hsum : 3 * (2 * a' + 1 + 2 * b' * j) + 1 = 2 * (3 * a' + 2 + 3 * b' * j) := by
    have h1 : 3 * (2 * b' * j) = 2 * (3 * b' * j) := by
      rw [← Nat.mul_assoc 3 (2 * b') j, ← Nat.mul_assoc 3 2 b', Nat.mul_comm 3 2, Nat.mul_assoc 2 3 b', Nat.mul_assoc 2 (3 * b') j]
    omega
  have hdiv : 3 * (2 * b') / 2 = 3 * b' := by
    rw [show 3 * (2 * b') = 2 * (3 * b') from by
      rw [← Nat.mul_assoc 3 2 b', Nat.mul_comm 3 2, Nat.mul_assoc 2 3 b'],
      Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  unfold T
  rw [if_neg (by omega), hsum, Nat.mul_div_cancel_left _ (by decide : 0 < 2), hdiv]
  omega

theorem clock13_lower (j : Nat) : iter 13 (93970 + 147456 * j) = 25088 + 39366 * j := by
  have h1 : iter 1 (93970 + 147456 * j) = 46985 + 73728 * j := step_even_form (by decide) (by decide) j
  have h2 : iter 2 (93970 + 147456 * j) = 70478 + 110592 * j := by rw [iter_succ, h1]; exact step_odd_form (by decide) (by decide) j
  have h3 : iter 3 (93970 + 147456 * j) = 35239 + 55296 * j := by rw [iter_succ, h2]; exact step_even_form (by decide) (by decide) j
  have h4 : iter 4 (93970 + 147456 * j) = 52859 + 82944 * j := by rw [iter_succ, h3]; exact step_odd_form (by decide) (by decide) j
  have h5 : iter 5 (93970 + 147456 * j) = 79289 + 124416 * j := by rw [iter_succ, h4]; exact step_odd_form (by decide) (by decide) j
  have h6 : iter 6 (93970 + 147456 * j) = 118934 + 186624 * j := by rw [iter_succ, h5]; exact step_odd_form (by decide) (by decide) j
  have h7 : iter 7 (93970 + 147456 * j) = 59467 + 93312 * j := by rw [iter_succ, h6]; exact step_even_form (by decide) (by decide) j
  have h8 : iter 8 (93970 + 147456 * j) = 89201 + 139968 * j := by rw [iter_succ, h7]; exact step_odd_form (by decide) (by decide) j
  have h9 : iter 9 (93970 + 147456 * j) = 133802 + 209952 * j := by rw [iter_succ, h8]; exact step_odd_form (by decide) (by decide) j
  have h10 : iter 10 (93970 + 147456 * j) = 66901 + 104976 * j := by rw [iter_succ, h9]; exact step_even_form (by decide) (by decide) j
  have h11 : iter 11 (93970 + 147456 * j) = 100352 + 157464 * j := by rw [iter_succ, h10]; exact step_odd_form (by decide) (by decide) j
  have h12 : iter 12 (93970 + 147456 * j) = 50176 + 78732 * j := by rw [iter_succ, h11]; exact step_even_form (by decide) (by decide) j
  have h13 : iter 13 (93970 + 147456 * j) = 25088 + 39366 * j := by rw [iter_succ, h12]; exact step_even_form (by decide) (by decide) j
  exact h13

theorem clock13_upper (j : Nat) : iter 13 (845729 + 1327104 * j) = 25087 + 39366 * j := by
  have h1 : iter 1 (845729 + 1327104 * j) = 1268594 + 1990656 * j := step_odd_form (by decide) (by decide) j
  have h2 : iter 2 (845729 + 1327104 * j) = 634297 + 995328 * j := by rw [iter_succ, h1]; exact step_even_form (by decide) (by decide) j
  have h3 : iter 3 (845729 + 1327104 * j) = 951446 + 1492992 * j := by rw [iter_succ, h2]; exact step_odd_form (by decide) (by decide) j
  have h4 : iter 4 (845729 + 1327104 * j) = 475723 + 746496 * j := by rw [iter_succ, h3]; exact step_even_form (by decide) (by decide) j
  have h5 : iter 5 (845729 + 1327104 * j) = 713585 + 1119744 * j := by rw [iter_succ, h4]; exact step_odd_form (by decide) (by decide) j
  have h6 : iter 6 (845729 + 1327104 * j) = 1070378 + 1679616 * j := by rw [iter_succ, h5]; exact step_odd_form (by decide) (by decide) j
  have h7 : iter 7 (845729 + 1327104 * j) = 535189 + 839808 * j := by rw [iter_succ, h6]; exact step_even_form (by decide) (by decide) j
  have h8 : iter 8 (845729 + 1327104 * j) = 802784 + 1259712 * j := by rw [iter_succ, h7]; exact step_odd_form (by decide) (by decide) j
  have h9 : iter 9 (845729 + 1327104 * j) = 401392 + 629856 * j := by rw [iter_succ, h8]; exact step_even_form (by decide) (by decide) j
  have h10 : iter 10 (845729 + 1327104 * j) = 200696 + 314928 * j := by rw [iter_succ, h9]; exact step_even_form (by decide) (by decide) j
  have h11 : iter 11 (845729 + 1327104 * j) = 100348 + 157464 * j := by rw [iter_succ, h10]; exact step_even_form (by decide) (by decide) j
  have h12 : iter 12 (845729 + 1327104 * j) = 50174 + 78732 * j := by rw [iter_succ, h11]; exact step_even_form (by decide) (by decide) j
  have h13 : iter 13 (845729 + 1327104 * j) = 25087 + 39366 * j := by rw [iter_succ, h12]; exact step_even_form (by decide) (by decide) j
  exact h13

theorem b17_lower (j : Nat) : iter 23 (16019218 + 75497472 * j) = 112763 + 531441 * j := by
  have h1 : iter 1 (16019218 + 75497472 * j) = 8009609 + 37748736 * j := step_even_form (by decide) (by decide) j
  have h2 : iter 2 (16019218 + 75497472 * j) = 12014414 + 56623104 * j := by rw [iter_succ, h1]; exact step_odd_form (by decide) (by decide) j
  have h3 : iter 3 (16019218 + 75497472 * j) = 6007207 + 28311552 * j := by rw [iter_succ, h2]; exact step_even_form (by decide) (by decide) j
  have h4 : iter 4 (16019218 + 75497472 * j) = 9010811 + 42467328 * j := by rw [iter_succ, h3]; exact step_odd_form (by decide) (by decide) j
  have h5 : iter 5 (16019218 + 75497472 * j) = 13516217 + 63700992 * j := by rw [iter_succ, h4]; exact step_odd_form (by decide) (by decide) j
  have h6 : iter 6 (16019218 + 75497472 * j) = 20274326 + 95551488 * j := by rw [iter_succ, h5]; exact step_odd_form (by decide) (by decide) j
  have h7 : iter 7 (16019218 + 75497472 * j) = 10137163 + 47775744 * j := by rw [iter_succ, h6]; exact step_even_form (by decide) (by decide) j
  have h8 : iter 8 (16019218 + 75497472 * j) = 15205745 + 71663616 * j := by rw [iter_succ, h7]; exact step_odd_form (by decide) (by decide) j
  have h9 : iter 9 (16019218 + 75497472 * j) = 22808618 + 107495424 * j := by rw [iter_succ, h8]; exact step_odd_form (by decide) (by decide) j
  have h10 : iter 10 (16019218 + 75497472 * j) = 11404309 + 53747712 * j := by rw [iter_succ, h9]; exact step_even_form (by decide) (by decide) j
  have h11 : iter 11 (16019218 + 75497472 * j) = 17106464 + 80621568 * j := by rw [iter_succ, h10]; exact step_odd_form (by decide) (by decide) j
  have h12 : iter 12 (16019218 + 75497472 * j) = 8553232 + 40310784 * j := by rw [iter_succ, h11]; exact step_even_form (by decide) (by decide) j
  have h13 : iter 13 (16019218 + 75497472 * j) = 4276616 + 20155392 * j := by rw [iter_succ, h12]; exact step_even_form (by decide) (by decide) j
  have h14 : iter 14 (16019218 + 75497472 * j) = 2138308 + 10077696 * j := by rw [iter_succ, h13]; exact step_even_form (by decide) (by decide) j
  have h15 : iter 15 (16019218 + 75497472 * j) = 1069154 + 5038848 * j := by rw [iter_succ, h14]; exact step_even_form (by decide) (by decide) j
  have h16 : iter 16 (16019218 + 75497472 * j) = 534577 + 2519424 * j := by rw [iter_succ, h15]; exact step_even_form (by decide) (by decide) j
  have h17 : iter 17 (16019218 + 75497472 * j) = 801866 + 3779136 * j := by rw [iter_succ, h16]; exact step_odd_form (by decide) (by decide) j
  have h18 : iter 18 (16019218 + 75497472 * j) = 400933 + 1889568 * j := by rw [iter_succ, h17]; exact step_even_form (by decide) (by decide) j
  have h19 : iter 19 (16019218 + 75497472 * j) = 601400 + 2834352 * j := by rw [iter_succ, h18]; exact step_odd_form (by decide) (by decide) j
  have h20 : iter 20 (16019218 + 75497472 * j) = 300700 + 1417176 * j := by rw [iter_succ, h19]; exact step_even_form (by decide) (by decide) j
  have h21 : iter 21 (16019218 + 75497472 * j) = 150350 + 708588 * j := by rw [iter_succ, h20]; exact step_even_form (by decide) (by decide) j
  have h22 : iter 22 (16019218 + 75497472 * j) = 75175 + 354294 * j := by rw [iter_succ, h21]; exact step_even_form (by decide) (by decide) j
  have h23 : iter 23 (16019218 + 75497472 * j) = 112763 + 531441 * j := by rw [iter_succ, h22]; exact step_odd_form (by decide) (by decide) j
  exact h23

theorem b17_upper (j : Nat) : iter 23 (144172961 + 679477248 * j) = 338287 + 1594323 * j := by
  have h1 : iter 1 (144172961 + 679477248 * j) = 216259442 + 1019215872 * j := step_odd_form (by decide) (by decide) j
  have h2 : iter 2 (144172961 + 679477248 * j) = 108129721 + 509607936 * j := by rw [iter_succ, h1]; exact step_even_form (by decide) (by decide) j
  have h3 : iter 3 (144172961 + 679477248 * j) = 162194582 + 764411904 * j := by rw [iter_succ, h2]; exact step_odd_form (by decide) (by decide) j
  have h4 : iter 4 (144172961 + 679477248 * j) = 81097291 + 382205952 * j := by rw [iter_succ, h3]; exact step_even_form (by decide) (by decide) j
  have h5 : iter 5 (144172961 + 679477248 * j) = 121645937 + 573308928 * j := by rw [iter_succ, h4]; exact step_odd_form (by decide) (by decide) j
  have h6 : iter 6 (144172961 + 679477248 * j) = 182468906 + 859963392 * j := by rw [iter_succ, h5]; exact step_odd_form (by decide) (by decide) j
  have h7 : iter 7 (144172961 + 679477248 * j) = 91234453 + 429981696 * j := by rw [iter_succ, h6]; exact step_even_form (by decide) (by decide) j
  have h8 : iter 8 (144172961 + 679477248 * j) = 136851680 + 644972544 * j := by rw [iter_succ, h7]; exact step_odd_form (by decide) (by decide) j
  have h9 : iter 9 (144172961 + 679477248 * j) = 68425840 + 322486272 * j := by rw [iter_succ, h8]; exact step_even_form (by decide) (by decide) j
  have h10 : iter 10 (144172961 + 679477248 * j) = 34212920 + 161243136 * j := by rw [iter_succ, h9]; exact step_even_form (by decide) (by decide) j
  have h11 : iter 11 (144172961 + 679477248 * j) = 17106460 + 80621568 * j := by rw [iter_succ, h10]; exact step_even_form (by decide) (by decide) j
  have h12 : iter 12 (144172961 + 679477248 * j) = 8553230 + 40310784 * j := by rw [iter_succ, h11]; exact step_even_form (by decide) (by decide) j
  have h13 : iter 13 (144172961 + 679477248 * j) = 4276615 + 20155392 * j := by rw [iter_succ, h12]; exact step_even_form (by decide) (by decide) j
  have h14 : iter 14 (144172961 + 679477248 * j) = 6414923 + 30233088 * j := by rw [iter_succ, h13]; exact step_odd_form (by decide) (by decide) j
  have h15 : iter 15 (144172961 + 679477248 * j) = 9622385 + 45349632 * j := by rw [iter_succ, h14]; exact step_odd_form (by decide) (by decide) j
  have h16 : iter 16 (144172961 + 679477248 * j) = 14433578 + 68024448 * j := by rw [iter_succ, h15]; exact step_odd_form (by decide) (by decide) j
  have h17 : iter 17 (144172961 + 679477248 * j) = 7216789 + 34012224 * j := by rw [iter_succ, h16]; exact step_even_form (by decide) (by decide) j
  have h18 : iter 18 (144172961 + 679477248 * j) = 10825184 + 51018336 * j := by rw [iter_succ, h17]; exact step_odd_form (by decide) (by decide) j
  have h19 : iter 19 (144172961 + 679477248 * j) = 5412592 + 25509168 * j := by rw [iter_succ, h18]; exact step_even_form (by decide) (by decide) j
  have h20 : iter 20 (144172961 + 679477248 * j) = 2706296 + 12754584 * j := by rw [iter_succ, h19]; exact step_even_form (by decide) (by decide) j
  have h21 : iter 21 (144172961 + 679477248 * j) = 1353148 + 6377292 * j := by rw [iter_succ, h20]; exact step_even_form (by decide) (by decide) j
  have h22 : iter 22 (144172961 + 679477248 * j) = 676574 + 3188646 * j := by rw [iter_succ, h21]; exact step_even_form (by decide) (by decide) j
  have h23 : iter 23 (144172961 + 679477248 * j) = 338287 + 1594323 * j := by rw [iter_succ, h22]; exact step_even_form (by decide) (by decide) j
  exact h23

theorem b18_lower (j : Nat) : iter 24 (129265426 + 150994944 * j) = 151654 + 177147 * j := by
  have h1 : iter 1 (129265426 + 150994944 * j) = 64632713 + 75497472 * j := step_even_form (by decide) (by decide) j
  have h2 : iter 2 (129265426 + 150994944 * j) = 96949070 + 113246208 * j := by rw [iter_succ, h1]; exact step_odd_form (by decide) (by decide) j
  have h3 : iter 3 (129265426 + 150994944 * j) = 48474535 + 56623104 * j := by rw [iter_succ, h2]; exact step_even_form (by decide) (by decide) j
  have h4 : iter 4 (129265426 + 150994944 * j) = 72711803 + 84934656 * j := by rw [iter_succ, h3]; exact step_odd_form (by decide) (by decide) j
  have h5 : iter 5 (129265426 + 150994944 * j) = 109067705 + 127401984 * j := by rw [iter_succ, h4]; exact step_odd_form (by decide) (by decide) j
  have h6 : iter 6 (129265426 + 150994944 * j) = 163601558 + 191102976 * j := by rw [iter_succ, h5]; exact step_odd_form (by decide) (by decide) j
  have h7 : iter 7 (129265426 + 150994944 * j) = 81800779 + 95551488 * j := by rw [iter_succ, h6]; exact step_even_form (by decide) (by decide) j
  have h8 : iter 8 (129265426 + 150994944 * j) = 122701169 + 143327232 * j := by rw [iter_succ, h7]; exact step_odd_form (by decide) (by decide) j
  have h9 : iter 9 (129265426 + 150994944 * j) = 184051754 + 214990848 * j := by rw [iter_succ, h8]; exact step_odd_form (by decide) (by decide) j
  have h10 : iter 10 (129265426 + 150994944 * j) = 92025877 + 107495424 * j := by rw [iter_succ, h9]; exact step_even_form (by decide) (by decide) j
  have h11 : iter 11 (129265426 + 150994944 * j) = 138038816 + 161243136 * j := by rw [iter_succ, h10]; exact step_odd_form (by decide) (by decide) j
  have h12 : iter 12 (129265426 + 150994944 * j) = 69019408 + 80621568 * j := by rw [iter_succ, h11]; exact step_even_form (by decide) (by decide) j
  have h13 : iter 13 (129265426 + 150994944 * j) = 34509704 + 40310784 * j := by rw [iter_succ, h12]; exact step_even_form (by decide) (by decide) j
  have h14 : iter 14 (129265426 + 150994944 * j) = 17254852 + 20155392 * j := by rw [iter_succ, h13]; exact step_even_form (by decide) (by decide) j
  have h15 : iter 15 (129265426 + 150994944 * j) = 8627426 + 10077696 * j := by rw [iter_succ, h14]; exact step_even_form (by decide) (by decide) j
  have h16 : iter 16 (129265426 + 150994944 * j) = 4313713 + 5038848 * j := by rw [iter_succ, h15]; exact step_even_form (by decide) (by decide) j
  have h17 : iter 17 (129265426 + 150994944 * j) = 6470570 + 7558272 * j := by rw [iter_succ, h16]; exact step_odd_form (by decide) (by decide) j
  have h18 : iter 18 (129265426 + 150994944 * j) = 3235285 + 3779136 * j := by rw [iter_succ, h17]; exact step_even_form (by decide) (by decide) j
  have h19 : iter 19 (129265426 + 150994944 * j) = 4852928 + 5668704 * j := by rw [iter_succ, h18]; exact step_odd_form (by decide) (by decide) j
  have h20 : iter 20 (129265426 + 150994944 * j) = 2426464 + 2834352 * j := by rw [iter_succ, h19]; exact step_even_form (by decide) (by decide) j
  have h21 : iter 21 (129265426 + 150994944 * j) = 1213232 + 1417176 * j := by rw [iter_succ, h20]; exact step_even_form (by decide) (by decide) j
  have h22 : iter 22 (129265426 + 150994944 * j) = 606616 + 708588 * j := by rw [iter_succ, h21]; exact step_even_form (by decide) (by decide) j
  have h23 : iter 23 (129265426 + 150994944 * j) = 303308 + 354294 * j := by rw [iter_succ, h22]; exact step_even_form (by decide) (by decide) j
  have h24 : iter 24 (129265426 + 150994944 * j) = 151654 + 177147 * j := by rw [iter_succ, h23]; exact step_even_form (by decide) (by decide) j
  exact h24

theorem b18_upper (j : Nat) : iter 24 (1163388833 + 1358954496 * j) = 12283973 + 14348907 * j := by
  have h1 : iter 1 (1163388833 + 1358954496 * j) = 1745083250 + 2038431744 * j := step_odd_form (by decide) (by decide) j
  have h2 : iter 2 (1163388833 + 1358954496 * j) = 872541625 + 1019215872 * j := by rw [iter_succ, h1]; exact step_even_form (by decide) (by decide) j
  have h3 : iter 3 (1163388833 + 1358954496 * j) = 1308812438 + 1528823808 * j := by rw [iter_succ, h2]; exact step_odd_form (by decide) (by decide) j
  have h4 : iter 4 (1163388833 + 1358954496 * j) = 654406219 + 764411904 * j := by rw [iter_succ, h3]; exact step_even_form (by decide) (by decide) j
  have h5 : iter 5 (1163388833 + 1358954496 * j) = 981609329 + 1146617856 * j := by rw [iter_succ, h4]; exact step_odd_form (by decide) (by decide) j
  have h6 : iter 6 (1163388833 + 1358954496 * j) = 1472413994 + 1719926784 * j := by rw [iter_succ, h5]; exact step_odd_form (by decide) (by decide) j
  have h7 : iter 7 (1163388833 + 1358954496 * j) = 736206997 + 859963392 * j := by rw [iter_succ, h6]; exact step_even_form (by decide) (by decide) j
  have h8 : iter 8 (1163388833 + 1358954496 * j) = 1104310496 + 1289945088 * j := by rw [iter_succ, h7]; exact step_odd_form (by decide) (by decide) j
  have h9 : iter 9 (1163388833 + 1358954496 * j) = 552155248 + 644972544 * j := by rw [iter_succ, h8]; exact step_even_form (by decide) (by decide) j
  have h10 : iter 10 (1163388833 + 1358954496 * j) = 276077624 + 322486272 * j := by rw [iter_succ, h9]; exact step_even_form (by decide) (by decide) j
  have h11 : iter 11 (1163388833 + 1358954496 * j) = 138038812 + 161243136 * j := by rw [iter_succ, h10]; exact step_even_form (by decide) (by decide) j
  have h12 : iter 12 (1163388833 + 1358954496 * j) = 69019406 + 80621568 * j := by rw [iter_succ, h11]; exact step_even_form (by decide) (by decide) j
  have h13 : iter 13 (1163388833 + 1358954496 * j) = 34509703 + 40310784 * j := by rw [iter_succ, h12]; exact step_even_form (by decide) (by decide) j
  have h14 : iter 14 (1163388833 + 1358954496 * j) = 51764555 + 60466176 * j := by rw [iter_succ, h13]; exact step_odd_form (by decide) (by decide) j
  have h15 : iter 15 (1163388833 + 1358954496 * j) = 77646833 + 90699264 * j := by rw [iter_succ, h14]; exact step_odd_form (by decide) (by decide) j
  have h16 : iter 16 (1163388833 + 1358954496 * j) = 116470250 + 136048896 * j := by rw [iter_succ, h15]; exact step_odd_form (by decide) (by decide) j
  have h17 : iter 17 (1163388833 + 1358954496 * j) = 58235125 + 68024448 * j := by rw [iter_succ, h16]; exact step_even_form (by decide) (by decide) j
  have h18 : iter 18 (1163388833 + 1358954496 * j) = 87352688 + 102036672 * j := by rw [iter_succ, h17]; exact step_odd_form (by decide) (by decide) j
  have h19 : iter 19 (1163388833 + 1358954496 * j) = 43676344 + 51018336 * j := by rw [iter_succ, h18]; exact step_even_form (by decide) (by decide) j
  have h20 : iter 20 (1163388833 + 1358954496 * j) = 21838172 + 25509168 * j := by rw [iter_succ, h19]; exact step_even_form (by decide) (by decide) j
  have h21 : iter 21 (1163388833 + 1358954496 * j) = 10919086 + 12754584 * j := by rw [iter_succ, h20]; exact step_even_form (by decide) (by decide) j
  have h22 : iter 22 (1163388833 + 1358954496 * j) = 5459543 + 6377292 * j := by rw [iter_succ, h21]; exact step_even_form (by decide) (by decide) j
  have h23 : iter 23 (1163388833 + 1358954496 * j) = 8189315 + 9565938 * j := by rw [iter_succ, h22]; exact step_odd_form (by decide) (by decide) j
  have h24 : iter 24 (1163388833 + 1358954496 * j) = 12283973 + 14348907 * j := by rw [iter_succ, h23]; exact step_odd_form (by decide) (by decide) j
  exact h24

theorem b19_lower (j : Nat) : iter 25 (53767954 + 301989888 * j) = 94621 + 531441 * j := by
  have h1 : iter 1 (53767954 + 301989888 * j) = 26883977 + 150994944 * j := step_even_form (by decide) (by decide) j
  have h2 : iter 2 (53767954 + 301989888 * j) = 40325966 + 226492416 * j := by rw [iter_succ, h1]; exact step_odd_form (by decide) (by decide) j
  have h3 : iter 3 (53767954 + 301989888 * j) = 20162983 + 113246208 * j := by rw [iter_succ, h2]; exact step_even_form (by decide) (by decide) j
  have h4 : iter 4 (53767954 + 301989888 * j) = 30244475 + 169869312 * j := by rw [iter_succ, h3]; exact step_odd_form (by decide) (by decide) j
  have h5 : iter 5 (53767954 + 301989888 * j) = 45366713 + 254803968 * j := by rw [iter_succ, h4]; exact step_odd_form (by decide) (by decide) j
  have h6 : iter 6 (53767954 + 301989888 * j) = 68050070 + 382205952 * j := by rw [iter_succ, h5]; exact step_odd_form (by decide) (by decide) j
  have h7 : iter 7 (53767954 + 301989888 * j) = 34025035 + 191102976 * j := by rw [iter_succ, h6]; exact step_even_form (by decide) (by decide) j
  have h8 : iter 8 (53767954 + 301989888 * j) = 51037553 + 286654464 * j := by rw [iter_succ, h7]; exact step_odd_form (by decide) (by decide) j
  have h9 : iter 9 (53767954 + 301989888 * j) = 76556330 + 429981696 * j := by rw [iter_succ, h8]; exact step_odd_form (by decide) (by decide) j
  have h10 : iter 10 (53767954 + 301989888 * j) = 38278165 + 214990848 * j := by rw [iter_succ, h9]; exact step_even_form (by decide) (by decide) j
  have h11 : iter 11 (53767954 + 301989888 * j) = 57417248 + 322486272 * j := by rw [iter_succ, h10]; exact step_odd_form (by decide) (by decide) j
  have h12 : iter 12 (53767954 + 301989888 * j) = 28708624 + 161243136 * j := by rw [iter_succ, h11]; exact step_even_form (by decide) (by decide) j
  have h13 : iter 13 (53767954 + 301989888 * j) = 14354312 + 80621568 * j := by rw [iter_succ, h12]; exact step_even_form (by decide) (by decide) j
  have h14 : iter 14 (53767954 + 301989888 * j) = 7177156 + 40310784 * j := by rw [iter_succ, h13]; exact step_even_form (by decide) (by decide) j
  have h15 : iter 15 (53767954 + 301989888 * j) = 3588578 + 20155392 * j := by rw [iter_succ, h14]; exact step_even_form (by decide) (by decide) j
  have h16 : iter 16 (53767954 + 301989888 * j) = 1794289 + 10077696 * j := by rw [iter_succ, h15]; exact step_even_form (by decide) (by decide) j
  have h17 : iter 17 (53767954 + 301989888 * j) = 2691434 + 15116544 * j := by rw [iter_succ, h16]; exact step_odd_form (by decide) (by decide) j
  have h18 : iter 18 (53767954 + 301989888 * j) = 1345717 + 7558272 * j := by rw [iter_succ, h17]; exact step_even_form (by decide) (by decide) j
  have h19 : iter 19 (53767954 + 301989888 * j) = 2018576 + 11337408 * j := by rw [iter_succ, h18]; exact step_odd_form (by decide) (by decide) j
  have h20 : iter 20 (53767954 + 301989888 * j) = 1009288 + 5668704 * j := by rw [iter_succ, h19]; exact step_even_form (by decide) (by decide) j
  have h21 : iter 21 (53767954 + 301989888 * j) = 504644 + 2834352 * j := by rw [iter_succ, h20]; exact step_even_form (by decide) (by decide) j
  have h22 : iter 22 (53767954 + 301989888 * j) = 252322 + 1417176 * j := by rw [iter_succ, h21]; exact step_even_form (by decide) (by decide) j
  have h23 : iter 23 (53767954 + 301989888 * j) = 126161 + 708588 * j := by rw [iter_succ, h22]; exact step_even_form (by decide) (by decide) j
  have h24 : iter 24 (53767954 + 301989888 * j) = 189242 + 1062882 * j := by rw [iter_succ, h23]; exact step_odd_form (by decide) (by decide) j
  have h25 : iter 25 (53767954 + 301989888 * j) = 94621 + 531441 * j := by rw [iter_succ, h24]; exact step_even_form (by decide) (by decide) j
  exact h25

theorem b19_upper (j : Nat) : iter 25 (483911585 + 2717908992 * j) = 2554760 + 14348907 * j := by
  have h1 : iter 1 (483911585 + 2717908992 * j) = 725867378 + 4076863488 * j := step_odd_form (by decide) (by decide) j
  have h2 : iter 2 (483911585 + 2717908992 * j) = 362933689 + 2038431744 * j := by rw [iter_succ, h1]; exact step_even_form (by decide) (by decide) j
  have h3 : iter 3 (483911585 + 2717908992 * j) = 544400534 + 3057647616 * j := by rw [iter_succ, h2]; exact step_odd_form (by decide) (by decide) j
  have h4 : iter 4 (483911585 + 2717908992 * j) = 272200267 + 1528823808 * j := by rw [iter_succ, h3]; exact step_even_form (by decide) (by decide) j
  have h5 : iter 5 (483911585 + 2717908992 * j) = 408300401 + 2293235712 * j := by rw [iter_succ, h4]; exact step_odd_form (by decide) (by decide) j
  have h6 : iter 6 (483911585 + 2717908992 * j) = 612450602 + 3439853568 * j := by rw [iter_succ, h5]; exact step_odd_form (by decide) (by decide) j
  have h7 : iter 7 (483911585 + 2717908992 * j) = 306225301 + 1719926784 * j := by rw [iter_succ, h6]; exact step_even_form (by decide) (by decide) j
  have h8 : iter 8 (483911585 + 2717908992 * j) = 459337952 + 2579890176 * j := by rw [iter_succ, h7]; exact step_odd_form (by decide) (by decide) j
  have h9 : iter 9 (483911585 + 2717908992 * j) = 229668976 + 1289945088 * j := by rw [iter_succ, h8]; exact step_even_form (by decide) (by decide) j
  have h10 : iter 10 (483911585 + 2717908992 * j) = 114834488 + 644972544 * j := by rw [iter_succ, h9]; exact step_even_form (by decide) (by decide) j
  have h11 : iter 11 (483911585 + 2717908992 * j) = 57417244 + 322486272 * j := by rw [iter_succ, h10]; exact step_even_form (by decide) (by decide) j
  have h12 : iter 12 (483911585 + 2717908992 * j) = 28708622 + 161243136 * j := by rw [iter_succ, h11]; exact step_even_form (by decide) (by decide) j
  have h13 : iter 13 (483911585 + 2717908992 * j) = 14354311 + 80621568 * j := by rw [iter_succ, h12]; exact step_even_form (by decide) (by decide) j
  have h14 : iter 14 (483911585 + 2717908992 * j) = 21531467 + 120932352 * j := by rw [iter_succ, h13]; exact step_odd_form (by decide) (by decide) j
  have h15 : iter 15 (483911585 + 2717908992 * j) = 32297201 + 181398528 * j := by rw [iter_succ, h14]; exact step_odd_form (by decide) (by decide) j
  have h16 : iter 16 (483911585 + 2717908992 * j) = 48445802 + 272097792 * j := by rw [iter_succ, h15]; exact step_odd_form (by decide) (by decide) j
  have h17 : iter 17 (483911585 + 2717908992 * j) = 24222901 + 136048896 * j := by rw [iter_succ, h16]; exact step_even_form (by decide) (by decide) j
  have h18 : iter 18 (483911585 + 2717908992 * j) = 36334352 + 204073344 * j := by rw [iter_succ, h17]; exact step_odd_form (by decide) (by decide) j
  have h19 : iter 19 (483911585 + 2717908992 * j) = 18167176 + 102036672 * j := by rw [iter_succ, h18]; exact step_even_form (by decide) (by decide) j
  have h20 : iter 20 (483911585 + 2717908992 * j) = 9083588 + 51018336 * j := by rw [iter_succ, h19]; exact step_even_form (by decide) (by decide) j
  have h21 : iter 21 (483911585 + 2717908992 * j) = 4541794 + 25509168 * j := by rw [iter_succ, h20]; exact step_even_form (by decide) (by decide) j
  have h22 : iter 22 (483911585 + 2717908992 * j) = 2270897 + 12754584 * j := by rw [iter_succ, h21]; exact step_even_form (by decide) (by decide) j
  have h23 : iter 23 (483911585 + 2717908992 * j) = 3406346 + 19131876 * j := by rw [iter_succ, h22]; exact step_odd_form (by decide) (by decide) j
  have h24 : iter 24 (483911585 + 2717908992 * j) = 1703173 + 9565938 * j := by rw [iter_succ, h23]; exact step_even_form (by decide) (by decide) j
  have h25 : iter 25 (483911585 + 2717908992 * j) = 2554760 + 14348907 * j := by rw [iter_succ, h24]; exact step_odd_form (by decide) (by decide) j
  exact h25

theorem t31_lower (j : Nat) : iter 34 (1923211028885266 + 3043362286338048 * j) = 535432408309 + 847288609443 * j := by
  have h1 : iter 1 (1923211028885266 + 3043362286338048 * j) = 961605514442633 + 1521681143169024 * j := step_even_form (by decide) (by decide) j
  have h2 : iter 2 (1923211028885266 + 3043362286338048 * j) = 1442408271663950 + 2282521714753536 * j := by rw [iter_succ, h1]; exact step_odd_form (by decide) (by decide) j
  have h3 : iter 3 (1923211028885266 + 3043362286338048 * j) = 721204135831975 + 1141260857376768 * j := by rw [iter_succ, h2]; exact step_even_form (by decide) (by decide) j
  have h4 : iter 4 (1923211028885266 + 3043362286338048 * j) = 1081806203747963 + 1711891286065152 * j := by rw [iter_succ, h3]; exact step_odd_form (by decide) (by decide) j
  have h5 : iter 5 (1923211028885266 + 3043362286338048 * j) = 1622709305621945 + 2567836929097728 * j := by rw [iter_succ, h4]; exact step_odd_form (by decide) (by decide) j
  have h6 : iter 6 (1923211028885266 + 3043362286338048 * j) = 2434063958432918 + 3851755393646592 * j := by rw [iter_succ, h5]; exact step_odd_form (by decide) (by decide) j
  have h7 : iter 7 (1923211028885266 + 3043362286338048 * j) = 1217031979216459 + 1925877696823296 * j := by rw [iter_succ, h6]; exact step_even_form (by decide) (by decide) j
  have h8 : iter 8 (1923211028885266 + 3043362286338048 * j) = 1825547968824689 + 2888816545234944 * j := by rw [iter_succ, h7]; exact step_odd_form (by decide) (by decide) j
  have h9 : iter 9 (1923211028885266 + 3043362286338048 * j) = 2738321953237034 + 4333224817852416 * j := by rw [iter_succ, h8]; exact step_odd_form (by decide) (by decide) j
  have h10 : iter 10 (1923211028885266 + 3043362286338048 * j) = 1369160976618517 + 2166612408926208 * j := by rw [iter_succ, h9]; exact step_even_form (by decide) (by decide) j
  have h11 : iter 11 (1923211028885266 + 3043362286338048 * j) = 2053741464927776 + 3249918613389312 * j := by rw [iter_succ, h10]; exact step_odd_form (by decide) (by decide) j
  have h12 : iter 12 (1923211028885266 + 3043362286338048 * j) = 1026870732463888 + 1624959306694656 * j := by rw [iter_succ, h11]; exact step_even_form (by decide) (by decide) j
  have h13 : iter 13 (1923211028885266 + 3043362286338048 * j) = 513435366231944 + 812479653347328 * j := by rw [iter_succ, h12]; exact step_even_form (by decide) (by decide) j
  have h14 : iter 14 (1923211028885266 + 3043362286338048 * j) = 256717683115972 + 406239826673664 * j := by rw [iter_succ, h13]; exact step_even_form (by decide) (by decide) j
  have h15 : iter 15 (1923211028885266 + 3043362286338048 * j) = 128358841557986 + 203119913336832 * j := by rw [iter_succ, h14]; exact step_even_form (by decide) (by decide) j
  have h16 : iter 16 (1923211028885266 + 3043362286338048 * j) = 64179420778993 + 101559956668416 * j := by rw [iter_succ, h15]; exact step_even_form (by decide) (by decide) j
  have h17 : iter 17 (1923211028885266 + 3043362286338048 * j) = 96269131168490 + 152339935002624 * j := by rw [iter_succ, h16]; exact step_odd_form (by decide) (by decide) j
  have h18 : iter 18 (1923211028885266 + 3043362286338048 * j) = 48134565584245 + 76169967501312 * j := by rw [iter_succ, h17]; exact step_even_form (by decide) (by decide) j
  have h19 : iter 19 (1923211028885266 + 3043362286338048 * j) = 72201848376368 + 114254951251968 * j := by rw [iter_succ, h18]; exact step_odd_form (by decide) (by decide) j
  have h20 : iter 20 (1923211028885266 + 3043362286338048 * j) = 36100924188184 + 57127475625984 * j := by rw [iter_succ, h19]; exact step_even_form (by decide) (by decide) j
  have h21 : iter 21 (1923211028885266 + 3043362286338048 * j) = 18050462094092 + 28563737812992 * j := by rw [iter_succ, h20]; exact step_even_form (by decide) (by decide) j
  have h22 : iter 22 (1923211028885266 + 3043362286338048 * j) = 9025231047046 + 14281868906496 * j := by rw [iter_succ, h21]; exact step_even_form (by decide) (by decide) j
  have h23 : iter 23 (1923211028885266 + 3043362286338048 * j) = 4512615523523 + 7140934453248 * j := by rw [iter_succ, h22]; exact step_even_form (by decide) (by decide) j
  have h24 : iter 24 (1923211028885266 + 3043362286338048 * j) = 6768923285285 + 10711401679872 * j := by rw [iter_succ, h23]; exact step_odd_form (by decide) (by decide) j
  have h25 : iter 25 (1923211028885266 + 3043362286338048 * j) = 10153384927928 + 16067102519808 * j := by rw [iter_succ, h24]; exact step_odd_form (by decide) (by decide) j
  have h26 : iter 26 (1923211028885266 + 3043362286338048 * j) = 5076692463964 + 8033551259904 * j := by rw [iter_succ, h25]; exact step_even_form (by decide) (by decide) j
  have h27 : iter 27 (1923211028885266 + 3043362286338048 * j) = 2538346231982 + 4016775629952 * j := by rw [iter_succ, h26]; exact step_even_form (by decide) (by decide) j
  have h28 : iter 28 (1923211028885266 + 3043362286338048 * j) = 1269173115991 + 2008387814976 * j := by rw [iter_succ, h27]; exact step_even_form (by decide) (by decide) j
  have h29 : iter 29 (1923211028885266 + 3043362286338048 * j) = 1903759673987 + 3012581722464 * j := by rw [iter_succ, h28]; exact step_odd_form (by decide) (by decide) j
  have h30 : iter 30 (1923211028885266 + 3043362286338048 * j) = 2855639510981 + 4518872583696 * j := by rw [iter_succ, h29]; exact step_odd_form (by decide) (by decide) j
  have h31 : iter 31 (1923211028885266 + 3043362286338048 * j) = 4283459266472 + 6778308875544 * j := by rw [iter_succ, h30]; exact step_odd_form (by decide) (by decide) j
  have h32 : iter 32 (1923211028885266 + 3043362286338048 * j) = 2141729633236 + 3389154437772 * j := by rw [iter_succ, h31]; exact step_even_form (by decide) (by decide) j
  have h33 : iter 33 (1923211028885266 + 3043362286338048 * j) = 1070864816618 + 1694577218886 * j := by rw [iter_succ, h32]; exact step_even_form (by decide) (by decide) j
  have h34 : iter 34 (1923211028885266 + 3043362286338048 * j) = 535432408309 + 847288609443 * j := by rw [iter_succ, h33]; exact step_even_form (by decide) (by decide) j
  exact h34

theorem t31_upper (j : Nat) : iter 34 (17308899259967393 + 27390260577042432 * j) = 14456675024336 + 22876792454961 * j := by
  have h1 : iter 1 (17308899259967393 + 27390260577042432 * j) = 25963348889951090 + 41085390865563648 * j := step_odd_form (by decide) (by decide) j
  have h2 : iter 2 (17308899259967393 + 27390260577042432 * j) = 12981674444975545 + 20542695432781824 * j := by rw [iter_succ, h1]; exact step_even_form (by decide) (by decide) j
  have h3 : iter 3 (17308899259967393 + 27390260577042432 * j) = 19472511667463318 + 30814043149172736 * j := by rw [iter_succ, h2]; exact step_odd_form (by decide) (by decide) j
  have h4 : iter 4 (17308899259967393 + 27390260577042432 * j) = 9736255833731659 + 15407021574586368 * j := by rw [iter_succ, h3]; exact step_even_form (by decide) (by decide) j
  have h5 : iter 5 (17308899259967393 + 27390260577042432 * j) = 14604383750597489 + 23110532361879552 * j := by rw [iter_succ, h4]; exact step_odd_form (by decide) (by decide) j
  have h6 : iter 6 (17308899259967393 + 27390260577042432 * j) = 21906575625896234 + 34665798542819328 * j := by rw [iter_succ, h5]; exact step_odd_form (by decide) (by decide) j
  have h7 : iter 7 (17308899259967393 + 27390260577042432 * j) = 10953287812948117 + 17332899271409664 * j := by rw [iter_succ, h6]; exact step_even_form (by decide) (by decide) j
  have h8 : iter 8 (17308899259967393 + 27390260577042432 * j) = 16429931719422176 + 25999348907114496 * j := by rw [iter_succ, h7]; exact step_odd_form (by decide) (by decide) j
  have h9 : iter 9 (17308899259967393 + 27390260577042432 * j) = 8214965859711088 + 12999674453557248 * j := by rw [iter_succ, h8]; exact step_even_form (by decide) (by decide) j
  have h10 : iter 10 (17308899259967393 + 27390260577042432 * j) = 4107482929855544 + 6499837226778624 * j := by rw [iter_succ, h9]; exact step_even_form (by decide) (by decide) j
  have h11 : iter 11 (17308899259967393 + 27390260577042432 * j) = 2053741464927772 + 3249918613389312 * j := by rw [iter_succ, h10]; exact step_even_form (by decide) (by decide) j
  have h12 : iter 12 (17308899259967393 + 27390260577042432 * j) = 1026870732463886 + 1624959306694656 * j := by rw [iter_succ, h11]; exact step_even_form (by decide) (by decide) j
  have h13 : iter 13 (17308899259967393 + 27390260577042432 * j) = 513435366231943 + 812479653347328 * j := by rw [iter_succ, h12]; exact step_even_form (by decide) (by decide) j
  have h14 : iter 14 (17308899259967393 + 27390260577042432 * j) = 770153049347915 + 1218719480020992 * j := by rw [iter_succ, h13]; exact step_odd_form (by decide) (by decide) j
  have h15 : iter 15 (17308899259967393 + 27390260577042432 * j) = 1155229574021873 + 1828079220031488 * j := by rw [iter_succ, h14]; exact step_odd_form (by decide) (by decide) j
  have h16 : iter 16 (17308899259967393 + 27390260577042432 * j) = 1732844361032810 + 2742118830047232 * j := by rw [iter_succ, h15]; exact step_odd_form (by decide) (by decide) j
  have h17 : iter 17 (17308899259967393 + 27390260577042432 * j) = 866422180516405 + 1371059415023616 * j := by rw [iter_succ, h16]; exact step_even_form (by decide) (by decide) j
  have h18 : iter 18 (17308899259967393 + 27390260577042432 * j) = 1299633270774608 + 2056589122535424 * j := by rw [iter_succ, h17]; exact step_odd_form (by decide) (by decide) j
  have h19 : iter 19 (17308899259967393 + 27390260577042432 * j) = 649816635387304 + 1028294561267712 * j := by rw [iter_succ, h18]; exact step_even_form (by decide) (by decide) j
  have h20 : iter 20 (17308899259967393 + 27390260577042432 * j) = 324908317693652 + 514147280633856 * j := by rw [iter_succ, h19]; exact step_even_form (by decide) (by decide) j
  have h21 : iter 21 (17308899259967393 + 27390260577042432 * j) = 162454158846826 + 257073640316928 * j := by rw [iter_succ, h20]; exact step_even_form (by decide) (by decide) j
  have h22 : iter 22 (17308899259967393 + 27390260577042432 * j) = 81227079423413 + 128536820158464 * j := by rw [iter_succ, h21]; exact step_even_form (by decide) (by decide) j
  have h23 : iter 23 (17308899259967393 + 27390260577042432 * j) = 121840619135120 + 192805230237696 * j := by rw [iter_succ, h22]; exact step_odd_form (by decide) (by decide) j
  have h24 : iter 24 (17308899259967393 + 27390260577042432 * j) = 60920309567560 + 96402615118848 * j := by rw [iter_succ, h23]; exact step_even_form (by decide) (by decide) j
  have h25 : iter 25 (17308899259967393 + 27390260577042432 * j) = 30460154783780 + 48201307559424 * j := by rw [iter_succ, h24]; exact step_even_form (by decide) (by decide) j
  have h26 : iter 26 (17308899259967393 + 27390260577042432 * j) = 15230077391890 + 24100653779712 * j := by rw [iter_succ, h25]; exact step_even_form (by decide) (by decide) j
  have h27 : iter 27 (17308899259967393 + 27390260577042432 * j) = 7615038695945 + 12050326889856 * j := by rw [iter_succ, h26]; exact step_even_form (by decide) (by decide) j
  have h28 : iter 28 (17308899259967393 + 27390260577042432 * j) = 11422558043918 + 18075490334784 * j := by rw [iter_succ, h27]; exact step_odd_form (by decide) (by decide) j
  have h29 : iter 29 (17308899259967393 + 27390260577042432 * j) = 5711279021959 + 9037745167392 * j := by rw [iter_succ, h28]; exact step_even_form (by decide) (by decide) j
  have h30 : iter 30 (17308899259967393 + 27390260577042432 * j) = 8566918532939 + 13556617751088 * j := by rw [iter_succ, h29]; exact step_odd_form (by decide) (by decide) j
  have h31 : iter 31 (17308899259967393 + 27390260577042432 * j) = 12850377799409 + 20334926626632 * j := by rw [iter_succ, h30]; exact step_odd_form (by decide) (by decide) j
  have h32 : iter 32 (17308899259967393 + 27390260577042432 * j) = 19275566699114 + 30502389939948 * j := by rw [iter_succ, h31]; exact step_odd_form (by decide) (by decide) j
  have h33 : iter 33 (17308899259967393 + 27390260577042432 * j) = 9637783349557 + 15251194969974 * j := by rw [iter_succ, h32]; exact step_even_form (by decide) (by decide) j
  have h34 : iter 34 (17308899259967393 + 27390260577042432 * j) = 14456675024336 + 22876792454961 * j := by rw [iter_succ, h33]; exact step_odd_form (by decide) (by decide) j
  exact h34

/-- Clock-13 arms are consecutive: upper = lower - 1. -/
theorem clock13_consecutive (j : Nat) :
    iter 13 (9 * (93970 + 147456 * j) - 1) + 1 =
      iter 13 (93970 + 147456 * j) := by
  have h := clock13_upper j
  have h' : 9 * (93970 + 147456 * j) - 1 = 845729 + 1327104 * j := by omega
  rw [h', h, clock13_lower j]; omega

/-- B17 odd-slope relation `Y = 3X - 2`. -/
theorem b17_relation (j : Nat) :
    iter 23 (9 * (16019218 + 75497472 * j) - 1) + 2 =
      3 * iter 23 (16019218 + 75497472 * j) := by
  have h := b17_upper j
  have h' : 9 * (16019218 + 75497472 * j) - 1 = 144172961 + 679477248 * j := by omega
  rw [h', h, b17_lower j]; omega

/-- B18 odd-slope relation `Y = 81X - 1`. -/
theorem b18_relation (j : Nat) :
    iter 24 (9 * (129265426 + 150994944 * j) - 1) + 1 =
      81 * iter 24 (129265426 + 150994944 * j) := by
  have h := b18_upper j
  have h' : 9 * (129265426 + 150994944 * j) - 1 = 1163388833 + 1358954496 * j := by omega
  rw [h', h, b18_lower j]; omega

/-- B19 odd-slope relation `Y = 27X - 7`. -/
theorem b19_relation (j : Nat) :
    iter 25 (9 * (53767954 + 301989888 * j) - 1) + 7 =
      27 * iter 25 (53767954 + 301989888 * j) := by
  have h := b19_upper j
  have h' : 9 * (53767954 + 301989888 * j) - 1 = 483911585 + 2717908992 * j := by omega
  rw [h', h, b19_lower j]; omega

/-- T3.1 residual odd-slope relation `Y = 27X - 7`. -/
theorem t31_relation (s : Nat) :
    iter 34 (9 * (1923211028885266 + 3043362286338048 * s) - 1) + 7 =
      27 * iter 34 (1923211028885266 + 3043362286338048 * s) := by
  have h := t31_upper s
  have h' : 9 * (1923211028885266 + 3043362286338048 * s) - 1 =
      17308899259967393 + 27390260577042432 * s := by omega
  rw [h', h, t31_lower s]; omega

end CollatzConjecture.GuardedDeepTileArms
