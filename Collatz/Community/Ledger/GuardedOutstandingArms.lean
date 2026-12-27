/-!
# Guarded outstanding-cell arm relations, indices 0-14 and 28 (n-9e1770b73d)

Exact fixed-clock affine arm identities for the sixteen outstanding
Guarded Height-1 cells not covered by `GuardedDeepTileArms` (indices
16-18, i.e. B17-B19).  Buyer `B = 82 + 576*(r + s*j)`, companion
`9*B - 1`, shortcut `T`.  After the listed clock both arms are affine
with odd slope and satisfy the stated relation
`3^max(-e,0) * Y = 3^max(e,0) * X + D` in Nat-safe form.

Scope: absorption-input identities only.  No cell is closed pointwise,
no Guarded Below transport or payment is proved, neither callback is
discharged, and Collatz is not proved.  Attribution: cell table
n-9e1770b73d (board cells kolpakovalexander, Guarded rank anton);
formalized here, not originated.
-/

namespace CollatzConjecture.GuardedOutstandingArms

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
  rw [if_pos (by omega), hsum, Nat.mul_div_cancel_left _ (by decide : 0 < 2),
    Nat.mul_div_cancel_left _ (by decide : 0 < 2),
    Nat.mul_div_cancel_left _ (by decide : 0 < 2)]

theorem step_odd_form {a b : Nat} (ha : a % 2 = 1) (hb : b % 2 = 0) (j : Nat) :
    T (a + b * j) = (3 * a + 1) / 2 + (3 * b / 2) * j := by
  obtain ⟨a', rfl⟩ : ∃ a', a = 2 * a' + 1 := ⟨a / 2, by omega⟩
  obtain ⟨b', rfl⟩ : ∃ b', b = 2 * b' := ⟨b / 2, by omega⟩
  have hsum : 3 * (2 * a' + 1 + 2 * b' * j) + 1 = 2 * (3 * a' + 2 + 3 * b' * j) := by
    have h1 : 3 * (2 * b' * j) = 2 * (3 * b' * j) := by
      rw [← Nat.mul_assoc 3 (2 * b') j, ← Nat.mul_assoc 3 2 b', Nat.mul_comm 3 2,
        Nat.mul_assoc 2 3 b', Nat.mul_assoc 2 (3 * b') j]
    omega
  have hdiv : 3 * (2 * b') / 2 = 3 * b' := by
    rw [show 3 * (2 * b') = 2 * (3 * b') from by
      rw [← Nat.mul_assoc 3 2 b', Nat.mul_comm 3 2, Nat.mul_assoc 2 3 b'],
      Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  unfold T
  rw [if_neg (by omega), hsum, Nat.mul_div_cancel_left _ (by decide : 0 < 2), hdiv]
  omega


theorem cell0_lower (j : Nat) : iter 7 (82 + 1152 * j) = 161 + 2187 * j := by
  have h1 : iter 1 (82 + 1152 * j) = 41 + 576 * j := step_even_form (by decide) (by decide) j
  have h2 : iter 2 (82 + 1152 * j) = 62 + 864 * j := by rw [iter_succ, h1]; exact step_odd_form (by decide) (by decide) j
  have h3 : iter 3 (82 + 1152 * j) = 31 + 432 * j := by rw [iter_succ, h2]; exact step_even_form (by decide) (by decide) j
  have h4 : iter 4 (82 + 1152 * j) = 47 + 648 * j := by rw [iter_succ, h3]; exact step_odd_form (by decide) (by decide) j
  have h5 : iter 5 (82 + 1152 * j) = 71 + 972 * j := by rw [iter_succ, h4]; exact step_odd_form (by decide) (by decide) j
  have h6 : iter 6 (82 + 1152 * j) = 107 + 1458 * j := by rw [iter_succ, h5]; exact step_odd_form (by decide) (by decide) j
  have h7 : iter 7 (82 + 1152 * j) = 161 + 2187 * j := by rw [iter_succ, h6]; exact step_odd_form (by decide) (by decide) j
  exact h7

theorem cell0_upper (j : Nat) : iter 7 (737 + 10368 * j) = 1403 + 19683 * j := by
  have h1 : iter 1 (737 + 10368 * j) = 1106 + 15552 * j := step_odd_form (by decide) (by decide) j
  have h2 : iter 2 (737 + 10368 * j) = 553 + 7776 * j := by rw [iter_succ, h1]; exact step_even_form (by decide) (by decide) j
  have h3 : iter 3 (737 + 10368 * j) = 830 + 11664 * j := by rw [iter_succ, h2]; exact step_odd_form (by decide) (by decide) j
  have h4 : iter 4 (737 + 10368 * j) = 415 + 5832 * j := by rw [iter_succ, h3]; exact step_even_form (by decide) (by decide) j
  have h5 : iter 5 (737 + 10368 * j) = 623 + 8748 * j := by rw [iter_succ, h4]; exact step_odd_form (by decide) (by decide) j
  have h6 : iter 6 (737 + 10368 * j) = 935 + 13122 * j := by rw [iter_succ, h5]; exact step_odd_form (by decide) (by decide) j
  have h7 : iter 7 (737 + 10368 * j) = 1403 + 19683 * j := by rw [iter_succ, h6]; exact step_odd_form (by decide) (by decide) j
  exact h7

/-- Cell 0 relation: `1 * Y + 46 = 9 * X` at clock 7. -/
theorem cell0_relation (j : Nat) :
    1 * iter 7 (9 * (82 + 1152 * j) - 1) + 46 =
      9 * iter 7 (82 + 1152 * j) := by
  have h := cell0_upper j
  have h' : 9 * (82 + 1152 * j) - 1 = 737 + 10368 * j := by omega
  rw [h', h, cell0_lower j]; omega

theorem cell1_lower (j : Nat) : iter 8 (658 + 2304 * j) = 209 + 729 * j := by
  have h1 : iter 1 (658 + 2304 * j) = 329 + 1152 * j := step_even_form (by decide) (by decide) j
  have h2 : iter 2 (658 + 2304 * j) = 494 + 1728 * j := by rw [iter_succ, h1]; exact step_odd_form (by decide) (by decide) j
  have h3 : iter 3 (658 + 2304 * j) = 247 + 864 * j := by rw [iter_succ, h2]; exact step_even_form (by decide) (by decide) j
  have h4 : iter 4 (658 + 2304 * j) = 371 + 1296 * j := by rw [iter_succ, h3]; exact step_odd_form (by decide) (by decide) j
  have h5 : iter 5 (658 + 2304 * j) = 557 + 1944 * j := by rw [iter_succ, h4]; exact step_odd_form (by decide) (by decide) j
  have h6 : iter 6 (658 + 2304 * j) = 836 + 2916 * j := by rw [iter_succ, h5]; exact step_odd_form (by decide) (by decide) j
  have h7 : iter 7 (658 + 2304 * j) = 418 + 1458 * j := by rw [iter_succ, h6]; exact step_even_form (by decide) (by decide) j
  have h8 : iter 8 (658 + 2304 * j) = 209 + 729 * j := by rw [iter_succ, h7]; exact step_even_form (by decide) (by decide) j
  exact h8

theorem cell1_upper (j : Nat) : iter 8 (5921 + 20736 * j) = 1874 + 6561 * j := by
  have h1 : iter 1 (5921 + 20736 * j) = 8882 + 31104 * j := step_odd_form (by decide) (by decide) j
  have h2 : iter 2 (5921 + 20736 * j) = 4441 + 15552 * j := by rw [iter_succ, h1]; exact step_even_form (by decide) (by decide) j
  have h3 : iter 3 (5921 + 20736 * j) = 6662 + 23328 * j := by rw [iter_succ, h2]; exact step_odd_form (by decide) (by decide) j
  have h4 : iter 4 (5921 + 20736 * j) = 3331 + 11664 * j := by rw [iter_succ, h3]; exact step_even_form (by decide) (by decide) j
  have h5 : iter 5 (5921 + 20736 * j) = 4997 + 17496 * j := by rw [iter_succ, h4]; exact step_odd_form (by decide) (by decide) j
  have h6 : iter 6 (5921 + 20736 * j) = 7496 + 26244 * j := by rw [iter_succ, h5]; exact step_odd_form (by decide) (by decide) j
  have h7 : iter 7 (5921 + 20736 * j) = 3748 + 13122 * j := by rw [iter_succ, h6]; exact step_even_form (by decide) (by decide) j
  have h8 : iter 8 (5921 + 20736 * j) = 1874 + 6561 * j := by rw [iter_succ, h7]; exact step_even_form (by decide) (by decide) j
  exact h8

/-- Cell 1 relation: `1 * Y + 7 = 9 * X` at clock 8. -/
theorem cell1_relation (j : Nat) :
    1 * iter 8 (9 * (658 + 2304 * j) - 1) + 7 =
      9 * iter 8 (658 + 2304 * j) := by
  have h := cell1_upper j
  have h' : 9 * (658 + 2304 * j) - 1 = 5921 + 20736 * j := by omega
  rw [h', h, cell1_lower j]; omega

theorem cell2_lower (j : Nat) : iter 9 (4114 + 4608 * j) = 1954 + 2187 * j := by
  have h1 : iter 1 (4114 + 4608 * j) = 2057 + 2304 * j := step_even_form (by decide) (by decide) j
  have h2 : iter 2 (4114 + 4608 * j) = 3086 + 3456 * j := by rw [iter_succ, h1]; exact step_odd_form (by decide) (by decide) j
  have h3 : iter 3 (4114 + 4608 * j) = 1543 + 1728 * j := by rw [iter_succ, h2]; exact step_even_form (by decide) (by decide) j
  have h4 : iter 4 (4114 + 4608 * j) = 2315 + 2592 * j := by rw [iter_succ, h3]; exact step_odd_form (by decide) (by decide) j
  have h5 : iter 5 (4114 + 4608 * j) = 3473 + 3888 * j := by rw [iter_succ, h4]; exact step_odd_form (by decide) (by decide) j
  have h6 : iter 6 (4114 + 4608 * j) = 5210 + 5832 * j := by rw [iter_succ, h5]; exact step_odd_form (by decide) (by decide) j
  have h7 : iter 7 (4114 + 4608 * j) = 2605 + 2916 * j := by rw [iter_succ, h6]; exact step_even_form (by decide) (by decide) j
  have h8 : iter 8 (4114 + 4608 * j) = 3908 + 4374 * j := by rw [iter_succ, h7]; exact step_odd_form (by decide) (by decide) j
  have h9 : iter 9 (4114 + 4608 * j) = 1954 + 2187 * j := by rw [iter_succ, h8]; exact step_even_form (by decide) (by decide) j
  exact h9

theorem cell2_upper (j : Nat) : iter 9 (37025 + 41472 * j) = 52721 + 59049 * j := by
  have h1 : iter 1 (37025 + 41472 * j) = 55538 + 62208 * j := step_odd_form (by decide) (by decide) j
  have h2 : iter 2 (37025 + 41472 * j) = 27769 + 31104 * j := by rw [iter_succ, h1]; exact step_even_form (by decide) (by decide) j
  have h3 : iter 3 (37025 + 41472 * j) = 41654 + 46656 * j := by rw [iter_succ, h2]; exact step_odd_form (by decide) (by decide) j
  have h4 : iter 4 (37025 + 41472 * j) = 20827 + 23328 * j := by rw [iter_succ, h3]; exact step_even_form (by decide) (by decide) j
  have h5 : iter 5 (37025 + 41472 * j) = 31241 + 34992 * j := by rw [iter_succ, h4]; exact step_odd_form (by decide) (by decide) j
  have h6 : iter 6 (37025 + 41472 * j) = 46862 + 52488 * j := by rw [iter_succ, h5]; exact step_odd_form (by decide) (by decide) j
  have h7 : iter 7 (37025 + 41472 * j) = 23431 + 26244 * j := by rw [iter_succ, h6]; exact step_even_form (by decide) (by decide) j
  have h8 : iter 8 (37025 + 41472 * j) = 35147 + 39366 * j := by rw [iter_succ, h7]; exact step_odd_form (by decide) (by decide) j
  have h9 : iter 9 (37025 + 41472 * j) = 52721 + 59049 * j := by rw [iter_succ, h8]; exact step_odd_form (by decide) (by decide) j
  exact h9

/-- Cell 2 relation: `1 * Y + 37 = 27 * X` at clock 9. -/
theorem cell2_relation (j : Nat) :
    1 * iter 9 (9 * (4114 + 4608 * j) - 1) + 37 =
      27 * iter 9 (4114 + 4608 * j) := by
  have h := cell2_upper j
  have h' : 9 * (4114 + 4608 * j) - 1 = 37025 + 41472 * j := by omega
  rw [h', h, cell2_lower j]; omega

theorem cell3_lower (j : Nat) : iter 10 (6418 + 9216 * j) = 13715 + 19683 * j := by
  have h1 : iter 1 (6418 + 9216 * j) = 3209 + 4608 * j := step_even_form (by decide) (by decide) j
  have h2 : iter 2 (6418 + 9216 * j) = 4814 + 6912 * j := by rw [iter_succ, h1]; exact step_odd_form (by decide) (by decide) j
  have h3 : iter 3 (6418 + 9216 * j) = 2407 + 3456 * j := by rw [iter_succ, h2]; exact step_even_form (by decide) (by decide) j
  have h4 : iter 4 (6418 + 9216 * j) = 3611 + 5184 * j := by rw [iter_succ, h3]; exact step_odd_form (by decide) (by decide) j
  have h5 : iter 5 (6418 + 9216 * j) = 5417 + 7776 * j := by rw [iter_succ, h4]; exact step_odd_form (by decide) (by decide) j
  have h6 : iter 6 (6418 + 9216 * j) = 8126 + 11664 * j := by rw [iter_succ, h5]; exact step_odd_form (by decide) (by decide) j
  have h7 : iter 7 (6418 + 9216 * j) = 4063 + 5832 * j := by rw [iter_succ, h6]; exact step_even_form (by decide) (by decide) j
  have h8 : iter 8 (6418 + 9216 * j) = 6095 + 8748 * j := by rw [iter_succ, h7]; exact step_odd_form (by decide) (by decide) j
  have h9 : iter 9 (6418 + 9216 * j) = 9143 + 13122 * j := by rw [iter_succ, h8]; exact step_odd_form (by decide) (by decide) j
  have h10 : iter 10 (6418 + 9216 * j) = 13715 + 19683 * j := by rw [iter_succ, h9]; exact step_odd_form (by decide) (by decide) j
  exact h10

theorem cell3_upper (j : Nat) : iter 10 (57761 + 82944 * j) = 41123 + 59049 * j := by
  have h1 : iter 1 (57761 + 82944 * j) = 86642 + 124416 * j := step_odd_form (by decide) (by decide) j
  have h2 : iter 2 (57761 + 82944 * j) = 43321 + 62208 * j := by rw [iter_succ, h1]; exact step_even_form (by decide) (by decide) j
  have h3 : iter 3 (57761 + 82944 * j) = 64982 + 93312 * j := by rw [iter_succ, h2]; exact step_odd_form (by decide) (by decide) j
  have h4 : iter 4 (57761 + 82944 * j) = 32491 + 46656 * j := by rw [iter_succ, h3]; exact step_even_form (by decide) (by decide) j
  have h5 : iter 5 (57761 + 82944 * j) = 48737 + 69984 * j := by rw [iter_succ, h4]; exact step_odd_form (by decide) (by decide) j
  have h6 : iter 6 (57761 + 82944 * j) = 73106 + 104976 * j := by rw [iter_succ, h5]; exact step_odd_form (by decide) (by decide) j
  have h7 : iter 7 (57761 + 82944 * j) = 36553 + 52488 * j := by rw [iter_succ, h6]; exact step_even_form (by decide) (by decide) j
  have h8 : iter 8 (57761 + 82944 * j) = 54830 + 78732 * j := by rw [iter_succ, h7]; exact step_odd_form (by decide) (by decide) j
  have h9 : iter 9 (57761 + 82944 * j) = 27415 + 39366 * j := by rw [iter_succ, h8]; exact step_even_form (by decide) (by decide) j
  have h10 : iter 10 (57761 + 82944 * j) = 41123 + 59049 * j := by rw [iter_succ, h9]; exact step_odd_form (by decide) (by decide) j
  exact h10

/-- Cell 3 relation: `1 * Y + 22 = 3 * X` at clock 10. -/
theorem cell3_relation (j : Nat) :
    1 * iter 10 (9 * (6418 + 9216 * j) - 1) + 22 =
      3 * iter 10 (6418 + 9216 * j) := by
  have h := cell3_upper j
  have h' : 9 * (6418 + 9216 * j) - 1 = 57761 + 82944 * j := by omega
  rw [h', h, cell3_lower j]; omega

theorem cell4_lower (j : Nat) : iter 11 (11026 + 18432 * j) = 3926 + 6561 * j := by
  have h1 : iter 1 (11026 + 18432 * j) = 5513 + 9216 * j := step_even_form (by decide) (by decide) j
  have h2 : iter 2 (11026 + 18432 * j) = 8270 + 13824 * j := by rw [iter_succ, h1]; exact step_odd_form (by decide) (by decide) j
  have h3 : iter 3 (11026 + 18432 * j) = 4135 + 6912 * j := by rw [iter_succ, h2]; exact step_even_form (by decide) (by decide) j
  have h4 : iter 4 (11026 + 18432 * j) = 6203 + 10368 * j := by rw [iter_succ, h3]; exact step_odd_form (by decide) (by decide) j
  have h5 : iter 5 (11026 + 18432 * j) = 9305 + 15552 * j := by rw [iter_succ, h4]; exact step_odd_form (by decide) (by decide) j
  have h6 : iter 6 (11026 + 18432 * j) = 13958 + 23328 * j := by rw [iter_succ, h5]; exact step_odd_form (by decide) (by decide) j
  have h7 : iter 7 (11026 + 18432 * j) = 6979 + 11664 * j := by rw [iter_succ, h6]; exact step_even_form (by decide) (by decide) j
  have h8 : iter 8 (11026 + 18432 * j) = 10469 + 17496 * j := by rw [iter_succ, h7]; exact step_odd_form (by decide) (by decide) j
  have h9 : iter 9 (11026 + 18432 * j) = 15704 + 26244 * j := by rw [iter_succ, h8]; exact step_odd_form (by decide) (by decide) j
  have h10 : iter 10 (11026 + 18432 * j) = 7852 + 13122 * j := by rw [iter_succ, h9]; exact step_even_form (by decide) (by decide) j
  have h11 : iter 11 (11026 + 18432 * j) = 3926 + 6561 * j := by rw [iter_succ, h10]; exact step_even_form (by decide) (by decide) j
  exact h11

theorem cell4_upper (j : Nat) : iter 11 (99233 + 165888 * j) = 35324 + 59049 * j := by
  have h1 : iter 1 (99233 + 165888 * j) = 148850 + 248832 * j := step_odd_form (by decide) (by decide) j
  have h2 : iter 2 (99233 + 165888 * j) = 74425 + 124416 * j := by rw [iter_succ, h1]; exact step_even_form (by decide) (by decide) j
  have h3 : iter 3 (99233 + 165888 * j) = 111638 + 186624 * j := by rw [iter_succ, h2]; exact step_odd_form (by decide) (by decide) j
  have h4 : iter 4 (99233 + 165888 * j) = 55819 + 93312 * j := by rw [iter_succ, h3]; exact step_even_form (by decide) (by decide) j
  have h5 : iter 5 (99233 + 165888 * j) = 83729 + 139968 * j := by rw [iter_succ, h4]; exact step_odd_form (by decide) (by decide) j
  have h6 : iter 6 (99233 + 165888 * j) = 125594 + 209952 * j := by rw [iter_succ, h5]; exact step_odd_form (by decide) (by decide) j
  have h7 : iter 7 (99233 + 165888 * j) = 62797 + 104976 * j := by rw [iter_succ, h6]; exact step_even_form (by decide) (by decide) j
  have h8 : iter 8 (99233 + 165888 * j) = 94196 + 157464 * j := by rw [iter_succ, h7]; exact step_odd_form (by decide) (by decide) j
  have h9 : iter 9 (99233 + 165888 * j) = 47098 + 78732 * j := by rw [iter_succ, h8]; exact step_even_form (by decide) (by decide) j
  have h10 : iter 10 (99233 + 165888 * j) = 23549 + 39366 * j := by rw [iter_succ, h9]; exact step_even_form (by decide) (by decide) j
  have h11 : iter 11 (99233 + 165888 * j) = 35324 + 59049 * j := by rw [iter_succ, h10]; exact step_odd_form (by decide) (by decide) j
  exact h11

/-- Cell 4 relation: `1 * Y + 10 = 9 * X` at clock 11. -/
theorem cell4_relation (j : Nat) :
    1 * iter 11 (9 * (11026 + 18432 * j) - 1) + 10 =
      9 * iter 11 (11026 + 18432 * j) := by
  have h := cell4_upper j
  have h' : 9 * (11026 + 18432 * j) - 1 = 99233 + 165888 * j := by omega
  rw [h', h, cell4_lower j]; omega

theorem cell5_lower (j : Nat) : iter 12 (1810 + 36864 * j) = 2906 + 59049 * j := by
  have h1 : iter 1 (1810 + 36864 * j) = 905 + 18432 * j := step_even_form (by decide) (by decide) j
  have h2 : iter 2 (1810 + 36864 * j) = 1358 + 27648 * j := by rw [iter_succ, h1]; exact step_odd_form (by decide) (by decide) j
  have h3 : iter 3 (1810 + 36864 * j) = 679 + 13824 * j := by rw [iter_succ, h2]; exact step_even_form (by decide) (by decide) j
  have h4 : iter 4 (1810 + 36864 * j) = 1019 + 20736 * j := by rw [iter_succ, h3]; exact step_odd_form (by decide) (by decide) j
  have h5 : iter 5 (1810 + 36864 * j) = 1529 + 31104 * j := by rw [iter_succ, h4]; exact step_odd_form (by decide) (by decide) j
  have h6 : iter 6 (1810 + 36864 * j) = 2294 + 46656 * j := by rw [iter_succ, h5]; exact step_odd_form (by decide) (by decide) j
  have h7 : iter 7 (1810 + 36864 * j) = 1147 + 23328 * j := by rw [iter_succ, h6]; exact step_even_form (by decide) (by decide) j
  have h8 : iter 8 (1810 + 36864 * j) = 1721 + 34992 * j := by rw [iter_succ, h7]; exact step_odd_form (by decide) (by decide) j
  have h9 : iter 9 (1810 + 36864 * j) = 2582 + 52488 * j := by rw [iter_succ, h8]; exact step_odd_form (by decide) (by decide) j
  have h10 : iter 10 (1810 + 36864 * j) = 1291 + 26244 * j := by rw [iter_succ, h9]; exact step_even_form (by decide) (by decide) j
  have h11 : iter 11 (1810 + 36864 * j) = 1937 + 39366 * j := by rw [iter_succ, h10]; exact step_odd_form (by decide) (by decide) j
  have h12 : iter 12 (1810 + 36864 * j) = 2906 + 59049 * j := by rw [iter_succ, h11]; exact step_odd_form (by decide) (by decide) j
  exact h12

theorem cell5_upper (j : Nat) : iter 12 (16289 + 331776 * j) = 2900 + 59049 * j := by
  have h1 : iter 1 (16289 + 331776 * j) = 24434 + 497664 * j := step_odd_form (by decide) (by decide) j
  have h2 : iter 2 (16289 + 331776 * j) = 12217 + 248832 * j := by rw [iter_succ, h1]; exact step_even_form (by decide) (by decide) j
  have h3 : iter 3 (16289 + 331776 * j) = 18326 + 373248 * j := by rw [iter_succ, h2]; exact step_odd_form (by decide) (by decide) j
  have h4 : iter 4 (16289 + 331776 * j) = 9163 + 186624 * j := by rw [iter_succ, h3]; exact step_even_form (by decide) (by decide) j
  have h5 : iter 5 (16289 + 331776 * j) = 13745 + 279936 * j := by rw [iter_succ, h4]; exact step_odd_form (by decide) (by decide) j
  have h6 : iter 6 (16289 + 331776 * j) = 20618 + 419904 * j := by rw [iter_succ, h5]; exact step_odd_form (by decide) (by decide) j
  have h7 : iter 7 (16289 + 331776 * j) = 10309 + 209952 * j := by rw [iter_succ, h6]; exact step_even_form (by decide) (by decide) j
  have h8 : iter 8 (16289 + 331776 * j) = 15464 + 314928 * j := by rw [iter_succ, h7]; exact step_odd_form (by decide) (by decide) j
  have h9 : iter 9 (16289 + 331776 * j) = 7732 + 157464 * j := by rw [iter_succ, h8]; exact step_even_form (by decide) (by decide) j
  have h10 : iter 10 (16289 + 331776 * j) = 3866 + 78732 * j := by rw [iter_succ, h9]; exact step_even_form (by decide) (by decide) j
  have h11 : iter 11 (16289 + 331776 * j) = 1933 + 39366 * j := by rw [iter_succ, h10]; exact step_even_form (by decide) (by decide) j
  have h12 : iter 12 (16289 + 331776 * j) = 2900 + 59049 * j := by rw [iter_succ, h11]; exact step_odd_form (by decide) (by decide) j
  exact h12

/-- Cell 5 relation: `1 * Y + 6 = 1 * X` at clock 12. -/
theorem cell5_relation (j : Nat) :
    1 * iter 12 (9 * (1810 + 36864 * j) - 1) + 6 =
      1 * iter 12 (1810 + 36864 * j) := by
  have h := cell5_upper j
  have h' : 9 * (1810 + 36864 * j) - 1 = 16289 + 331776 * j := by omega
  rw [h', h, cell5_lower j]; omega

theorem cell6_lower (j : Nat) : iter 13 (57106 + 73728 * j) = 45740 + 59049 * j := by
  have h1 : iter 1 (57106 + 73728 * j) = 28553 + 36864 * j := step_even_form (by decide) (by decide) j
  have h2 : iter 2 (57106 + 73728 * j) = 42830 + 55296 * j := by rw [iter_succ, h1]; exact step_odd_form (by decide) (by decide) j
  have h3 : iter 3 (57106 + 73728 * j) = 21415 + 27648 * j := by rw [iter_succ, h2]; exact step_even_form (by decide) (by decide) j
  have h4 : iter 4 (57106 + 73728 * j) = 32123 + 41472 * j := by rw [iter_succ, h3]; exact step_odd_form (by decide) (by decide) j
  have h5 : iter 5 (57106 + 73728 * j) = 48185 + 62208 * j := by rw [iter_succ, h4]; exact step_odd_form (by decide) (by decide) j
  have h6 : iter 6 (57106 + 73728 * j) = 72278 + 93312 * j := by rw [iter_succ, h5]; exact step_odd_form (by decide) (by decide) j
  have h7 : iter 7 (57106 + 73728 * j) = 36139 + 46656 * j := by rw [iter_succ, h6]; exact step_even_form (by decide) (by decide) j
  have h8 : iter 8 (57106 + 73728 * j) = 54209 + 69984 * j := by rw [iter_succ, h7]; exact step_odd_form (by decide) (by decide) j
  have h9 : iter 9 (57106 + 73728 * j) = 81314 + 104976 * j := by rw [iter_succ, h8]; exact step_odd_form (by decide) (by decide) j
  have h10 : iter 10 (57106 + 73728 * j) = 40657 + 52488 * j := by rw [iter_succ, h9]; exact step_even_form (by decide) (by decide) j
  have h11 : iter 11 (57106 + 73728 * j) = 60986 + 78732 * j := by rw [iter_succ, h10]; exact step_odd_form (by decide) (by decide) j
  have h12 : iter 12 (57106 + 73728 * j) = 30493 + 39366 * j := by rw [iter_succ, h11]; exact step_even_form (by decide) (by decide) j
  have h13 : iter 13 (57106 + 73728 * j) = 45740 + 59049 * j := by rw [iter_succ, h12]; exact step_odd_form (by decide) (by decide) j
  exact h13

theorem cell6_upper (j : Nat) : iter 13 (513953 + 663552 * j) = 45737 + 59049 * j := by
  have h1 : iter 1 (513953 + 663552 * j) = 770930 + 995328 * j := step_odd_form (by decide) (by decide) j
  have h2 : iter 2 (513953 + 663552 * j) = 385465 + 497664 * j := by rw [iter_succ, h1]; exact step_even_form (by decide) (by decide) j
  have h3 : iter 3 (513953 + 663552 * j) = 578198 + 746496 * j := by rw [iter_succ, h2]; exact step_odd_form (by decide) (by decide) j
  have h4 : iter 4 (513953 + 663552 * j) = 289099 + 373248 * j := by rw [iter_succ, h3]; exact step_even_form (by decide) (by decide) j
  have h5 : iter 5 (513953 + 663552 * j) = 433649 + 559872 * j := by rw [iter_succ, h4]; exact step_odd_form (by decide) (by decide) j
  have h6 : iter 6 (513953 + 663552 * j) = 650474 + 839808 * j := by rw [iter_succ, h5]; exact step_odd_form (by decide) (by decide) j
  have h7 : iter 7 (513953 + 663552 * j) = 325237 + 419904 * j := by rw [iter_succ, h6]; exact step_even_form (by decide) (by decide) j
  have h8 : iter 8 (513953 + 663552 * j) = 487856 + 629856 * j := by rw [iter_succ, h7]; exact step_odd_form (by decide) (by decide) j
  have h9 : iter 9 (513953 + 663552 * j) = 243928 + 314928 * j := by rw [iter_succ, h8]; exact step_even_form (by decide) (by decide) j
  have h10 : iter 10 (513953 + 663552 * j) = 121964 + 157464 * j := by rw [iter_succ, h9]; exact step_even_form (by decide) (by decide) j
  have h11 : iter 11 (513953 + 663552 * j) = 60982 + 78732 * j := by rw [iter_succ, h10]; exact step_even_form (by decide) (by decide) j
  have h12 : iter 12 (513953 + 663552 * j) = 30491 + 39366 * j := by rw [iter_succ, h11]; exact step_even_form (by decide) (by decide) j
  have h13 : iter 13 (513953 + 663552 * j) = 45737 + 59049 * j := by rw [iter_succ, h12]; exact step_odd_form (by decide) (by decide) j
  exact h13

/-- Cell 6 relation: `1 * Y + 3 = 1 * X` at clock 13. -/
theorem cell6_relation (j : Nat) :
    1 * iter 13 (9 * (57106 + 73728 * j) - 1) + 3 =
      1 * iter 13 (57106 + 73728 * j) := by
  have h := cell6_upper j
  have h' : 9 * (57106 + 73728 * j) - 1 = 513953 + 663552 * j := by omega
  rw [h', h, cell6_lower j]; omega

theorem cell7_lower (j : Nat) : iter 14 (20242 + 147456 * j) = 8108 + 59049 * j := by
  have h1 : iter 1 (20242 + 147456 * j) = 10121 + 73728 * j := step_even_form (by decide) (by decide) j
  have h2 : iter 2 (20242 + 147456 * j) = 15182 + 110592 * j := by rw [iter_succ, h1]; exact step_odd_form (by decide) (by decide) j
  have h3 : iter 3 (20242 + 147456 * j) = 7591 + 55296 * j := by rw [iter_succ, h2]; exact step_even_form (by decide) (by decide) j
  have h4 : iter 4 (20242 + 147456 * j) = 11387 + 82944 * j := by rw [iter_succ, h3]; exact step_odd_form (by decide) (by decide) j
  have h5 : iter 5 (20242 + 147456 * j) = 17081 + 124416 * j := by rw [iter_succ, h4]; exact step_odd_form (by decide) (by decide) j
  have h6 : iter 6 (20242 + 147456 * j) = 25622 + 186624 * j := by rw [iter_succ, h5]; exact step_odd_form (by decide) (by decide) j
  have h7 : iter 7 (20242 + 147456 * j) = 12811 + 93312 * j := by rw [iter_succ, h6]; exact step_even_form (by decide) (by decide) j
  have h8 : iter 8 (20242 + 147456 * j) = 19217 + 139968 * j := by rw [iter_succ, h7]; exact step_odd_form (by decide) (by decide) j
  have h9 : iter 9 (20242 + 147456 * j) = 28826 + 209952 * j := by rw [iter_succ, h8]; exact step_odd_form (by decide) (by decide) j
  have h10 : iter 10 (20242 + 147456 * j) = 14413 + 104976 * j := by rw [iter_succ, h9]; exact step_even_form (by decide) (by decide) j
  have h11 : iter 11 (20242 + 147456 * j) = 21620 + 157464 * j := by rw [iter_succ, h10]; exact step_odd_form (by decide) (by decide) j
  have h12 : iter 12 (20242 + 147456 * j) = 10810 + 78732 * j := by rw [iter_succ, h11]; exact step_even_form (by decide) (by decide) j
  have h13 : iter 13 (20242 + 147456 * j) = 5405 + 39366 * j := by rw [iter_succ, h12]; exact step_even_form (by decide) (by decide) j
  have h14 : iter 14 (20242 + 147456 * j) = 8108 + 59049 * j := by rw [iter_succ, h13]; exact step_odd_form (by decide) (by decide) j
  exact h14

theorem cell7_upper (j : Nat) : iter 14 (182177 + 1327104 * j) = 2702 + 19683 * j := by
  have h1 : iter 1 (182177 + 1327104 * j) = 273266 + 1990656 * j := step_odd_form (by decide) (by decide) j
  have h2 : iter 2 (182177 + 1327104 * j) = 136633 + 995328 * j := by rw [iter_succ, h1]; exact step_even_form (by decide) (by decide) j
  have h3 : iter 3 (182177 + 1327104 * j) = 204950 + 1492992 * j := by rw [iter_succ, h2]; exact step_odd_form (by decide) (by decide) j
  have h4 : iter 4 (182177 + 1327104 * j) = 102475 + 746496 * j := by rw [iter_succ, h3]; exact step_even_form (by decide) (by decide) j
  have h5 : iter 5 (182177 + 1327104 * j) = 153713 + 1119744 * j := by rw [iter_succ, h4]; exact step_odd_form (by decide) (by decide) j
  have h6 : iter 6 (182177 + 1327104 * j) = 230570 + 1679616 * j := by rw [iter_succ, h5]; exact step_odd_form (by decide) (by decide) j
  have h7 : iter 7 (182177 + 1327104 * j) = 115285 + 839808 * j := by rw [iter_succ, h6]; exact step_even_form (by decide) (by decide) j
  have h8 : iter 8 (182177 + 1327104 * j) = 172928 + 1259712 * j := by rw [iter_succ, h7]; exact step_odd_form (by decide) (by decide) j
  have h9 : iter 9 (182177 + 1327104 * j) = 86464 + 629856 * j := by rw [iter_succ, h8]; exact step_even_form (by decide) (by decide) j
  have h10 : iter 10 (182177 + 1327104 * j) = 43232 + 314928 * j := by rw [iter_succ, h9]; exact step_even_form (by decide) (by decide) j
  have h11 : iter 11 (182177 + 1327104 * j) = 21616 + 157464 * j := by rw [iter_succ, h10]; exact step_even_form (by decide) (by decide) j
  have h12 : iter 12 (182177 + 1327104 * j) = 10808 + 78732 * j := by rw [iter_succ, h11]; exact step_even_form (by decide) (by decide) j
  have h13 : iter 13 (182177 + 1327104 * j) = 5404 + 39366 * j := by rw [iter_succ, h12]; exact step_even_form (by decide) (by decide) j
  have h14 : iter 14 (182177 + 1327104 * j) = 2702 + 19683 * j := by rw [iter_succ, h13]; exact step_even_form (by decide) (by decide) j
  exact h14

/-- Cell 7 relation: `3 * Y + 2 = 1 * X` at clock 14. -/
theorem cell7_relation (j : Nat) :
    3 * iter 14 (9 * (20242 + 147456 * j) - 1) + 2 =
      1 * iter 14 (20242 + 147456 * j) := by
  have h := cell7_upper j
  have h' : 9 * (20242 + 147456 * j) - 1 = 182177 + 1327104 * j := by omega
  rw [h', h, cell7_lower j]; omega

theorem cell8_lower (j : Nat) : iter 15 (241426 + 294912 * j) = 48341 + 59049 * j := by
  have h1 : iter 1 (241426 + 294912 * j) = 120713 + 147456 * j := step_even_form (by decide) (by decide) j
  have h2 : iter 2 (241426 + 294912 * j) = 181070 + 221184 * j := by rw [iter_succ, h1]; exact step_odd_form (by decide) (by decide) j
  have h3 : iter 3 (241426 + 294912 * j) = 90535 + 110592 * j := by rw [iter_succ, h2]; exact step_even_form (by decide) (by decide) j
  have h4 : iter 4 (241426 + 294912 * j) = 135803 + 165888 * j := by rw [iter_succ, h3]; exact step_odd_form (by decide) (by decide) j
  have h5 : iter 5 (241426 + 294912 * j) = 203705 + 248832 * j := by rw [iter_succ, h4]; exact step_odd_form (by decide) (by decide) j
  have h6 : iter 6 (241426 + 294912 * j) = 305558 + 373248 * j := by rw [iter_succ, h5]; exact step_odd_form (by decide) (by decide) j
  have h7 : iter 7 (241426 + 294912 * j) = 152779 + 186624 * j := by rw [iter_succ, h6]; exact step_even_form (by decide) (by decide) j
  have h8 : iter 8 (241426 + 294912 * j) = 229169 + 279936 * j := by rw [iter_succ, h7]; exact step_odd_form (by decide) (by decide) j
  have h9 : iter 9 (241426 + 294912 * j) = 343754 + 419904 * j := by rw [iter_succ, h8]; exact step_odd_form (by decide) (by decide) j
  have h10 : iter 10 (241426 + 294912 * j) = 171877 + 209952 * j := by rw [iter_succ, h9]; exact step_even_form (by decide) (by decide) j
  have h11 : iter 11 (241426 + 294912 * j) = 257816 + 314928 * j := by rw [iter_succ, h10]; exact step_odd_form (by decide) (by decide) j
  have h12 : iter 12 (241426 + 294912 * j) = 128908 + 157464 * j := by rw [iter_succ, h11]; exact step_even_form (by decide) (by decide) j
  have h13 : iter 13 (241426 + 294912 * j) = 64454 + 78732 * j := by rw [iter_succ, h12]; exact step_even_form (by decide) (by decide) j
  have h14 : iter 14 (241426 + 294912 * j) = 32227 + 39366 * j := by rw [iter_succ, h13]; exact step_even_form (by decide) (by decide) j
  have h15 : iter 15 (241426 + 294912 * j) = 48341 + 59049 * j := by rw [iter_succ, h14]; exact step_odd_form (by decide) (by decide) j
  exact h15

theorem cell8_upper (j : Nat) : iter 15 (2172833 + 2654208 * j) = 48340 + 59049 * j := by
  have h1 : iter 1 (2172833 + 2654208 * j) = 3259250 + 3981312 * j := step_odd_form (by decide) (by decide) j
  have h2 : iter 2 (2172833 + 2654208 * j) = 1629625 + 1990656 * j := by rw [iter_succ, h1]; exact step_even_form (by decide) (by decide) j
  have h3 : iter 3 (2172833 + 2654208 * j) = 2444438 + 2985984 * j := by rw [iter_succ, h2]; exact step_odd_form (by decide) (by decide) j
  have h4 : iter 4 (2172833 + 2654208 * j) = 1222219 + 1492992 * j := by rw [iter_succ, h3]; exact step_even_form (by decide) (by decide) j
  have h5 : iter 5 (2172833 + 2654208 * j) = 1833329 + 2239488 * j := by rw [iter_succ, h4]; exact step_odd_form (by decide) (by decide) j
  have h6 : iter 6 (2172833 + 2654208 * j) = 2749994 + 3359232 * j := by rw [iter_succ, h5]; exact step_odd_form (by decide) (by decide) j
  have h7 : iter 7 (2172833 + 2654208 * j) = 1374997 + 1679616 * j := by rw [iter_succ, h6]; exact step_even_form (by decide) (by decide) j
  have h8 : iter 8 (2172833 + 2654208 * j) = 2062496 + 2519424 * j := by rw [iter_succ, h7]; exact step_odd_form (by decide) (by decide) j
  have h9 : iter 9 (2172833 + 2654208 * j) = 1031248 + 1259712 * j := by rw [iter_succ, h8]; exact step_even_form (by decide) (by decide) j
  have h10 : iter 10 (2172833 + 2654208 * j) = 515624 + 629856 * j := by rw [iter_succ, h9]; exact step_even_form (by decide) (by decide) j
  have h11 : iter 11 (2172833 + 2654208 * j) = 257812 + 314928 * j := by rw [iter_succ, h10]; exact step_even_form (by decide) (by decide) j
  have h12 : iter 12 (2172833 + 2654208 * j) = 128906 + 157464 * j := by rw [iter_succ, h11]; exact step_even_form (by decide) (by decide) j
  have h13 : iter 13 (2172833 + 2654208 * j) = 64453 + 78732 * j := by rw [iter_succ, h12]; exact step_even_form (by decide) (by decide) j
  have h14 : iter 14 (2172833 + 2654208 * j) = 96680 + 118098 * j := by rw [iter_succ, h13]; exact step_odd_form (by decide) (by decide) j
  have h15 : iter 15 (2172833 + 2654208 * j) = 48340 + 59049 * j := by rw [iter_succ, h14]; exact step_even_form (by decide) (by decide) j
  exact h15

/-- Cell 8 relation: `1 * Y + 1 = 1 * X` at clock 15. -/
theorem cell8_relation (j : Nat) :
    1 * iter 15 (9 * (241426 + 294912 * j) - 1) + 1 =
      1 * iter 15 (241426 + 294912 * j) := by
  have h := cell8_upper j
  have h' : 9 * (241426 + 294912 * j) - 1 = 2172833 + 2654208 * j := by omega
  rw [h', h, cell8_lower j]; omega

theorem cell9_lower (j : Nat) : iter 16 (388882 + 589824 * j) = 38933 + 59049 * j := by
  have h1 : iter 1 (388882 + 589824 * j) = 194441 + 294912 * j := step_even_form (by decide) (by decide) j
  have h2 : iter 2 (388882 + 589824 * j) = 291662 + 442368 * j := by rw [iter_succ, h1]; exact step_odd_form (by decide) (by decide) j
  have h3 : iter 3 (388882 + 589824 * j) = 145831 + 221184 * j := by rw [iter_succ, h2]; exact step_even_form (by decide) (by decide) j
  have h4 : iter 4 (388882 + 589824 * j) = 218747 + 331776 * j := by rw [iter_succ, h3]; exact step_odd_form (by decide) (by decide) j
  have h5 : iter 5 (388882 + 589824 * j) = 328121 + 497664 * j := by rw [iter_succ, h4]; exact step_odd_form (by decide) (by decide) j
  have h6 : iter 6 (388882 + 589824 * j) = 492182 + 746496 * j := by rw [iter_succ, h5]; exact step_odd_form (by decide) (by decide) j
  have h7 : iter 7 (388882 + 589824 * j) = 246091 + 373248 * j := by rw [iter_succ, h6]; exact step_even_form (by decide) (by decide) j
  have h8 : iter 8 (388882 + 589824 * j) = 369137 + 559872 * j := by rw [iter_succ, h7]; exact step_odd_form (by decide) (by decide) j
  have h9 : iter 9 (388882 + 589824 * j) = 553706 + 839808 * j := by rw [iter_succ, h8]; exact step_odd_form (by decide) (by decide) j
  have h10 : iter 10 (388882 + 589824 * j) = 276853 + 419904 * j := by rw [iter_succ, h9]; exact step_even_form (by decide) (by decide) j
  have h11 : iter 11 (388882 + 589824 * j) = 415280 + 629856 * j := by rw [iter_succ, h10]; exact step_odd_form (by decide) (by decide) j
  have h12 : iter 12 (388882 + 589824 * j) = 207640 + 314928 * j := by rw [iter_succ, h11]; exact step_even_form (by decide) (by decide) j
  have h13 : iter 13 (388882 + 589824 * j) = 103820 + 157464 * j := by rw [iter_succ, h12]; exact step_even_form (by decide) (by decide) j
  have h14 : iter 14 (388882 + 589824 * j) = 51910 + 78732 * j := by rw [iter_succ, h13]; exact step_even_form (by decide) (by decide) j
  have h15 : iter 15 (388882 + 589824 * j) = 25955 + 39366 * j := by rw [iter_succ, h14]; exact step_even_form (by decide) (by decide) j
  have h16 : iter 16 (388882 + 589824 * j) = 38933 + 59049 * j := by rw [iter_succ, h15]; exact step_odd_form (by decide) (by decide) j
  exact h16

theorem cell9_upper (j : Nat) : iter 16 (3499937 + 5308416 * j) = 116797 + 177147 * j := by
  have h1 : iter 1 (3499937 + 5308416 * j) = 5249906 + 7962624 * j := step_odd_form (by decide) (by decide) j
  have h2 : iter 2 (3499937 + 5308416 * j) = 2624953 + 3981312 * j := by rw [iter_succ, h1]; exact step_even_form (by decide) (by decide) j
  have h3 : iter 3 (3499937 + 5308416 * j) = 3937430 + 5971968 * j := by rw [iter_succ, h2]; exact step_odd_form (by decide) (by decide) j
  have h4 : iter 4 (3499937 + 5308416 * j) = 1968715 + 2985984 * j := by rw [iter_succ, h3]; exact step_even_form (by decide) (by decide) j
  have h5 : iter 5 (3499937 + 5308416 * j) = 2953073 + 4478976 * j := by rw [iter_succ, h4]; exact step_odd_form (by decide) (by decide) j
  have h6 : iter 6 (3499937 + 5308416 * j) = 4429610 + 6718464 * j := by rw [iter_succ, h5]; exact step_odd_form (by decide) (by decide) j
  have h7 : iter 7 (3499937 + 5308416 * j) = 2214805 + 3359232 * j := by rw [iter_succ, h6]; exact step_even_form (by decide) (by decide) j
  have h8 : iter 8 (3499937 + 5308416 * j) = 3322208 + 5038848 * j := by rw [iter_succ, h7]; exact step_odd_form (by decide) (by decide) j
  have h9 : iter 9 (3499937 + 5308416 * j) = 1661104 + 2519424 * j := by rw [iter_succ, h8]; exact step_even_form (by decide) (by decide) j
  have h10 : iter 10 (3499937 + 5308416 * j) = 830552 + 1259712 * j := by rw [iter_succ, h9]; exact step_even_form (by decide) (by decide) j
  have h11 : iter 11 (3499937 + 5308416 * j) = 415276 + 629856 * j := by rw [iter_succ, h10]; exact step_even_form (by decide) (by decide) j
  have h12 : iter 12 (3499937 + 5308416 * j) = 207638 + 314928 * j := by rw [iter_succ, h11]; exact step_even_form (by decide) (by decide) j
  have h13 : iter 13 (3499937 + 5308416 * j) = 103819 + 157464 * j := by rw [iter_succ, h12]; exact step_even_form (by decide) (by decide) j
  have h14 : iter 14 (3499937 + 5308416 * j) = 155729 + 236196 * j := by rw [iter_succ, h13]; exact step_odd_form (by decide) (by decide) j
  have h15 : iter 15 (3499937 + 5308416 * j) = 233594 + 354294 * j := by rw [iter_succ, h14]; exact step_odd_form (by decide) (by decide) j
  have h16 : iter 16 (3499937 + 5308416 * j) = 116797 + 177147 * j := by rw [iter_succ, h15]; exact step_even_form (by decide) (by decide) j
  exact h16

/-- Cell 9 relation: `1 * Y + 2 = 3 * X` at clock 16. -/
theorem cell9_relation (j : Nat) :
    1 * iter 16 (9 * (388882 + 589824 * j) - 1) + 2 =
      3 * iter 16 (388882 + 589824 * j) := by
  have h := cell9_upper j
  have h' : 9 * (388882 + 589824 * j) - 1 = 3499937 + 5308416 * j := by omega
  rw [h', h, cell9_lower j]; omega

theorem cell10_lower (j : Nat) : iter 17 (93970 + 1179648 * j) = 1568 + 19683 * j := by
  have h1 : iter 1 (93970 + 1179648 * j) = 46985 + 589824 * j := step_even_form (by decide) (by decide) j
  have h2 : iter 2 (93970 + 1179648 * j) = 70478 + 884736 * j := by rw [iter_succ, h1]; exact step_odd_form (by decide) (by decide) j
  have h3 : iter 3 (93970 + 1179648 * j) = 35239 + 442368 * j := by rw [iter_succ, h2]; exact step_even_form (by decide) (by decide) j
  have h4 : iter 4 (93970 + 1179648 * j) = 52859 + 663552 * j := by rw [iter_succ, h3]; exact step_odd_form (by decide) (by decide) j
  have h5 : iter 5 (93970 + 1179648 * j) = 79289 + 995328 * j := by rw [iter_succ, h4]; exact step_odd_form (by decide) (by decide) j
  have h6 : iter 6 (93970 + 1179648 * j) = 118934 + 1492992 * j := by rw [iter_succ, h5]; exact step_odd_form (by decide) (by decide) j
  have h7 : iter 7 (93970 + 1179648 * j) = 59467 + 746496 * j := by rw [iter_succ, h6]; exact step_even_form (by decide) (by decide) j
  have h8 : iter 8 (93970 + 1179648 * j) = 89201 + 1119744 * j := by rw [iter_succ, h7]; exact step_odd_form (by decide) (by decide) j
  have h9 : iter 9 (93970 + 1179648 * j) = 133802 + 1679616 * j := by rw [iter_succ, h8]; exact step_odd_form (by decide) (by decide) j
  have h10 : iter 10 (93970 + 1179648 * j) = 66901 + 839808 * j := by rw [iter_succ, h9]; exact step_even_form (by decide) (by decide) j
  have h11 : iter 11 (93970 + 1179648 * j) = 100352 + 1259712 * j := by rw [iter_succ, h10]; exact step_odd_form (by decide) (by decide) j
  have h12 : iter 12 (93970 + 1179648 * j) = 50176 + 629856 * j := by rw [iter_succ, h11]; exact step_even_form (by decide) (by decide) j
  have h13 : iter 13 (93970 + 1179648 * j) = 25088 + 314928 * j := by rw [iter_succ, h12]; exact step_even_form (by decide) (by decide) j
  have h14 : iter 14 (93970 + 1179648 * j) = 12544 + 157464 * j := by rw [iter_succ, h13]; exact step_even_form (by decide) (by decide) j
  have h15 : iter 15 (93970 + 1179648 * j) = 6272 + 78732 * j := by rw [iter_succ, h14]; exact step_even_form (by decide) (by decide) j
  have h16 : iter 16 (93970 + 1179648 * j) = 3136 + 39366 * j := by rw [iter_succ, h15]; exact step_even_form (by decide) (by decide) j
  have h17 : iter 17 (93970 + 1179648 * j) = 1568 + 19683 * j := by rw [iter_succ, h16]; exact step_even_form (by decide) (by decide) j
  exact h17

theorem cell10_upper (j : Nat) : iter 17 (845729 + 10616832 * j) = 127007 + 1594323 * j := by
  have h1 : iter 1 (845729 + 10616832 * j) = 1268594 + 15925248 * j := step_odd_form (by decide) (by decide) j
  have h2 : iter 2 (845729 + 10616832 * j) = 634297 + 7962624 * j := by rw [iter_succ, h1]; exact step_even_form (by decide) (by decide) j
  have h3 : iter 3 (845729 + 10616832 * j) = 951446 + 11943936 * j := by rw [iter_succ, h2]; exact step_odd_form (by decide) (by decide) j
  have h4 : iter 4 (845729 + 10616832 * j) = 475723 + 5971968 * j := by rw [iter_succ, h3]; exact step_even_form (by decide) (by decide) j
  have h5 : iter 5 (845729 + 10616832 * j) = 713585 + 8957952 * j := by rw [iter_succ, h4]; exact step_odd_form (by decide) (by decide) j
  have h6 : iter 6 (845729 + 10616832 * j) = 1070378 + 13436928 * j := by rw [iter_succ, h5]; exact step_odd_form (by decide) (by decide) j
  have h7 : iter 7 (845729 + 10616832 * j) = 535189 + 6718464 * j := by rw [iter_succ, h6]; exact step_even_form (by decide) (by decide) j
  have h8 : iter 8 (845729 + 10616832 * j) = 802784 + 10077696 * j := by rw [iter_succ, h7]; exact step_odd_form (by decide) (by decide) j
  have h9 : iter 9 (845729 + 10616832 * j) = 401392 + 5038848 * j := by rw [iter_succ, h8]; exact step_even_form (by decide) (by decide) j
  have h10 : iter 10 (845729 + 10616832 * j) = 200696 + 2519424 * j := by rw [iter_succ, h9]; exact step_even_form (by decide) (by decide) j
  have h11 : iter 11 (845729 + 10616832 * j) = 100348 + 1259712 * j := by rw [iter_succ, h10]; exact step_even_form (by decide) (by decide) j
  have h12 : iter 12 (845729 + 10616832 * j) = 50174 + 629856 * j := by rw [iter_succ, h11]; exact step_even_form (by decide) (by decide) j
  have h13 : iter 13 (845729 + 10616832 * j) = 25087 + 314928 * j := by rw [iter_succ, h12]; exact step_even_form (by decide) (by decide) j
  have h14 : iter 14 (845729 + 10616832 * j) = 37631 + 472392 * j := by rw [iter_succ, h13]; exact step_odd_form (by decide) (by decide) j
  have h15 : iter 15 (845729 + 10616832 * j) = 56447 + 708588 * j := by rw [iter_succ, h14]; exact step_odd_form (by decide) (by decide) j
  have h16 : iter 16 (845729 + 10616832 * j) = 84671 + 1062882 * j := by rw [iter_succ, h15]; exact step_odd_form (by decide) (by decide) j
  have h17 : iter 17 (845729 + 10616832 * j) = 127007 + 1594323 * j := by rw [iter_succ, h16]; exact step_odd_form (by decide) (by decide) j
  exact h17

/-- Cell 10 relation: `1 * Y + 1 = 81 * X` at clock 17. -/
theorem cell10_relation (j : Nat) :
    1 * iter 17 (9 * (93970 + 1179648 * j) - 1) + 1 =
      81 * iter 17 (93970 + 1179648 * j) := by
  have h := cell10_upper j
  have h' : 9 * (93970 + 1179648 * j) - 1 = 845729 + 10616832 * j := by omega
  rw [h', h, cell10_lower j]; omega

theorem cell11_lower (j : Nat) : iter 18 (683794 + 2359296 * j) = 51344 + 177147 * j := by
  have h1 : iter 1 (683794 + 2359296 * j) = 341897 + 1179648 * j := step_even_form (by decide) (by decide) j
  have h2 : iter 2 (683794 + 2359296 * j) = 512846 + 1769472 * j := by rw [iter_succ, h1]; exact step_odd_form (by decide) (by decide) j
  have h3 : iter 3 (683794 + 2359296 * j) = 256423 + 884736 * j := by rw [iter_succ, h2]; exact step_even_form (by decide) (by decide) j
  have h4 : iter 4 (683794 + 2359296 * j) = 384635 + 1327104 * j := by rw [iter_succ, h3]; exact step_odd_form (by decide) (by decide) j
  have h5 : iter 5 (683794 + 2359296 * j) = 576953 + 1990656 * j := by rw [iter_succ, h4]; exact step_odd_form (by decide) (by decide) j
  have h6 : iter 6 (683794 + 2359296 * j) = 865430 + 2985984 * j := by rw [iter_succ, h5]; exact step_odd_form (by decide) (by decide) j
  have h7 : iter 7 (683794 + 2359296 * j) = 432715 + 1492992 * j := by rw [iter_succ, h6]; exact step_even_form (by decide) (by decide) j
  have h8 : iter 8 (683794 + 2359296 * j) = 649073 + 2239488 * j := by rw [iter_succ, h7]; exact step_odd_form (by decide) (by decide) j
  have h9 : iter 9 (683794 + 2359296 * j) = 973610 + 3359232 * j := by rw [iter_succ, h8]; exact step_odd_form (by decide) (by decide) j
  have h10 : iter 10 (683794 + 2359296 * j) = 486805 + 1679616 * j := by rw [iter_succ, h9]; exact step_even_form (by decide) (by decide) j
  have h11 : iter 11 (683794 + 2359296 * j) = 730208 + 2519424 * j := by rw [iter_succ, h10]; exact step_odd_form (by decide) (by decide) j
  have h12 : iter 12 (683794 + 2359296 * j) = 365104 + 1259712 * j := by rw [iter_succ, h11]; exact step_even_form (by decide) (by decide) j
  have h13 : iter 13 (683794 + 2359296 * j) = 182552 + 629856 * j := by rw [iter_succ, h12]; exact step_even_form (by decide) (by decide) j
  have h14 : iter 14 (683794 + 2359296 * j) = 91276 + 314928 * j := by rw [iter_succ, h13]; exact step_even_form (by decide) (by decide) j
  have h15 : iter 15 (683794 + 2359296 * j) = 45638 + 157464 * j := by rw [iter_succ, h14]; exact step_even_form (by decide) (by decide) j
  have h16 : iter 16 (683794 + 2359296 * j) = 22819 + 78732 * j := by rw [iter_succ, h15]; exact step_even_form (by decide) (by decide) j
  have h17 : iter 17 (683794 + 2359296 * j) = 34229 + 118098 * j := by rw [iter_succ, h16]; exact step_odd_form (by decide) (by decide) j
  have h18 : iter 18 (683794 + 2359296 * j) = 51344 + 177147 * j := by rw [iter_succ, h17]; exact step_odd_form (by decide) (by decide) j
  exact h18

theorem cell11_upper (j : Nat) : iter 18 (6154145 + 21233664 * j) = 154028 + 531441 * j := by
  have h1 : iter 1 (6154145 + 21233664 * j) = 9231218 + 31850496 * j := step_odd_form (by decide) (by decide) j
  have h2 : iter 2 (6154145 + 21233664 * j) = 4615609 + 15925248 * j := by rw [iter_succ, h1]; exact step_even_form (by decide) (by decide) j
  have h3 : iter 3 (6154145 + 21233664 * j) = 6923414 + 23887872 * j := by rw [iter_succ, h2]; exact step_odd_form (by decide) (by decide) j
  have h4 : iter 4 (6154145 + 21233664 * j) = 3461707 + 11943936 * j := by rw [iter_succ, h3]; exact step_even_form (by decide) (by decide) j
  have h5 : iter 5 (6154145 + 21233664 * j) = 5192561 + 17915904 * j := by rw [iter_succ, h4]; exact step_odd_form (by decide) (by decide) j
  have h6 : iter 6 (6154145 + 21233664 * j) = 7788842 + 26873856 * j := by rw [iter_succ, h5]; exact step_odd_form (by decide) (by decide) j
  have h7 : iter 7 (6154145 + 21233664 * j) = 3894421 + 13436928 * j := by rw [iter_succ, h6]; exact step_even_form (by decide) (by decide) j
  have h8 : iter 8 (6154145 + 21233664 * j) = 5841632 + 20155392 * j := by rw [iter_succ, h7]; exact step_odd_form (by decide) (by decide) j
  have h9 : iter 9 (6154145 + 21233664 * j) = 2920816 + 10077696 * j := by rw [iter_succ, h8]; exact step_even_form (by decide) (by decide) j
  have h10 : iter 10 (6154145 + 21233664 * j) = 1460408 + 5038848 * j := by rw [iter_succ, h9]; exact step_even_form (by decide) (by decide) j
  have h11 : iter 11 (6154145 + 21233664 * j) = 730204 + 2519424 * j := by rw [iter_succ, h10]; exact step_even_form (by decide) (by decide) j
  have h12 : iter 12 (6154145 + 21233664 * j) = 365102 + 1259712 * j := by rw [iter_succ, h11]; exact step_even_form (by decide) (by decide) j
  have h13 : iter 13 (6154145 + 21233664 * j) = 182551 + 629856 * j := by rw [iter_succ, h12]; exact step_even_form (by decide) (by decide) j
  have h14 : iter 14 (6154145 + 21233664 * j) = 273827 + 944784 * j := by rw [iter_succ, h13]; exact step_odd_form (by decide) (by decide) j
  have h15 : iter 15 (6154145 + 21233664 * j) = 410741 + 1417176 * j := by rw [iter_succ, h14]; exact step_odd_form (by decide) (by decide) j
  have h16 : iter 16 (6154145 + 21233664 * j) = 616112 + 2125764 * j := by rw [iter_succ, h15]; exact step_odd_form (by decide) (by decide) j
  have h17 : iter 17 (6154145 + 21233664 * j) = 308056 + 1062882 * j := by rw [iter_succ, h16]; exact step_even_form (by decide) (by decide) j
  have h18 : iter 18 (6154145 + 21233664 * j) = 154028 + 531441 * j := by rw [iter_succ, h17]; exact step_even_form (by decide) (by decide) j
  exact h18

/-- Cell 11 relation: `1 * Y + 4 = 3 * X` at clock 18. -/
theorem cell11_relation (j : Nat) :
    1 * iter 18 (9 * (683794 + 2359296 * j) - 1) + 4 =
      3 * iter 18 (683794 + 2359296 * j) := by
  have h := cell11_upper j
  have h' : 9 * (683794 + 2359296 * j) - 1 = 6154145 + 21233664 * j := by omega
  rw [h', h, cell11_lower j]; omega

theorem cell12_lower (j : Nat) : iter 19 (4222738 + 4718592 * j) = 52844 + 59049 * j := by
  have h1 : iter 1 (4222738 + 4718592 * j) = 2111369 + 2359296 * j := step_even_form (by decide) (by decide) j
  have h2 : iter 2 (4222738 + 4718592 * j) = 3167054 + 3538944 * j := by rw [iter_succ, h1]; exact step_odd_form (by decide) (by decide) j
  have h3 : iter 3 (4222738 + 4718592 * j) = 1583527 + 1769472 * j := by rw [iter_succ, h2]; exact step_even_form (by decide) (by decide) j
  have h4 : iter 4 (4222738 + 4718592 * j) = 2375291 + 2654208 * j := by rw [iter_succ, h3]; exact step_odd_form (by decide) (by decide) j
  have h5 : iter 5 (4222738 + 4718592 * j) = 3562937 + 3981312 * j := by rw [iter_succ, h4]; exact step_odd_form (by decide) (by decide) j
  have h6 : iter 6 (4222738 + 4718592 * j) = 5344406 + 5971968 * j := by rw [iter_succ, h5]; exact step_odd_form (by decide) (by decide) j
  have h7 : iter 7 (4222738 + 4718592 * j) = 2672203 + 2985984 * j := by rw [iter_succ, h6]; exact step_even_form (by decide) (by decide) j
  have h8 : iter 8 (4222738 + 4718592 * j) = 4008305 + 4478976 * j := by rw [iter_succ, h7]; exact step_odd_form (by decide) (by decide) j
  have h9 : iter 9 (4222738 + 4718592 * j) = 6012458 + 6718464 * j := by rw [iter_succ, h8]; exact step_odd_form (by decide) (by decide) j
  have h10 : iter 10 (4222738 + 4718592 * j) = 3006229 + 3359232 * j := by rw [iter_succ, h9]; exact step_even_form (by decide) (by decide) j
  have h11 : iter 11 (4222738 + 4718592 * j) = 4509344 + 5038848 * j := by rw [iter_succ, h10]; exact step_odd_form (by decide) (by decide) j
  have h12 : iter 12 (4222738 + 4718592 * j) = 2254672 + 2519424 * j := by rw [iter_succ, h11]; exact step_even_form (by decide) (by decide) j
  have h13 : iter 13 (4222738 + 4718592 * j) = 1127336 + 1259712 * j := by rw [iter_succ, h12]; exact step_even_form (by decide) (by decide) j
  have h14 : iter 14 (4222738 + 4718592 * j) = 563668 + 629856 * j := by rw [iter_succ, h13]; exact step_even_form (by decide) (by decide) j
  have h15 : iter 15 (4222738 + 4718592 * j) = 281834 + 314928 * j := by rw [iter_succ, h14]; exact step_even_form (by decide) (by decide) j
  have h16 : iter 16 (4222738 + 4718592 * j) = 140917 + 157464 * j := by rw [iter_succ, h15]; exact step_even_form (by decide) (by decide) j
  have h17 : iter 17 (4222738 + 4718592 * j) = 211376 + 236196 * j := by rw [iter_succ, h16]; exact step_odd_form (by decide) (by decide) j
  have h18 : iter 18 (4222738 + 4718592 * j) = 105688 + 118098 * j := by rw [iter_succ, h17]; exact step_even_form (by decide) (by decide) j
  have h19 : iter 19 (4222738 + 4718592 * j) = 52844 + 59049 * j := by rw [iter_succ, h18]; exact step_even_form (by decide) (by decide) j
  exact h19

theorem cell12_upper (j : Nat) : iter 19 (38004641 + 42467328 * j) = 4280354 + 4782969 * j := by
  have h1 : iter 1 (38004641 + 42467328 * j) = 57006962 + 63700992 * j := step_odd_form (by decide) (by decide) j
  have h2 : iter 2 (38004641 + 42467328 * j) = 28503481 + 31850496 * j := by rw [iter_succ, h1]; exact step_even_form (by decide) (by decide) j
  have h3 : iter 3 (38004641 + 42467328 * j) = 42755222 + 47775744 * j := by rw [iter_succ, h2]; exact step_odd_form (by decide) (by decide) j
  have h4 : iter 4 (38004641 + 42467328 * j) = 21377611 + 23887872 * j := by rw [iter_succ, h3]; exact step_even_form (by decide) (by decide) j
  have h5 : iter 5 (38004641 + 42467328 * j) = 32066417 + 35831808 * j := by rw [iter_succ, h4]; exact step_odd_form (by decide) (by decide) j
  have h6 : iter 6 (38004641 + 42467328 * j) = 48099626 + 53747712 * j := by rw [iter_succ, h5]; exact step_odd_form (by decide) (by decide) j
  have h7 : iter 7 (38004641 + 42467328 * j) = 24049813 + 26873856 * j := by rw [iter_succ, h6]; exact step_even_form (by decide) (by decide) j
  have h8 : iter 8 (38004641 + 42467328 * j) = 36074720 + 40310784 * j := by rw [iter_succ, h7]; exact step_odd_form (by decide) (by decide) j
  have h9 : iter 9 (38004641 + 42467328 * j) = 18037360 + 20155392 * j := by rw [iter_succ, h8]; exact step_even_form (by decide) (by decide) j
  have h10 : iter 10 (38004641 + 42467328 * j) = 9018680 + 10077696 * j := by rw [iter_succ, h9]; exact step_even_form (by decide) (by decide) j
  have h11 : iter 11 (38004641 + 42467328 * j) = 4509340 + 5038848 * j := by rw [iter_succ, h10]; exact step_even_form (by decide) (by decide) j
  have h12 : iter 12 (38004641 + 42467328 * j) = 2254670 + 2519424 * j := by rw [iter_succ, h11]; exact step_even_form (by decide) (by decide) j
  have h13 : iter 13 (38004641 + 42467328 * j) = 1127335 + 1259712 * j := by rw [iter_succ, h12]; exact step_even_form (by decide) (by decide) j
  have h14 : iter 14 (38004641 + 42467328 * j) = 1691003 + 1889568 * j := by rw [iter_succ, h13]; exact step_odd_form (by decide) (by decide) j
  have h15 : iter 15 (38004641 + 42467328 * j) = 2536505 + 2834352 * j := by rw [iter_succ, h14]; exact step_odd_form (by decide) (by decide) j
  have h16 : iter 16 (38004641 + 42467328 * j) = 3804758 + 4251528 * j := by rw [iter_succ, h15]; exact step_odd_form (by decide) (by decide) j
  have h17 : iter 17 (38004641 + 42467328 * j) = 1902379 + 2125764 * j := by rw [iter_succ, h16]; exact step_even_form (by decide) (by decide) j
  have h18 : iter 18 (38004641 + 42467328 * j) = 2853569 + 3188646 * j := by rw [iter_succ, h17]; exact step_odd_form (by decide) (by decide) j
  have h19 : iter 19 (38004641 + 42467328 * j) = 4280354 + 4782969 * j := by rw [iter_succ, h18]; exact step_odd_form (by decide) (by decide) j
  exact h19

/-- Cell 12 relation: `1 * Y + 10 = 81 * X` at clock 19. -/
theorem cell12_relation (j : Nat) :
    1 * iter 19 (9 * (4222738 + 4718592 * j) - 1) + 10 =
      81 * iter 19 (4222738 + 4718592 * j) := by
  have h := cell12_upper j
  have h' : 9 * (4222738 + 4718592 * j) - 1 = 38004641 + 42467328 * j := by omega
  rw [h', h, cell12_lower j]; omega

theorem cell13_lower (j : Nat) : iter 20 (1863442 + 9437184 * j) = 104939 + 531441 * j := by
  have h1 : iter 1 (1863442 + 9437184 * j) = 931721 + 4718592 * j := step_even_form (by decide) (by decide) j
  have h2 : iter 2 (1863442 + 9437184 * j) = 1397582 + 7077888 * j := by rw [iter_succ, h1]; exact step_odd_form (by decide) (by decide) j
  have h3 : iter 3 (1863442 + 9437184 * j) = 698791 + 3538944 * j := by rw [iter_succ, h2]; exact step_even_form (by decide) (by decide) j
  have h4 : iter 4 (1863442 + 9437184 * j) = 1048187 + 5308416 * j := by rw [iter_succ, h3]; exact step_odd_form (by decide) (by decide) j
  have h5 : iter 5 (1863442 + 9437184 * j) = 1572281 + 7962624 * j := by rw [iter_succ, h4]; exact step_odd_form (by decide) (by decide) j
  have h6 : iter 6 (1863442 + 9437184 * j) = 2358422 + 11943936 * j := by rw [iter_succ, h5]; exact step_odd_form (by decide) (by decide) j
  have h7 : iter 7 (1863442 + 9437184 * j) = 1179211 + 5971968 * j := by rw [iter_succ, h6]; exact step_even_form (by decide) (by decide) j
  have h8 : iter 8 (1863442 + 9437184 * j) = 1768817 + 8957952 * j := by rw [iter_succ, h7]; exact step_odd_form (by decide) (by decide) j
  have h9 : iter 9 (1863442 + 9437184 * j) = 2653226 + 13436928 * j := by rw [iter_succ, h8]; exact step_odd_form (by decide) (by decide) j
  have h10 : iter 10 (1863442 + 9437184 * j) = 1326613 + 6718464 * j := by rw [iter_succ, h9]; exact step_even_form (by decide) (by decide) j
  have h11 : iter 11 (1863442 + 9437184 * j) = 1989920 + 10077696 * j := by rw [iter_succ, h10]; exact step_odd_form (by decide) (by decide) j
  have h12 : iter 12 (1863442 + 9437184 * j) = 994960 + 5038848 * j := by rw [iter_succ, h11]; exact step_even_form (by decide) (by decide) j
  have h13 : iter 13 (1863442 + 9437184 * j) = 497480 + 2519424 * j := by rw [iter_succ, h12]; exact step_even_form (by decide) (by decide) j
  have h14 : iter 14 (1863442 + 9437184 * j) = 248740 + 1259712 * j := by rw [iter_succ, h13]; exact step_even_form (by decide) (by decide) j
  have h15 : iter 15 (1863442 + 9437184 * j) = 124370 + 629856 * j := by rw [iter_succ, h14]; exact step_even_form (by decide) (by decide) j
  have h16 : iter 16 (1863442 + 9437184 * j) = 62185 + 314928 * j := by rw [iter_succ, h15]; exact step_even_form (by decide) (by decide) j
  have h17 : iter 17 (1863442 + 9437184 * j) = 93278 + 472392 * j := by rw [iter_succ, h16]; exact step_odd_form (by decide) (by decide) j
  have h18 : iter 18 (1863442 + 9437184 * j) = 46639 + 236196 * j := by rw [iter_succ, h17]; exact step_even_form (by decide) (by decide) j
  have h19 : iter 19 (1863442 + 9437184 * j) = 69959 + 354294 * j := by rw [iter_succ, h18]; exact step_odd_form (by decide) (by decide) j
  have h20 : iter 20 (1863442 + 9437184 * j) = 104939 + 531441 * j := by rw [iter_succ, h19]; exact step_odd_form (by decide) (by decide) j
  exact h20

theorem cell13_upper (j : Nat) : iter 20 (16770977 + 84934656 * j) = 944435 + 4782969 * j := by
  have h1 : iter 1 (16770977 + 84934656 * j) = 25156466 + 127401984 * j := step_odd_form (by decide) (by decide) j
  have h2 : iter 2 (16770977 + 84934656 * j) = 12578233 + 63700992 * j := by rw [iter_succ, h1]; exact step_even_form (by decide) (by decide) j
  have h3 : iter 3 (16770977 + 84934656 * j) = 18867350 + 95551488 * j := by rw [iter_succ, h2]; exact step_odd_form (by decide) (by decide) j
  have h4 : iter 4 (16770977 + 84934656 * j) = 9433675 + 47775744 * j := by rw [iter_succ, h3]; exact step_even_form (by decide) (by decide) j
  have h5 : iter 5 (16770977 + 84934656 * j) = 14150513 + 71663616 * j := by rw [iter_succ, h4]; exact step_odd_form (by decide) (by decide) j
  have h6 : iter 6 (16770977 + 84934656 * j) = 21225770 + 107495424 * j := by rw [iter_succ, h5]; exact step_odd_form (by decide) (by decide) j
  have h7 : iter 7 (16770977 + 84934656 * j) = 10612885 + 53747712 * j := by rw [iter_succ, h6]; exact step_even_form (by decide) (by decide) j
  have h8 : iter 8 (16770977 + 84934656 * j) = 15919328 + 80621568 * j := by rw [iter_succ, h7]; exact step_odd_form (by decide) (by decide) j
  have h9 : iter 9 (16770977 + 84934656 * j) = 7959664 + 40310784 * j := by rw [iter_succ, h8]; exact step_even_form (by decide) (by decide) j
  have h10 : iter 10 (16770977 + 84934656 * j) = 3979832 + 20155392 * j := by rw [iter_succ, h9]; exact step_even_form (by decide) (by decide) j
  have h11 : iter 11 (16770977 + 84934656 * j) = 1989916 + 10077696 * j := by rw [iter_succ, h10]; exact step_even_form (by decide) (by decide) j
  have h12 : iter 12 (16770977 + 84934656 * j) = 994958 + 5038848 * j := by rw [iter_succ, h11]; exact step_even_form (by decide) (by decide) j
  have h13 : iter 13 (16770977 + 84934656 * j) = 497479 + 2519424 * j := by rw [iter_succ, h12]; exact step_even_form (by decide) (by decide) j
  have h14 : iter 14 (16770977 + 84934656 * j) = 746219 + 3779136 * j := by rw [iter_succ, h13]; exact step_odd_form (by decide) (by decide) j
  have h15 : iter 15 (16770977 + 84934656 * j) = 1119329 + 5668704 * j := by rw [iter_succ, h14]; exact step_odd_form (by decide) (by decide) j
  have h16 : iter 16 (16770977 + 84934656 * j) = 1678994 + 8503056 * j := by rw [iter_succ, h15]; exact step_odd_form (by decide) (by decide) j
  have h17 : iter 17 (16770977 + 84934656 * j) = 839497 + 4251528 * j := by rw [iter_succ, h16]; exact step_even_form (by decide) (by decide) j
  have h18 : iter 18 (16770977 + 84934656 * j) = 1259246 + 6377292 * j := by rw [iter_succ, h17]; exact step_odd_form (by decide) (by decide) j
  have h19 : iter 19 (16770977 + 84934656 * j) = 629623 + 3188646 * j := by rw [iter_succ, h18]; exact step_even_form (by decide) (by decide) j
  have h20 : iter 20 (16770977 + 84934656 * j) = 944435 + 4782969 * j := by rw [iter_succ, h19]; exact step_odd_form (by decide) (by decide) j
  exact h20

/-- Cell 13 relation: `1 * Y + 16 = 9 * X` at clock 20. -/
theorem cell13_relation (j : Nat) :
    1 * iter 20 (9 * (1863442 + 9437184 * j) - 1) + 16 =
      9 * iter 20 (1863442 + 9437184 * j) := by
  have h := cell13_upper j
  have h' : 9 * (1863442 + 9437184 * j) - 1 = 16770977 + 84934656 * j := by omega
  rw [h', h, cell13_lower j]; omega

theorem cell14_lower (j : Nat) : iter 21 (6582034 + 18874368 * j) = 185330 + 531441 * j := by
  have h1 : iter 1 (6582034 + 18874368 * j) = 3291017 + 9437184 * j := step_even_form (by decide) (by decide) j
  have h2 : iter 2 (6582034 + 18874368 * j) = 4936526 + 14155776 * j := by rw [iter_succ, h1]; exact step_odd_form (by decide) (by decide) j
  have h3 : iter 3 (6582034 + 18874368 * j) = 2468263 + 7077888 * j := by rw [iter_succ, h2]; exact step_even_form (by decide) (by decide) j
  have h4 : iter 4 (6582034 + 18874368 * j) = 3702395 + 10616832 * j := by rw [iter_succ, h3]; exact step_odd_form (by decide) (by decide) j
  have h5 : iter 5 (6582034 + 18874368 * j) = 5553593 + 15925248 * j := by rw [iter_succ, h4]; exact step_odd_form (by decide) (by decide) j
  have h6 : iter 6 (6582034 + 18874368 * j) = 8330390 + 23887872 * j := by rw [iter_succ, h5]; exact step_odd_form (by decide) (by decide) j
  have h7 : iter 7 (6582034 + 18874368 * j) = 4165195 + 11943936 * j := by rw [iter_succ, h6]; exact step_even_form (by decide) (by decide) j
  have h8 : iter 8 (6582034 + 18874368 * j) = 6247793 + 17915904 * j := by rw [iter_succ, h7]; exact step_odd_form (by decide) (by decide) j
  have h9 : iter 9 (6582034 + 18874368 * j) = 9371690 + 26873856 * j := by rw [iter_succ, h8]; exact step_odd_form (by decide) (by decide) j
  have h10 : iter 10 (6582034 + 18874368 * j) = 4685845 + 13436928 * j := by rw [iter_succ, h9]; exact step_even_form (by decide) (by decide) j
  have h11 : iter 11 (6582034 + 18874368 * j) = 7028768 + 20155392 * j := by rw [iter_succ, h10]; exact step_odd_form (by decide) (by decide) j
  have h12 : iter 12 (6582034 + 18874368 * j) = 3514384 + 10077696 * j := by rw [iter_succ, h11]; exact step_even_form (by decide) (by decide) j
  have h13 : iter 13 (6582034 + 18874368 * j) = 1757192 + 5038848 * j := by rw [iter_succ, h12]; exact step_even_form (by decide) (by decide) j
  have h14 : iter 14 (6582034 + 18874368 * j) = 878596 + 2519424 * j := by rw [iter_succ, h13]; exact step_even_form (by decide) (by decide) j
  have h15 : iter 15 (6582034 + 18874368 * j) = 439298 + 1259712 * j := by rw [iter_succ, h14]; exact step_even_form (by decide) (by decide) j
  have h16 : iter 16 (6582034 + 18874368 * j) = 219649 + 629856 * j := by rw [iter_succ, h15]; exact step_even_form (by decide) (by decide) j
  have h17 : iter 17 (6582034 + 18874368 * j) = 329474 + 944784 * j := by rw [iter_succ, h16]; exact step_odd_form (by decide) (by decide) j
  have h18 : iter 18 (6582034 + 18874368 * j) = 164737 + 472392 * j := by rw [iter_succ, h17]; exact step_even_form (by decide) (by decide) j
  have h19 : iter 19 (6582034 + 18874368 * j) = 247106 + 708588 * j := by rw [iter_succ, h18]; exact step_odd_form (by decide) (by decide) j
  have h20 : iter 20 (6582034 + 18874368 * j) = 123553 + 354294 * j := by rw [iter_succ, h19]; exact step_even_form (by decide) (by decide) j
  have h21 : iter 21 (6582034 + 18874368 * j) = 185330 + 531441 * j := by rw [iter_succ, h20]; exact step_odd_form (by decide) (by decide) j
  exact h21

theorem cell14_upper (j : Nat) : iter 21 (59238305 + 169869312 * j) = 1667960 + 4782969 * j := by
  have h1 : iter 1 (59238305 + 169869312 * j) = 88857458 + 254803968 * j := step_odd_form (by decide) (by decide) j
  have h2 : iter 2 (59238305 + 169869312 * j) = 44428729 + 127401984 * j := by rw [iter_succ, h1]; exact step_even_form (by decide) (by decide) j
  have h3 : iter 3 (59238305 + 169869312 * j) = 66643094 + 191102976 * j := by rw [iter_succ, h2]; exact step_odd_form (by decide) (by decide) j
  have h4 : iter 4 (59238305 + 169869312 * j) = 33321547 + 95551488 * j := by rw [iter_succ, h3]; exact step_even_form (by decide) (by decide) j
  have h5 : iter 5 (59238305 + 169869312 * j) = 49982321 + 143327232 * j := by rw [iter_succ, h4]; exact step_odd_form (by decide) (by decide) j
  have h6 : iter 6 (59238305 + 169869312 * j) = 74973482 + 214990848 * j := by rw [iter_succ, h5]; exact step_odd_form (by decide) (by decide) j
  have h7 : iter 7 (59238305 + 169869312 * j) = 37486741 + 107495424 * j := by rw [iter_succ, h6]; exact step_even_form (by decide) (by decide) j
  have h8 : iter 8 (59238305 + 169869312 * j) = 56230112 + 161243136 * j := by rw [iter_succ, h7]; exact step_odd_form (by decide) (by decide) j
  have h9 : iter 9 (59238305 + 169869312 * j) = 28115056 + 80621568 * j := by rw [iter_succ, h8]; exact step_even_form (by decide) (by decide) j
  have h10 : iter 10 (59238305 + 169869312 * j) = 14057528 + 40310784 * j := by rw [iter_succ, h9]; exact step_even_form (by decide) (by decide) j
  have h11 : iter 11 (59238305 + 169869312 * j) = 7028764 + 20155392 * j := by rw [iter_succ, h10]; exact step_even_form (by decide) (by decide) j
  have h12 : iter 12 (59238305 + 169869312 * j) = 3514382 + 10077696 * j := by rw [iter_succ, h11]; exact step_even_form (by decide) (by decide) j
  have h13 : iter 13 (59238305 + 169869312 * j) = 1757191 + 5038848 * j := by rw [iter_succ, h12]; exact step_even_form (by decide) (by decide) j
  have h14 : iter 14 (59238305 + 169869312 * j) = 2635787 + 7558272 * j := by rw [iter_succ, h13]; exact step_odd_form (by decide) (by decide) j
  have h15 : iter 15 (59238305 + 169869312 * j) = 3953681 + 11337408 * j := by rw [iter_succ, h14]; exact step_odd_form (by decide) (by decide) j
  have h16 : iter 16 (59238305 + 169869312 * j) = 5930522 + 17006112 * j := by rw [iter_succ, h15]; exact step_odd_form (by decide) (by decide) j
  have h17 : iter 17 (59238305 + 169869312 * j) = 2965261 + 8503056 * j := by rw [iter_succ, h16]; exact step_even_form (by decide) (by decide) j
  have h18 : iter 18 (59238305 + 169869312 * j) = 4447892 + 12754584 * j := by rw [iter_succ, h17]; exact step_odd_form (by decide) (by decide) j
  have h19 : iter 19 (59238305 + 169869312 * j) = 2223946 + 6377292 * j := by rw [iter_succ, h18]; exact step_even_form (by decide) (by decide) j
  have h20 : iter 20 (59238305 + 169869312 * j) = 1111973 + 3188646 * j := by rw [iter_succ, h19]; exact step_even_form (by decide) (by decide) j
  have h21 : iter 21 (59238305 + 169869312 * j) = 1667960 + 4782969 * j := by rw [iter_succ, h20]; exact step_odd_form (by decide) (by decide) j
  exact h21

/-- Cell 14 relation: `1 * Y + 10 = 9 * X` at clock 21. -/
theorem cell14_relation (j : Nat) :
    1 * iter 21 (9 * (6582034 + 18874368 * j) - 1) + 10 =
      9 * iter 21 (6582034 + 18874368 * j) := by
  have h := cell14_upper j
  have h' : 9 * (6582034 + 18874368 * j) - 1 = 59238305 + 169869312 * j := by omega
  rw [h', h, cell14_lower j]; omega

theorem cell28_lower (j : Nat) : iter 30 (236058865426 + 260919263232 * j) = 350507051 + 387420489 * j := by
  have h1 : iter 1 (236058865426 + 260919263232 * j) = 118029432713 + 130459631616 * j := step_even_form (by decide) (by decide) j
  have h2 : iter 2 (236058865426 + 260919263232 * j) = 177044149070 + 195689447424 * j := by rw [iter_succ, h1]; exact step_odd_form (by decide) (by decide) j
  have h3 : iter 3 (236058865426 + 260919263232 * j) = 88522074535 + 97844723712 * j := by rw [iter_succ, h2]; exact step_even_form (by decide) (by decide) j
  have h4 : iter 4 (236058865426 + 260919263232 * j) = 132783111803 + 146767085568 * j := by rw [iter_succ, h3]; exact step_odd_form (by decide) (by decide) j
  have h5 : iter 5 (236058865426 + 260919263232 * j) = 199174667705 + 220150628352 * j := by rw [iter_succ, h4]; exact step_odd_form (by decide) (by decide) j
  have h6 : iter 6 (236058865426 + 260919263232 * j) = 298762001558 + 330225942528 * j := by rw [iter_succ, h5]; exact step_odd_form (by decide) (by decide) j
  have h7 : iter 7 (236058865426 + 260919263232 * j) = 149381000779 + 165112971264 * j := by rw [iter_succ, h6]; exact step_even_form (by decide) (by decide) j
  have h8 : iter 8 (236058865426 + 260919263232 * j) = 224071501169 + 247669456896 * j := by rw [iter_succ, h7]; exact step_odd_form (by decide) (by decide) j
  have h9 : iter 9 (236058865426 + 260919263232 * j) = 336107251754 + 371504185344 * j := by rw [iter_succ, h8]; exact step_odd_form (by decide) (by decide) j
  have h10 : iter 10 (236058865426 + 260919263232 * j) = 168053625877 + 185752092672 * j := by rw [iter_succ, h9]; exact step_even_form (by decide) (by decide) j
  have h11 : iter 11 (236058865426 + 260919263232 * j) = 252080438816 + 278628139008 * j := by rw [iter_succ, h10]; exact step_odd_form (by decide) (by decide) j
  have h12 : iter 12 (236058865426 + 260919263232 * j) = 126040219408 + 139314069504 * j := by rw [iter_succ, h11]; exact step_even_form (by decide) (by decide) j
  have h13 : iter 13 (236058865426 + 260919263232 * j) = 63020109704 + 69657034752 * j := by rw [iter_succ, h12]; exact step_even_form (by decide) (by decide) j
  have h14 : iter 14 (236058865426 + 260919263232 * j) = 31510054852 + 34828517376 * j := by rw [iter_succ, h13]; exact step_even_form (by decide) (by decide) j
  have h15 : iter 15 (236058865426 + 260919263232 * j) = 15755027426 + 17414258688 * j := by rw [iter_succ, h14]; exact step_even_form (by decide) (by decide) j
  have h16 : iter 16 (236058865426 + 260919263232 * j) = 7877513713 + 8707129344 * j := by rw [iter_succ, h15]; exact step_even_form (by decide) (by decide) j
  have h17 : iter 17 (236058865426 + 260919263232 * j) = 11816270570 + 13060694016 * j := by rw [iter_succ, h16]; exact step_odd_form (by decide) (by decide) j
  have h18 : iter 18 (236058865426 + 260919263232 * j) = 5908135285 + 6530347008 * j := by rw [iter_succ, h17]; exact step_even_form (by decide) (by decide) j
  have h19 : iter 19 (236058865426 + 260919263232 * j) = 8862202928 + 9795520512 * j := by rw [iter_succ, h18]; exact step_odd_form (by decide) (by decide) j
  have h20 : iter 20 (236058865426 + 260919263232 * j) = 4431101464 + 4897760256 * j := by rw [iter_succ, h19]; exact step_even_form (by decide) (by decide) j
  have h21 : iter 21 (236058865426 + 260919263232 * j) = 2215550732 + 2448880128 * j := by rw [iter_succ, h20]; exact step_even_form (by decide) (by decide) j
  have h22 : iter 22 (236058865426 + 260919263232 * j) = 1107775366 + 1224440064 * j := by rw [iter_succ, h21]; exact step_even_form (by decide) (by decide) j
  have h23 : iter 23 (236058865426 + 260919263232 * j) = 553887683 + 612220032 * j := by rw [iter_succ, h22]; exact step_even_form (by decide) (by decide) j
  have h24 : iter 24 (236058865426 + 260919263232 * j) = 830831525 + 918330048 * j := by rw [iter_succ, h23]; exact step_odd_form (by decide) (by decide) j
  have h25 : iter 25 (236058865426 + 260919263232 * j) = 1246247288 + 1377495072 * j := by rw [iter_succ, h24]; exact step_odd_form (by decide) (by decide) j
  have h26 : iter 26 (236058865426 + 260919263232 * j) = 623123644 + 688747536 * j := by rw [iter_succ, h25]; exact step_even_form (by decide) (by decide) j
  have h27 : iter 27 (236058865426 + 260919263232 * j) = 311561822 + 344373768 * j := by rw [iter_succ, h26]; exact step_even_form (by decide) (by decide) j
  have h28 : iter 28 (236058865426 + 260919263232 * j) = 155780911 + 172186884 * j := by rw [iter_succ, h27]; exact step_even_form (by decide) (by decide) j
  have h29 : iter 29 (236058865426 + 260919263232 * j) = 233671367 + 258280326 * j := by rw [iter_succ, h28]; exact step_odd_form (by decide) (by decide) j
  have h30 : iter 30 (236058865426 + 260919263232 * j) = 350507051 + 387420489 * j := by rw [iter_succ, h29]; exact step_odd_form (by decide) (by decide) j
  exact h30

theorem cell28_upper (j : Nat) : iter 30 (2124529788833 + 2348273369088 * j) = 1051521149 + 1162261467 * j := by
  have h1 : iter 1 (2124529788833 + 2348273369088 * j) = 3186794683250 + 3522410053632 * j := step_odd_form (by decide) (by decide) j
  have h2 : iter 2 (2124529788833 + 2348273369088 * j) = 1593397341625 + 1761205026816 * j := by rw [iter_succ, h1]; exact step_even_form (by decide) (by decide) j
  have h3 : iter 3 (2124529788833 + 2348273369088 * j) = 2390096012438 + 2641807540224 * j := by rw [iter_succ, h2]; exact step_odd_form (by decide) (by decide) j
  have h4 : iter 4 (2124529788833 + 2348273369088 * j) = 1195048006219 + 1320903770112 * j := by rw [iter_succ, h3]; exact step_even_form (by decide) (by decide) j
  have h5 : iter 5 (2124529788833 + 2348273369088 * j) = 1792572009329 + 1981355655168 * j := by rw [iter_succ, h4]; exact step_odd_form (by decide) (by decide) j
  have h6 : iter 6 (2124529788833 + 2348273369088 * j) = 2688858013994 + 2972033482752 * j := by rw [iter_succ, h5]; exact step_odd_form (by decide) (by decide) j
  have h7 : iter 7 (2124529788833 + 2348273369088 * j) = 1344429006997 + 1486016741376 * j := by rw [iter_succ, h6]; exact step_even_form (by decide) (by decide) j
  have h8 : iter 8 (2124529788833 + 2348273369088 * j) = 2016643510496 + 2229025112064 * j := by rw [iter_succ, h7]; exact step_odd_form (by decide) (by decide) j
  have h9 : iter 9 (2124529788833 + 2348273369088 * j) = 1008321755248 + 1114512556032 * j := by rw [iter_succ, h8]; exact step_even_form (by decide) (by decide) j
  have h10 : iter 10 (2124529788833 + 2348273369088 * j) = 504160877624 + 557256278016 * j := by rw [iter_succ, h9]; exact step_even_form (by decide) (by decide) j
  have h11 : iter 11 (2124529788833 + 2348273369088 * j) = 252080438812 + 278628139008 * j := by rw [iter_succ, h10]; exact step_even_form (by decide) (by decide) j
  have h12 : iter 12 (2124529788833 + 2348273369088 * j) = 126040219406 + 139314069504 * j := by rw [iter_succ, h11]; exact step_even_form (by decide) (by decide) j
  have h13 : iter 13 (2124529788833 + 2348273369088 * j) = 63020109703 + 69657034752 * j := by rw [iter_succ, h12]; exact step_even_form (by decide) (by decide) j
  have h14 : iter 14 (2124529788833 + 2348273369088 * j) = 94530164555 + 104485552128 * j := by rw [iter_succ, h13]; exact step_odd_form (by decide) (by decide) j
  have h15 : iter 15 (2124529788833 + 2348273369088 * j) = 141795246833 + 156728328192 * j := by rw [iter_succ, h14]; exact step_odd_form (by decide) (by decide) j
  have h16 : iter 16 (2124529788833 + 2348273369088 * j) = 212692870250 + 235092492288 * j := by rw [iter_succ, h15]; exact step_odd_form (by decide) (by decide) j
  have h17 : iter 17 (2124529788833 + 2348273369088 * j) = 106346435125 + 117546246144 * j := by rw [iter_succ, h16]; exact step_even_form (by decide) (by decide) j
  have h18 : iter 18 (2124529788833 + 2348273369088 * j) = 159519652688 + 176319369216 * j := by rw [iter_succ, h17]; exact step_odd_form (by decide) (by decide) j
  have h19 : iter 19 (2124529788833 + 2348273369088 * j) = 79759826344 + 88159684608 * j := by rw [iter_succ, h18]; exact step_even_form (by decide) (by decide) j
  have h20 : iter 20 (2124529788833 + 2348273369088 * j) = 39879913172 + 44079842304 * j := by rw [iter_succ, h19]; exact step_even_form (by decide) (by decide) j
  have h21 : iter 21 (2124529788833 + 2348273369088 * j) = 19939956586 + 22039921152 * j := by rw [iter_succ, h20]; exact step_even_form (by decide) (by decide) j
  have h22 : iter 22 (2124529788833 + 2348273369088 * j) = 9969978293 + 11019960576 * j := by rw [iter_succ, h21]; exact step_even_form (by decide) (by decide) j
  have h23 : iter 23 (2124529788833 + 2348273369088 * j) = 14954967440 + 16529940864 * j := by rw [iter_succ, h22]; exact step_odd_form (by decide) (by decide) j
  have h24 : iter 24 (2124529788833 + 2348273369088 * j) = 7477483720 + 8264970432 * j := by rw [iter_succ, h23]; exact step_even_form (by decide) (by decide) j
  have h25 : iter 25 (2124529788833 + 2348273369088 * j) = 3738741860 + 4132485216 * j := by rw [iter_succ, h24]; exact step_even_form (by decide) (by decide) j
  have h26 : iter 26 (2124529788833 + 2348273369088 * j) = 1869370930 + 2066242608 * j := by rw [iter_succ, h25]; exact step_even_form (by decide) (by decide) j
  have h27 : iter 27 (2124529788833 + 2348273369088 * j) = 934685465 + 1033121304 * j := by rw [iter_succ, h26]; exact step_even_form (by decide) (by decide) j
  have h28 : iter 28 (2124529788833 + 2348273369088 * j) = 1402028198 + 1549681956 * j := by rw [iter_succ, h27]; exact step_odd_form (by decide) (by decide) j
  have h29 : iter 29 (2124529788833 + 2348273369088 * j) = 701014099 + 774840978 * j := by rw [iter_succ, h28]; exact step_even_form (by decide) (by decide) j
  have h30 : iter 30 (2124529788833 + 2348273369088 * j) = 1051521149 + 1162261467 * j := by rw [iter_succ, h29]; exact step_odd_form (by decide) (by decide) j
  exact h30

/-- Cell 28 relation: `1 * Y + 4 = 3 * X` at clock 30. -/
theorem cell28_relation (j : Nat) :
    1 * iter 30 (9 * (236058865426 + 260919263232 * j) - 1) + 4 =
      3 * iter 30 (236058865426 + 260919263232 * j) := by
  have h := cell28_upper j
  have h' : 9 * (236058865426 + 260919263232 * j) - 1 = 2124529788833 + 2348273369088 * j := by omega
  rw [h', h, cell28_lower j]; omega

end CollatzConjecture.GuardedOutstandingArms
