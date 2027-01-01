set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 30.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 30, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 30 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 30.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ30

/-- Shortcut Collatz step. -/
def T (n : Nat) : Nat := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- `iter k n` is the k-fold shortcut iterate. -/
def iter : Nat → Nat → Nat
  | 0, n => n
  | k + 1, n => T (iter k n)

theorem iter_succ (k n : Nat) : iter (k + 1) n = T (iter k n) := rfl

theorem iter_add (m k n : Nat) : iter (m + k) n = iter m (iter k n) := by
  induction m with
  | zero => simp [iter]
  | succ m ih =>
      have e : m + 1 + k = (m + k) + 1 := by omega
      rw [e, iter_succ, ih, ← iter_succ]

theorem iter_one_even (t : Nat) : iter (2 * t) 1 = 1 := by
  induction t with
  | zero => rfl
  | succ t ih =>
      have h : 2 * (t + 1) = 2 + 2 * t := by omega
      rw [h, iter_add, ih]
      rfl

theorem iter_one_odd (t : Nat) : iter (2 * t + 1) 1 = 2 := by
  have h : 2 * t + 1 = 1 + 2 * t := by omega
  rw [h, iter_add, iter_one_even]
  rfl

theorem iter_one_eq (s : Nat) :
    iter s 1 = if s % 2 = 0 then 1 else 2 := by
  rcases Nat.mod_two_eq_zero_or_one s with h | h
  · have hs : s = 2 * (s / 2) := by omega
    rw [hs, iter_one_even]
    simp [h]
  · have hs : s = 2 * (s / 2) + 1 := by omega
    rw [hs, iter_one_odd]
    simp [h]

/-- Opposite-parity arrivals at 1 never meet at equal clocks. -/
theorem never_meet_of_arrivals {x y a b : Nat}
    (hx : iter a x = 1) (hy : iter b y = 1) (hpar : a % 2 ≠ b % 2) :
    ∀ k, iter k x ≠ iter k y := by
  intro k hk
  have hK : iter (a + b + k) x = iter (a + b + k) y := by
    calc iter (a + b + k) x = iter (a + b) (iter k x) := iter_add (a + b) k x
      _ = iter (a + b) (iter k y) := by rw [hk]
      _ = iter (a + b + k) y := (iter_add (a + b) k y).symm
  have ex : iter (a + b + k) x = iter (b + k) 1 := by
    have e : a + b + k = (b + k) + a := by omega
    rw [e, iter_add, hx]
  have ey : iter (a + b + k) y = iter (a + k) 1 := by
    have e : a + b + k = (a + k) + b := by omega
    rw [e, iter_add, hy]
  rw [ex, ey, iter_one_eq, iter_one_eq] at hK
  have hpar' : (b + k) % 2 ≠ (a + k) % 2 := by omega
  by_cases hb : (b + k) % 2 = 0 <;> by_cases ha : (a + k) % 2 = 0 <;>
    simp [hb, ha] at hK
  · exact hpar' (by rw [hb, ha])
  · exact hpar' (by omega)

/-- Explicit-hinv Q transfer from unequal-clock meeting at 1. -/
theorem q_of_arrivals {P : Nat → Prop} {x y a b : Nat}
    (hinv : ∀ n, P n ↔ P (T n))
    (hx : iter a x = 1) (hy : iter b y = 1) : P x ↔ P y := by
  have key : ∀ (k n : Nat), P n ↔ P (iter k n) := by
    intro k
    induction k with
    | zero => intro n; exact Iff.rfl
    | succ k ih =>
        intro n
        exact (ih n).trans (hinv (iter k n))
  exact (key a x).trans (by rw [hx, ← hy]; exact (key b y).symm)










/-- Cell 0 at j = 30: u = 0 + 30*2 = 60, B = 34642, arrivals 112/112. -/
theorem cell0_arrivals :
    iter 112 34642 = 1 ∧ iter 112 311777 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34642 ↔ P 311777 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 25, value 14816. -/
theorem cell0_meet : iter 25 34642 = iter 25 311777 := by
  decide +kernel
/-- Cell 1 at j = 30: u = 1 + 30*4 = 121, B = 69778, arrivals 102/113. -/
theorem cell1_arrivals :
    iter 102 69778 = 1 ∧ iter 113 628001 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 69778 ↔ P 628001 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 69778 ≠ iter k 628001 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 30: u = 7 + 30*8 = 247, B = 142354, arrivals 114/84. -/
theorem cell2_arrivals :
    iter 114 142354 = 1 ∧ iter 84 1281185 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 142354 ↔ P 1281185 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 113, value 2. -/
theorem cell2_meet : iter 113 142354 = iter 113 1281185 := by
  decide +kernel
/-- Cell 3 at j = 30: u = 11 + 30*16 = 491, B = 282898, arrivals 58/58. -/
theorem cell3_arrivals :
    iter 58 282898 = 1 ∧ iter 58 2546081 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 282898 ↔ P 2546081 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 21, value 23897. -/
theorem cell3_meet : iter 21 282898 = iter 21 2546081 := by
  decide +kernel
/-- Cell 4 at j = 30: u = 19 + 30*32 = 979, B = 563986, arrivals 59/89. -/
theorem cell4_arrivals :
    iter 59 563986 = 1 ∧ iter 89 5075873 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 563986 ↔ P 5075873 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 88, value 2. -/
theorem cell4_meet : iter 88 563986 = iter 88 5075873 := by
  decide +kernel
/-- Cell 5 at j = 30: u = 3 + 30*64 = 1923, B = 1107730, arrivals 163/117. -/
theorem cell5_arrivals :
    iter 163 1107730 = 1 ∧ iter 117 9969569 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1107730 ↔ P 9969569 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 162, value 2. -/
theorem cell5_meet : iter 162 1107730 = iter 162 9969569 := by
  decide +kernel
/-- Cell 6 at j = 30: u = 99 + 30*128 = 3939, B = 2268946, arrivals 61/61. -/
theorem cell6_arrivals :
    iter 61 2268946 = 1 ∧ iter 61 20420513 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2268946 ↔ P 20420513 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 46, value 38. -/
theorem cell6_meet : iter 46 2268946 = iter 46 20420513 := by
  decide +kernel
/-- Cell 7 at j = 30: u = 35 + 30*256 = 7715, B = 4443922, arrivals 111/95. -/
theorem cell7_arrivals :
    iter 111 4443922 = 1 ∧ iter 95 39995297 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4443922 ↔ P 39995297 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 110, value 2. -/
theorem cell7_meet : iter 110 4443922 = iter 110 39995297 := by
  decide +kernel
/-- Cell 8 at j = 30: u = 419 + 30*512 = 15779, B = 9088786, arrivals 166/166. -/
theorem cell8_arrivals :
    iter 166 9088786 = 1 ∧ iter 166 81799073 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9088786 ↔ P 81799073 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 1023644. -/
theorem cell8_meet : iter 19 9088786 = iter 19 81799073 := by
  decide +kernel
/-- Cell 9 at j = 30: u = 675 + 30*1024 = 31395, B = 18083602, arrivals 167/94. -/
theorem cell9_arrivals :
    iter 167 18083602 = 1 ∧ iter 94 162752417 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18083602 ↔ P 162752417 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 18083602 ≠ iter k 162752417 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 30: u = 163 + 30*2048 = 61603, B = 35483410, arrivals 98/114. -/
theorem cell10_arrivals :
    iter 98 35483410 = 1 ∧ iter 114 319350689 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35483410 ↔ P 319350689 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 113, value 2. -/
theorem cell10_meet : iter 113 35483410 = iter 113 319350689 := by
  decide +kernel
/-- Cell 11 at j = 30: u = 1187 + 30*4096 = 124067, B = 71462674, arrivals 131/123. -/
theorem cell11_arrivals :
    iter 131 71462674 = 1 ∧ iter 123 643164065 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 71462674 ↔ P 643164065 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 130, value 2. -/
theorem cell11_meet : iter 130 71462674 = iter 130 643164065 := by
  decide +kernel
/-- Cell 12 at j = 30: u = 7331 + 30*8192 = 253091, B = 145780498, arrivals 62/113. -/
theorem cell12_arrivals :
    iter 62 145780498 = 1 ∧ iter 113 1312024481 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 145780498 ↔ P 1312024481 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 145780498 ≠ iter k 1312024481 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 30: u = 3235 + 30*16384 = 494755, B = 284978962, arrivals 125/125. -/
theorem cell13_arrivals :
    iter 125 284978962 = 1 ∧ iter 125 2564810657 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 284978962 ↔ P 2564810657 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 48, value 857837. -/
theorem cell13_meet : iter 48 284978962 = iter 48 2564810657 := by
  decide +kernel
/-- Cell 14 at j = 30: u = 11427 + 30*32768 = 994467, B = 572813074, arrivals 118/153. -/
theorem cell14_arrivals :
    iter 118 572813074 = 1 ∧ iter 153 5155317665 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 572813074 ↔ P 5155317665 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 572813074 ≠ iter k 5155317665 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 30: u = 27811 + 30*131072 = 3959971, B = 2280943378, arrivals 136/136. -/
theorem cell16_arrivals :
    iter 136 2280943378 = 1 ∧ iter 136 20528490401 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2280943378 ↔ P 20528490401 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 112, value 692. -/
theorem cell16_meet : iter 112 2280943378 = iter 112 20528490401 := by
  decide +kernel
/-- Cell 17 at j = 30: u = 224419 + 30*262144 = 8088739, B = 4659113746, arrivals 148/194. -/
theorem cell17_arrivals :
    iter 148 4659113746 = 1 ∧ iter 194 41932023713 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4659113746 ↔ P 41932023713 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 193, value 2. -/
theorem cell17_meet : iter 193 4659113746 = iter 193 41932023713 := by
  decide +kernel
/-- Cell 18 at j = 30: u = 93347 + 30*524288 = 15821987, B = 9113464594, arrivals 122/106. -/
theorem cell18_arrivals :
    iter 122 9113464594 = 1 ∧ iter 106 82021181345 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9113464594 ↔ P 82021181345 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 121, value 2. -/
theorem cell18_meet : iter 121 9113464594 = iter 121 82021181345 := by
  decide +kernel
/-- Cell 28 at j = 30: u = 409824419 + 30*452984832 = 13999369379, B = 8063636762386, arrivals 246/143. -/
theorem cell28_arrivals :
    iter 246 8063636762386 = 1 ∧ iter 143 72572730861473 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8063636762386 ↔ P 72572730861473 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 8063636762386 ≠ iter k 72572730861473 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 5 opposite-parity cells at j = 30: [1, 9, 12, 14, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 69778 ≠ iter k 628001 ∧
    iter k 18083602 ≠ iter k 162752417 ∧
    iter k 145780498 ≠ iter k 1312024481 ∧
    iter k 572813074 ≠ iter k 5155317665 ∧
    iter k 8063636762386 ≠ iter k 72572730861473 :=
  ⟨cell1_never_meet k, cell9_never_meet k, cell12_never_meet k, cell14_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ30
