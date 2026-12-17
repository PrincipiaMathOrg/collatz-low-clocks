set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 25.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 25, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 25 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 25.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ25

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











/-- Cell 0 at j = 25: u = 0 + 25*2 = 50, B = 28882, arrivals 34/107. -/
theorem cell0_arrivals :
    iter 34 28882 = 1 ∧ iter 107 259937 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28882 ↔ P 259937 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 28882 ≠ iter k 259937 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 25: u = 1 + 25*4 = 101, B = 58258, arrivals 43/70. -/
theorem cell1_arrivals :
    iter 43 58258 = 1 ∧ iter 70 524321 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 58258 ↔ P 524321 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 58258 ≠ iter k 524321 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 25: u = 7 + 25*8 = 207, B = 119314, arrivals 52/101. -/
theorem cell2_arrivals :
    iter 52 119314 = 1 ∧ iter 101 1073825 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 119314 ↔ P 1073825 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 119314 ≠ iter k 1073825 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 25: u = 11 + 25*16 = 411, B = 236818, arrivals 72/129. -/
theorem cell3_arrivals :
    iter 72 236818 = 1 ∧ iter 129 2131361 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 236818 ↔ P 2131361 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 236818 ≠ iter k 2131361 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 25: u = 19 + 25*32 = 819, B = 471826, arrivals 92/76. -/
theorem cell4_arrivals :
    iter 92 471826 = 1 ∧ iter 76 4246433 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 471826 ↔ P 4246433 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 91, value 2. -/
theorem cell4_meet : iter 91 471826 = iter 91 4246433 := by
  decide +kernel
/-- Cell 5 at j = 25: u = 3 + 25*64 = 1603, B = 923410, arrivals 104/58. -/
theorem cell5_arrivals :
    iter 104 923410 = 1 ∧ iter 58 8310689 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 923410 ↔ P 8310689 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 103, value 2. -/
theorem cell5_meet : iter 103 923410 = iter 103 8310689 := by
  decide +kernel
/-- Cell 6 at j = 25: u = 99 + 25*128 = 3299, B = 1900306, arrivals 86/86. -/
theorem cell6_arrivals :
    iter 86 1900306 = 1 ∧ iter 86 17102753 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1900306 ↔ P 17102753 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 25, value 30098. -/
theorem cell6_meet : iter 25 1900306 = iter 25 17102753 := by
  decide +kernel
/-- Cell 7 at j = 25: u = 35 + 25*256 = 6435, B = 3706642, arrivals 79/79. -/
theorem cell7_arrivals :
    iter 79 3706642 = 1 ∧ iter 79 33359777 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3706642 ↔ P 33359777 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 556625. -/
theorem cell7_meet : iter 17 3706642 = iter 17 33359777 := by
  decide +kernel
/-- Cell 8 at j = 25: u = 419 + 25*512 = 13219, B = 7614226, arrivals 88/115. -/
theorem cell8_arrivals :
    iter 88 7614226 = 1 ∧ iter 115 68528033 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7614226 ↔ P 68528033 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 7614226 ≠ iter k 68528033 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 25: u = 675 + 25*1024 = 26275, B = 15134482, arrivals 135/116. -/
theorem cell9_arrivals :
    iter 135 15134482 = 1 ∧ iter 116 136210337 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15134482 ↔ P 136210337 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 15134482 ≠ iter k 136210337 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 25: u = 163 + 25*2048 = 51363, B = 29585170, arrivals 79/128. -/
theorem cell10_arrivals :
    iter 79 29585170 = 1 ∧ iter 128 266266529 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29585170 ↔ P 266266529 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 29585170 ≠ iter k 266266529 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 25: u = 1187 + 25*4096 = 103587, B = 59666194, arrivals 183/183. -/
theorem cell11_arrivals :
    iter 183 59666194 = 1 ∧ iter 183 536995745 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 59666194 ↔ P 536995745 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 35, value 224255. -/
theorem cell11_meet : iter 35 59666194 = iter 35 536995745 := by
  decide +kernel
/-- Cell 12 at j = 25: u = 7331 + 25*8192 = 212131, B = 122187538, arrivals 119/108. -/
theorem cell12_arrivals :
    iter 119 122187538 = 1 ∧ iter 108 1099687841 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 122187538 ↔ P 1099687841 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 122187538 ≠ iter k 1099687841 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 25: u = 3235 + 25*16384 = 412835, B = 237793042, arrivals 131/85. -/
theorem cell13_arrivals :
    iter 131 237793042 = 1 ∧ iter 85 2140137377 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 237793042 ↔ P 2140137377 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 130, value 2. -/
theorem cell13_meet : iter 130 237793042 = iter 130 2140137377 := by
  decide +kernel
/-- Cell 14 at j = 25: u = 11427 + 25*32768 = 830627, B = 478441234, arrivals 167/140. -/
theorem cell14_arrivals :
    iter 167 478441234 = 1 ∧ iter 140 4305971105 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 478441234 ↔ P 4305971105 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 478441234 ≠ iter k 4305971105 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 25: u = 27811 + 25*131072 = 3304611, B = 1903456018, arrivals 142/134. -/
theorem cell16_arrivals :
    iter 142 1903456018 = 1 ∧ iter 134 17131104161 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1903456018 ↔ P 17131104161 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 141, value 2. -/
theorem cell16_meet : iter 141 1903456018 = iter 141 17131104161 := by
  decide +kernel
/-- Cell 17 at j = 25: u = 224419 + 25*262144 = 6778019, B = 3904139026, arrivals 170/170. -/
theorem cell17_arrivals :
    iter 170 3904139026 = 1 ∧ iter 170 35137251233 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3904139026 ↔ P 35137251233 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 67, value 49025. -/
theorem cell17_meet : iter 67 3904139026 = iter 67 35137251233 := by
  decide +kernel
/-- Cell 18 at j = 25: u = 93347 + 25*524288 = 13200547, B = 7603515154, arrivals 136/136. -/
theorem cell18_arrivals :
    iter 136 7603515154 = 1 ∧ iter 136 68431636385 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7603515154 ↔ P 68431636385 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 87, value 16130. -/
theorem cell18_meet : iter 87 7603515154 = iter 87 68431636385 := by
  decide +kernel
/-- Cell 28 at j = 25: u = 409824419 + 25*452984832 = 11734445219, B = 6759040446226, arrivals 119/119. -/
theorem cell28_arrivals :
    iter 119 6759040446226 = 1 ∧ iter 119 60831364016033 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6759040446226 ↔ P 60831364016033 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 36, value 1411315211. -/
theorem cell28_meet : iter 36 6759040446226 = iter 36 60831364016033 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 25: [0, 1, 2, 3, 8, 9, 10, 12, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 28882 ≠ iter k 259937 ∧
    iter k 58258 ≠ iter k 524321 ∧
    iter k 119314 ≠ iter k 1073825 ∧
    iter k 236818 ≠ iter k 2131361 ∧
    iter k 7614226 ≠ iter k 68528033 ∧
    iter k 15134482 ≠ iter k 136210337 ∧
    iter k 29585170 ≠ iter k 266266529 ∧
    iter k 122187538 ≠ iter k 1099687841 ∧
    iter k 478441234 ≠ iter k 4305971105 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell8_never_meet k, cell9_never_meet k, cell10_never_meet k, cell12_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ25
