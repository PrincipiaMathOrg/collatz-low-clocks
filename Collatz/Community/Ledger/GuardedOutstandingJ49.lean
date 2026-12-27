set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 49.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 49, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 49 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 49.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ49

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










/-- Cell 0 at j = 49: u = 0 + 49*2 = 98, B = 56530, arrivals 108/81. -/
theorem cell0_arrivals :
    iter 108 56530 = 1 ∧ iter 81 508769 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 56530 ↔ P 508769 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 56530 ≠ iter k 508769 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 49: u = 1 + 49*4 = 197, B = 113554, arrivals 128/128. -/
theorem cell1_arrivals :
    iter 128 113554 = 1 ∧ iter 128 1021985 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 113554 ↔ P 1021985 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 41, value 1622. -/
theorem cell1_meet : iter 41 113554 = iter 41 1021985 := by
  decide +kernel
/-- Cell 2 at j = 49: u = 7 + 49*8 = 399, B = 229906, arrivals 64/186. -/
theorem cell2_arrivals :
    iter 64 229906 = 1 ∧ iter 186 2069153 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 229906 ↔ P 2069153 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 185, value 2. -/
theorem cell2_meet : iter 185 229906 = iter 185 2069153 := by
  decide +kernel
/-- Cell 3 at j = 49: u = 11 + 49*16 = 795, B = 458002, arrivals 41/111. -/
theorem cell3_arrivals :
    iter 41 458002 = 1 ∧ iter 111 4122017 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 458002 ↔ P 4122017 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 110, value 2. -/
theorem cell3_meet : iter 110 458002 = iter 110 4122017 := by
  decide +kernel
/-- Cell 4 at j = 49: u = 19 + 49*32 = 1587, B = 914194, arrivals 74/74. -/
theorem cell4_arrivals :
    iter 74 914194 = 1 ∧ iter 74 8227745 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 914194 ↔ P 8227745 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 55, value 65. -/
theorem cell4_meet : iter 55 914194 = iter 55 8227745 := by
  decide +kernel
/-- Cell 5 at j = 49: u = 3 + 49*64 = 3139, B = 1808146, arrivals 170/94. -/
theorem cell5_arrivals :
    iter 170 1808146 = 1 ∧ iter 94 16273313 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1808146 ↔ P 16273313 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 169, value 2. -/
theorem cell5_meet : iter 169 1808146 = iter 169 16273313 := by
  decide +kernel
/-- Cell 6 at j = 49: u = 99 + 49*128 = 6371, B = 3669778, arrivals 133/133. -/
theorem cell6_arrivals :
    iter 133 3669778 = 1 ∧ iter 133 33028001 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3669778 ↔ P 33028001 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 45, value 9821. -/
theorem cell6_meet : iter 45 3669778 = iter 45 33028001 := by
  decide +kernel
/-- Cell 7 at j = 49: u = 35 + 49*256 = 12579, B = 7245586, arrivals 80/80. -/
theorem cell7_arrivals :
    iter 80 7245586 = 1 ∧ iter 80 65210273 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7245586 ↔ P 65210273 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 1088066. -/
theorem cell7_meet : iter 17 7245586 = iter 17 65210273 := by
  decide +kernel
/-- Cell 8 at j = 49: u = 419 + 49*512 = 25507, B = 14692114, arrivals 81/81. -/
theorem cell8_arrivals :
    iter 81 14692114 = 1 ∧ iter 81 132229025 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14692114 ↔ P 132229025 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 21, value 1241048. -/
theorem cell8_meet : iter 21 14692114 = iter 21 132229025 := by
  decide +kernel
/-- Cell 9 at j = 49: u = 675 + 49*1024 = 50851, B = 29290258, arrivals 220/220. -/
theorem cell9_arrivals :
    iter 220 29290258 = 1 ∧ iter 220 263612321 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29290258 ↔ P 263612321 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 22, value 1237079. -/
theorem cell9_meet : iter 22 29290258 = iter 22 263612321 := by
  decide +kernel
/-- Cell 10 at j = 49: u = 163 + 49*2048 = 100515, B = 57896722, arrivals 99/118. -/
theorem cell10_arrivals :
    iter 99 57896722 = 1 ∧ iter 118 521070497 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 57896722 ↔ P 521070497 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 57896722 ≠ iter k 521070497 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 49: u = 1187 + 49*4096 = 201891, B = 116289298, arrivals 119/119. -/
theorem cell11_arrivals :
    iter 119 116289298 = 1 ∧ iter 119 1046603681 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 116289298 ↔ P 1046603681 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 33, value 582761. -/
theorem cell11_meet : iter 33 116289298 = iter 33 1046603681 := by
  decide +kernel
/-- Cell 12 at j = 49: u = 7331 + 49*8192 = 408739, B = 235433746, arrivals 120/101. -/
theorem cell12_arrivals :
    iter 120 235433746 = 1 ∧ iter 101 2118903713 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 235433746 ↔ P 2118903713 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 235433746 ≠ iter k 2118903713 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 49: u = 3235 + 49*16384 = 806051, B = 464285458, arrivals 167/159. -/
theorem cell13_arrivals :
    iter 167 464285458 = 1 ∧ iter 159 4178569121 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 464285458 ↔ P 4178569121 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 166, value 2. -/
theorem cell13_meet : iter 166 464285458 = iter 166 4178569121 := by
  decide +kernel
/-- Cell 14 at j = 49: u = 11427 + 49*32768 = 1617059, B = 931426066, arrivals 122/122. -/
theorem cell14_arrivals :
    iter 122 931426066 = 1 ∧ iter 122 8382834593 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 931426066 ↔ P 8382834593 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 49, value 1401878. -/
theorem cell14_meet : iter 49 931426066 = iter 49 8382834593 := by
  decide +kernel
/-- Cell 16 at j = 49: u = 27811 + 49*131072 = 6450339, B = 3715395346, arrivals 143/173. -/
theorem cell16_arrivals :
    iter 143 3715395346 = 1 ∧ iter 173 33438558113 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3715395346 ↔ P 33438558113 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 172, value 2. -/
theorem cell16_meet : iter 172 3715395346 = iter 172 33438558113 := by
  decide +kernel
/-- Cell 17 at j = 49: u = 224419 + 49*262144 = 13069475, B = 7528017682, arrivals 125/182. -/
theorem cell17_arrivals :
    iter 125 7528017682 = 1 ∧ iter 182 67752159137 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7528017682 ↔ P 67752159137 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 7528017682 ≠ iter k 67752159137 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 49: u = 93347 + 49*524288 = 25783459, B = 14851272466, arrivals 156/145. -/
theorem cell18_arrivals :
    iter 156 14851272466 = 1 ∧ iter 145 133661452193 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14851272466 ↔ P 133661452193 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 14851272466 ≠ iter k 133661452193 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 49: u = 409824419 + 49*452984832 = 22606081187, B = 13021102763794, arrivals 169/169. -/
theorem cell28_arrivals :
    iter 169 13021102763794 = 1 ∧ iter 169 117189924874145 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13021102763794 ↔ P 117189924874145 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 39, value 3058716782. -/
theorem cell28_meet : iter 39 13021102763794 = iter 39 117189924874145 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 49: [0, 10, 12, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 56530 ≠ iter k 508769 ∧
    iter k 57896722 ≠ iter k 521070497 ∧
    iter k 235433746 ≠ iter k 2118903713 ∧
    iter k 7528017682 ≠ iter k 67752159137 ∧
    iter k 14851272466 ≠ iter k 133661452193 :=
  ⟨cell0_never_meet k, cell10_never_meet k, cell12_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ49
