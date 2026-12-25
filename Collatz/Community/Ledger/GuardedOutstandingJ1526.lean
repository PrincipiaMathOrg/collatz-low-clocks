set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1526.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1526, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1526 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1526.  For the 2 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1526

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










/-- Cell 0 at j = 1526: u = 0 + 1526*2 = 3052, B = 1758034, arrivals 143/67. -/
theorem cell0_arrivals :
    iter 143 1758034 = 1 ∧ iter 67 15822305 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1758034 ↔ P 15822305 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 142, value 2. -/
theorem cell0_meet : iter 142 1758034 = iter 142 15822305 := by
  decide +kernel
/-- Cell 1 at j = 1526: u = 1 + 1526*4 = 6105, B = 3516562, arrivals 71/71. -/
theorem cell1_arrivals :
    iter 71 3516562 = 1 ∧ iter 71 31649057 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3516562 ↔ P 31649057 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 38, value 14870. -/
theorem cell1_meet : iter 38 3516562 = iter 38 31649057 := by
  decide +kernel
/-- Cell 2 at j = 1526: u = 7 + 1526*8 = 12215, B = 7035922, arrivals 134/118. -/
theorem cell2_arrivals :
    iter 134 7035922 = 1 ∧ iter 118 63323297 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7035922 ↔ P 63323297 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 133, value 2. -/
theorem cell2_meet : iter 133 7035922 = iter 133 63323297 := by
  decide +kernel
/-- Cell 3 at j = 1526: u = 11 + 1526*16 = 24427, B = 14070034, arrivals 103/135. -/
theorem cell3_arrivals :
    iter 103 14070034 = 1 ∧ iter 135 126630305 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14070034 ↔ P 126630305 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 134, value 2. -/
theorem cell3_meet : iter 134 14070034 = iter 134 126630305 := by
  decide +kernel
/-- Cell 4 at j = 1526: u = 19 + 1526*32 = 48851, B = 28138258, arrivals 90/90. -/
theorem cell4_arrivals :
    iter 90 28138258 = 1 ∧ iter 90 253244321 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28138258 ↔ P 253244321 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 36, value 158636. -/
theorem cell4_meet : iter 36 28138258 = iter 36 253244321 := by
  decide +kernel
/-- Cell 5 at j = 1526: u = 3 + 1526*64 = 97667, B = 56256274, arrivals 105/105. -/
theorem cell5_arrivals :
    iter 105 56256274 = 1 ∧ iter 105 506306465 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 56256274 ↔ P 506306465 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 83, value 1910. -/
theorem cell5_meet : iter 83 56256274 = iter 83 506306465 := by
  decide +kernel
/-- Cell 6 at j = 1526: u = 99 + 1526*128 = 195427, B = 112566034, arrivals 138/138. -/
theorem cell6_arrivals :
    iter 138 112566034 = 1 ∧ iter 138 1013094305 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 112566034 ↔ P 1013094305 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 36, value 154211384. -/
theorem cell6_meet : iter 36 112566034 = iter 36 1013094305 := by
  decide +kernel
/-- Cell 7 at j = 1526: u = 35 + 1526*256 = 390691, B = 225038098, arrivals 93/169. -/
theorem cell7_arrivals :
    iter 93 225038098 = 1 ∧ iter 169 2025342881 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 225038098 ↔ P 2025342881 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 168, value 2. -/
theorem cell7_meet : iter 168 225038098 = iter 168 2025342881 := by
  decide +kernel
/-- Cell 8 at j = 1526: u = 419 + 1526*512 = 781731, B = 450277138, arrivals 108/132. -/
theorem cell8_arrivals :
    iter 108 450277138 = 1 ∧ iter 132 4052494241 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 450277138 ↔ P 4052494241 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 131, value 2. -/
theorem cell8_meet : iter 131 450277138 = iter 131 4052494241 := by
  decide +kernel
/-- Cell 9 at j = 1526: u = 675 + 1526*1024 = 1563299, B = 900460306, arrivals 179/125. -/
theorem cell9_arrivals :
    iter 179 900460306 = 1 ∧ iter 125 8104142753 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 900460306 ↔ P 8104142753 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 178, value 2. -/
theorem cell9_meet : iter 178 900460306 = iter 178 8104142753 := by
  decide +kernel
/-- Cell 10 at j = 1526: u = 163 + 1526*2048 = 3125411, B = 1800236818, arrivals 96/172. -/
theorem cell10_arrivals :
    iter 96 1800236818 = 1 ∧ iter 172 16202131361 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1800236818 ↔ P 16202131361 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 171, value 2. -/
theorem cell10_meet : iter 171 1800236818 = iter 171 16202131361 := by
  decide +kernel
/-- Cell 11 at j = 1526: u = 1187 + 1526*4096 = 6251683, B = 3600969490, arrivals 173/173. -/
theorem cell11_arrivals :
    iter 173 3600969490 = 1 ∧ iter 173 32408725409 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3600969490 ↔ P 32408725409 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 51, value 12194489. -/
theorem cell11_meet : iter 51 3600969490 = iter 51 32408725409 := by
  decide +kernel
/-- Cell 12 at j = 1526: u = 7331 + 1526*8192 = 12508323, B = 7204794130, arrivals 144/166. -/
theorem cell12_arrivals :
    iter 144 7204794130 = 1 ∧ iter 166 64843147169 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7204794130 ↔ P 64843147169 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 165, value 2. -/
theorem cell12_meet : iter 165 7204794130 = iter 165 64843147169 := by
  decide +kernel
/-- Cell 13 at j = 1526: u = 3235 + 1526*16384 = 25005219, B = 14403006226, arrivals 183/240. -/
theorem cell13_arrivals :
    iter 183 14403006226 = 1 ∧ iter 240 129627056033 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14403006226 ↔ P 129627056033 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 14403006226 ≠ iter k 129627056033 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1526: u = 11427 + 1526*32768 = 50015395, B = 28808867602, arrivals 100/176. -/
theorem cell14_arrivals :
    iter 100 28808867602 = 1 ∧ iter 176 259279808417 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28808867602 ↔ P 259279808417 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 175, value 2. -/
theorem cell14_meet : iter 175 28808867602 = iter 175 259279808417 := by
  decide +kernel
/-- Cell 16 at j = 1526: u = 27811 + 1526*131072 = 200043683, B = 115225161490, arrivals 224/151. -/
theorem cell16_arrivals :
    iter 224 115225161490 = 1 ∧ iter 151 1037026453409 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 115225161490 ↔ P 1037026453409 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 115225161490 ≠ iter k 1037026453409 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1526: u = 224419 + 1526*262144 = 400256163, B = 230547549970, arrivals 133/187. -/
theorem cell17_arrivals :
    iter 133 230547549970 = 1 ∧ iter 187 2074927949729 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 230547549970 ↔ P 2074927949729 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 186, value 2. -/
theorem cell17_meet : iter 186 230547549970 = iter 186 2074927949729 := by
  decide +kernel
/-- Cell 18 at j = 1526: u = 93347 + 1526*524288 = 800156835, B = 460890337042, arrivals 118/118. -/
theorem cell18_arrivals :
    iter 118 460890337042 = 1 ∧ iter 118 4148013033377 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 460890337042 ↔ P 4148013033377 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 105, value 2720. -/
theorem cell18_meet : iter 105 460890337042 = iter 105 4148013033377 := by
  decide +kernel
/-- Cell 28 at j = 1526: u = 409824419 + 1526*452984832 = 691664678051, B = 398398854557458, arrivals 223/155. -/
theorem cell28_arrivals :
    iter 223 398398854557458 = 1 ∧ iter 155 3585589691017121 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 398398854557458 ↔ P 3585589691017121 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 222, value 2. -/
theorem cell28_meet : iter 222 398398854557458 = iter 222 3585589691017121 := by
  decide +kernel
/-- The 2 opposite-parity cells at j = 1526: [13, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 14403006226 ≠ iter k 129627056033 ∧
    iter k 115225161490 ≠ iter k 1037026453409 :=
  ⟨cell13_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ1526
