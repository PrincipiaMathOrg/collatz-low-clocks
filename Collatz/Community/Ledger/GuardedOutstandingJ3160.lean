set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3160.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3160, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3160 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3160.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3160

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










/-- Cell 0 at j = 3160: u = 0 + 3160*2 = 6320, B = 3640402, arrivals 171/79. -/
theorem cell0_arrivals :
    iter 171 3640402 = 1 ∧ iter 79 32763617 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3640402 ↔ P 32763617 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 170, value 2. -/
theorem cell0_meet : iter 170 3640402 = iter 170 32763617 := by
  decide +kernel
/-- Cell 1 at j = 3160: u = 1 + 3160*4 = 12641, B = 7281298, arrivals 172/134. -/
theorem cell1_arrivals :
    iter 172 7281298 = 1 ∧ iter 134 65531681 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7281298 ↔ P 65531681 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 171, value 2. -/
theorem cell1_meet : iter 171 7281298 = iter 171 65531681 := by
  decide +kernel
/-- Cell 2 at j = 3160: u = 7 + 3160*8 = 25287, B = 14565394, arrivals 127/265. -/
theorem cell2_arrivals :
    iter 127 14565394 = 1 ∧ iter 265 131088545 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14565394 ↔ P 131088545 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 264, value 2. -/
theorem cell2_meet : iter 264 14565394 = iter 264 131088545 := by
  decide +kernel
/-- Cell 3 at j = 3160: u = 11 + 3160*16 = 50571, B = 29128978, arrivals 82/155. -/
theorem cell3_arrivals :
    iter 82 29128978 = 1 ∧ iter 155 262160801 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29128978 ↔ P 262160801 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 29128978 ≠ iter k 262160801 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3160: u = 19 + 3160*32 = 101139, B = 58256146, arrivals 156/156. -/
theorem cell4_arrivals :
    iter 156 58256146 = 1 ∧ iter 156 524305313 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 58256146 ↔ P 524305313 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 31, value 3503270. -/
theorem cell4_meet : iter 31 58256146 = iter 31 524305313 := by
  decide +kernel
/-- Cell 5 at j = 3160: u = 3 + 3160*64 = 202243, B = 116492050, arrivals 176/84. -/
theorem cell5_arrivals :
    iter 176 116492050 = 1 ∧ iter 84 1048428449 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 116492050 ↔ P 1048428449 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 175, value 2. -/
theorem cell5_meet : iter 175 116492050 = iter 175 1048428449 := by
  decide +kernel
/-- Cell 6 at j = 3160: u = 99 + 3160*128 = 404579, B = 233037586, arrivals 85/196. -/
theorem cell6_arrivals :
    iter 85 233037586 = 1 ∧ iter 196 2097338273 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 233037586 ↔ P 2097338273 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 233037586 ≠ iter k 2097338273 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3160: u = 35 + 3160*256 = 808995, B = 465981202, arrivals 159/159. -/
theorem cell7_arrivals :
    iter 159 465981202 = 1 ∧ iter 159 4193830817 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 465981202 ↔ P 4193830817 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 46650737. -/
theorem cell7_meet : iter 16 465981202 = iter 16 4193830817 := by
  decide +kernel
/-- Cell 8 at j = 3160: u = 419 + 3160*512 = 1618339, B = 932163346, arrivals 136/136. -/
theorem cell8_arrivals :
    iter 136 932163346 = 1 ∧ iter 136 8389470113 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 932163346 ↔ P 8389470113 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 69991193. -/
theorem cell8_meet : iter 18 932163346 = iter 18 8389470113 := by
  decide +kernel
/-- Cell 9 at j = 3160: u = 675 + 3160*1024 = 3236515, B = 1864232722, arrivals 115/137. -/
theorem cell9_arrivals :
    iter 115 1864232722 = 1 ∧ iter 137 16778094497 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1864232722 ↔ P 16778094497 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 136, value 2. -/
theorem cell9_meet : iter 136 1864232722 = iter 136 16778094497 := by
  decide +kernel
/-- Cell 10 at j = 3160: u = 163 + 3160*2048 = 6471843, B = 3727781650, arrivals 89/124. -/
theorem cell10_arrivals :
    iter 89 3727781650 = 1 ∧ iter 124 33550034849 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3727781650 ↔ P 33550034849 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3727781650 ≠ iter k 33550034849 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3160: u = 1187 + 3160*4096 = 12944547, B = 7456059154, arrivals 201/201. -/
theorem cell11_arrivals :
    iter 201 7456059154 = 1 ∧ iter 201 67104532385 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7456059154 ↔ P 67104532385 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 51, value 8416514. -/
theorem cell11_meet : iter 51 7456059154 = iter 51 67104532385 := by
  decide +kernel
/-- Cell 12 at j = 3160: u = 7331 + 3160*8192 = 25894051, B = 14914973458, arrivals 164/172. -/
theorem cell12_arrivals :
    iter 164 14914973458 = 1 ∧ iter 172 134234761121 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14914973458 ↔ P 134234761121 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 171, value 2. -/
theorem cell12_meet : iter 171 14914973458 = iter 171 134234761121 := by
  decide +kernel
/-- Cell 13 at j = 3160: u = 3235 + 3160*16384 = 51776675, B = 29823364882, arrivals 203/203. -/
theorem cell13_arrivals :
    iter 203 29823364882 = 1 ∧ iter 203 268410283937 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29823364882 ↔ P 268410283937 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 83, value 337412. -/
theorem cell13_meet : iter 83 29823364882 = iter 83 268410283937 := by
  decide +kernel
/-- Cell 14 at j = 3160: u = 11427 + 3160*32768 = 103558307, B = 59649584914, arrivals 166/212. -/
theorem cell14_arrivals :
    iter 166 59649584914 = 1 ∧ iter 212 536846264225 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 59649584914 ↔ P 536846264225 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 211, value 2. -/
theorem cell14_meet : iter 211 59649584914 = iter 211 536846264225 := by
  decide +kernel
/-- Cell 16 at j = 3160: u = 27811 + 3160*131072 = 414215331, B = 238588030738, arrivals 206/187. -/
theorem cell16_arrivals :
    iter 206 238588030738 = 1 ∧ iter 187 2147292276641 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 238588030738 ↔ P 2147292276641 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 238588030738 ≠ iter k 2147292276641 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3160: u = 224419 + 3160*262144 = 828599459, B = 477273288466, arrivals 188/169. -/
theorem cell17_arrivals :
    iter 188 477273288466 = 1 ∧ iter 169 4295459596193 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 477273288466 ↔ P 4295459596193 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 477273288466 ≠ iter k 4295459596193 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3160: u = 93347 + 3160*524288 = 1656843427, B = 954341814034, arrivals 97/208. -/
theorem cell18_arrivals :
    iter 97 954341814034 = 1 ∧ iter 208 8589076326305 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 954341814034 ↔ P 8589076326305 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 954341814034 ≠ iter k 8589076326305 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3160: u = 409824419 + 3160*452984832 = 1431841893539, B = 824740930678546, arrivals 224/224. -/
theorem cell28_arrivals :
    iter 224 824740930678546 = 1 ∧ iter 224 7422668376106913 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 824740930678546 ↔ P 7422668376106913 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 135, value 5266397. -/
theorem cell28_meet : iter 135 824740930678546 = iter 135 7422668376106913 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 3160: [3, 6, 10, 16, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 29128978 ≠ iter k 262160801 ∧
    iter k 233037586 ≠ iter k 2097338273 ∧
    iter k 3727781650 ≠ iter k 33550034849 ∧
    iter k 238588030738 ≠ iter k 2147292276641 ∧
    iter k 477273288466 ≠ iter k 4295459596193 ∧
    iter k 954341814034 ≠ iter k 8589076326305 :=
  ⟨cell3_never_meet k, cell6_never_meet k, cell10_never_meet k, cell16_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3160
