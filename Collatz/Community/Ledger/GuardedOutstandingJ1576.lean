set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1576.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1576, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1576 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1576.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1576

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










/-- Cell 0 at j = 1576: u = 0 + 1576*2 = 3152, B = 1815634, arrivals 105/113. -/
theorem cell0_arrivals :
    iter 105 1815634 = 1 ∧ iter 113 16340705 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1815634 ↔ P 16340705 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 112, value 2. -/
theorem cell0_meet : iter 112 1815634 = iter 112 16340705 := by
  decide +kernel
/-- Cell 1 at j = 1576: u = 1 + 1576*4 = 6305, B = 3631762, arrivals 52/52. -/
theorem cell1_arrivals :
    iter 52 3631762 = 1 ∧ iter 52 32685857 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3631762 ↔ P 32685857 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 37, value 3413. -/
theorem cell1_meet : iter 37 3631762 = iter 37 32685857 := by
  decide +kernel
/-- Cell 2 at j = 1576: u = 7 + 1576*8 = 12615, B = 7266322, arrivals 199/126. -/
theorem cell2_arrivals :
    iter 199 7266322 = 1 ∧ iter 126 65396897 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7266322 ↔ P 65396897 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 7266322 ≠ iter k 65396897 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1576: u = 11 + 1576*16 = 25227, B = 14530834, arrivals 192/200. -/
theorem cell3_arrivals :
    iter 192 14530834 = 1 ∧ iter 200 130777505 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14530834 ↔ P 130777505 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 199, value 2. -/
theorem cell3_meet : iter 199 14530834 = iter 199 130777505 := by
  decide +kernel
/-- Cell 4 at j = 1576: u = 19 + 1576*32 = 50451, B = 29059858, arrivals 147/147. -/
theorem cell4_arrivals :
    iter 147 29059858 = 1 ∧ iter 147 261538721 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29059858 ↔ P 261538721 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 89, value 3746. -/
theorem cell4_meet : iter 89 29059858 = iter 89 261538721 := by
  decide +kernel
/-- Cell 5 at j = 1576: u = 3 + 1576*64 = 100867, B = 58099474, arrivals 102/118. -/
theorem cell5_arrivals :
    iter 102 58099474 = 1 ∧ iter 118 522895265 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 58099474 ↔ P 522895265 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 117, value 2. -/
theorem cell5_meet : iter 117 58099474 = iter 117 522895265 := by
  decide +kernel
/-- Cell 6 at j = 1576: u = 99 + 1576*128 = 201827, B = 116252434, arrivals 157/157. -/
theorem cell6_arrivals :
    iter 157 116252434 = 1 ∧ iter 157 1046271905 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 116252434 ↔ P 1046271905 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 31, value 258923. -/
theorem cell6_meet : iter 31 116252434 = iter 31 1046271905 := by
  decide +kernel
/-- Cell 7 at j = 1576: u = 35 + 1576*256 = 403491, B = 232410898, arrivals 131/131. -/
theorem cell7_arrivals :
    iter 131 232410898 = 1 ∧ iter 131 2091698081 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 232410898 ↔ P 2091698081 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 23267333. -/
theorem cell7_meet : iter 16 232410898 = iter 16 2091698081 := by
  decide +kernel
/-- Cell 8 at j = 1576: u = 419 + 1576*512 = 807331, B = 465022738, arrivals 197/197. -/
theorem cell8_arrivals :
    iter 197 465022738 = 1 ∧ iter 197 4185204641 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 465022738 ↔ P 4185204641 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 34916087. -/
theorem cell8_meet : iter 18 465022738 = iter 18 4185204641 := by
  decide +kernel
/-- Cell 9 at j = 1576: u = 675 + 1576*1024 = 1614499, B = 929951506, arrivals 244/160. -/
theorem cell9_arrivals :
    iter 244 929951506 = 1 ∧ iter 160 8369563553 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 929951506 ↔ P 8369563553 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 243, value 2. -/
theorem cell9_meet : iter 243 929951506 = iter 243 8369563553 := by
  decide +kernel
/-- Cell 10 at j = 1576: u = 163 + 1576*2048 = 3227811, B = 1859219218, arrivals 115/161. -/
theorem cell10_arrivals :
    iter 115 1859219218 = 1 ∧ iter 161 16732972961 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1859219218 ↔ P 16732972961 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 160, value 2. -/
theorem cell10_meet : iter 160 1859219218 = iter 160 16732972961 := by
  decide +kernel
/-- Cell 11 at j = 1576: u = 1187 + 1576*4096 = 6456483, B = 3718934290, arrivals 124/89. -/
theorem cell11_arrivals :
    iter 124 3718934290 = 1 ∧ iter 89 33470408609 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3718934290 ↔ P 33470408609 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 3718934290 ≠ iter k 33470408609 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1576: u = 7331 + 1576*8192 = 12917923, B = 7440723730, arrivals 209/201. -/
theorem cell12_arrivals :
    iter 209 7440723730 = 1 ∧ iter 201 66966513569 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7440723730 ↔ P 66966513569 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 208, value 2. -/
theorem cell12_meet : iter 208 7440723730 = iter 208 66966513569 := by
  decide +kernel
/-- Cell 13 at j = 1576: u = 3235 + 1576*16384 = 25824419, B = 14874865426, arrivals 126/175. -/
theorem cell13_arrivals :
    iter 126 14874865426 = 1 ∧ iter 175 133873788833 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14874865426 ↔ P 133873788833 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 14874865426 ≠ iter k 133873788833 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1576: u = 11427 + 1576*32768 = 51653795, B = 29752586002, arrivals 157/157. -/
theorem cell14_arrivals :
    iter 157 29752586002 = 1 ∧ iter 157 267773274017 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29752586002 ↔ P 267773274017 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 37, value 83868230. -/
theorem cell14_meet : iter 37 29752586002 = iter 37 267773274017 := by
  decide +kernel
/-- Cell 16 at j = 1576: u = 27811 + 1576*131072 = 206597283, B = 119000035090, arrivals 232/129. -/
theorem cell16_arrivals :
    iter 232 119000035090 = 1 ∧ iter 129 1071000315809 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 119000035090 ↔ P 1071000315809 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 119000035090 ≠ iter k 1071000315809 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1576: u = 224419 + 1576*262144 = 413363363, B = 238097297170, arrivals 130/228. -/
theorem cell17_arrivals :
    iter 130 238097297170 = 1 ∧ iter 228 2142875674529 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 238097297170 ↔ P 2142875674529 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 227, value 2. -/
theorem cell17_meet : iter 227 238097297170 = iter 227 2142875674529 := by
  decide +kernel
/-- Cell 18 at j = 1576: u = 93347 + 1576*524288 = 826371235, B = 475989831442, arrivals 161/131. -/
theorem cell18_arrivals :
    iter 161 475989831442 = 1 ∧ iter 131 4283908482977 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 475989831442 ↔ P 4283908482977 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 160, value 2. -/
theorem cell18_meet : iter 160 475989831442 = iter 160 4283908482977 := by
  decide +kernel
/-- Cell 28 at j = 1576: u = 409824419 + 1576*452984832 = 714313919651, B = 411444817719058, arrivals 239/239. -/
theorem cell28_arrivals :
    iter 239 411444817719058 = 1 ∧ iter 239 3703003359471521 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 411444817719058 ↔ P 3703003359471521 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 38, value 193300550840. -/
theorem cell28_meet : iter 38 411444817719058 = iter 38 3703003359471521 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 1576: [2, 11, 13, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 7266322 ≠ iter k 65396897 ∧
    iter k 3718934290 ≠ iter k 33470408609 ∧
    iter k 14874865426 ≠ iter k 133873788833 ∧
    iter k 119000035090 ≠ iter k 1071000315809 :=
  ⟨cell2_never_meet k, cell11_never_meet k, cell13_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ1576
