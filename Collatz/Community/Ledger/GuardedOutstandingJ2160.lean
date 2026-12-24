set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2160.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2160, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2160 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2160.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2160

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










/-- Cell 0 at j = 2160: u = 0 + 2160*2 = 4320, B = 2488402, arrivals 161/180. -/
theorem cell0_arrivals :
    iter 161 2488402 = 1 ∧ iter 180 22395617 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2488402 ↔ P 22395617 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2488402 ≠ iter k 22395617 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2160: u = 1 + 2160*4 = 8641, B = 4977298, arrivals 162/124. -/
theorem cell1_arrivals :
    iter 162 4977298 = 1 ∧ iter 124 44795681 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4977298 ↔ P 44795681 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 161, value 2. -/
theorem cell1_meet : iter 161 4977298 = iter 161 44795681 := by
  decide +kernel
/-- Cell 2 at j = 2160: u = 7 + 2160*8 = 17287, B = 9957394, arrivals 163/177. -/
theorem cell2_arrivals :
    iter 163 9957394 = 1 ∧ iter 177 89616545 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9957394 ↔ P 89616545 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 176, value 2. -/
theorem cell2_meet : iter 176 9957394 = iter 176 89616545 := by
  decide +kernel
/-- Cell 3 at j = 2160: u = 11 + 2160*16 = 34571, B = 19912978, arrivals 110/126. -/
theorem cell3_arrivals :
    iter 110 19912978 = 1 ∧ iter 126 179216801 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19912978 ↔ P 179216801 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 125, value 2. -/
theorem cell3_meet : iter 125 19912978 = iter 125 179216801 := by
  decide +kernel
/-- Cell 4 at j = 2160: u = 19 + 2160*32 = 69139, B = 39824146, arrivals 157/157. -/
theorem cell4_arrivals :
    iter 157 39824146 = 1 ∧ iter 157 358417313 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39824146 ↔ P 358417313 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 97, value 182. -/
theorem cell4_meet : iter 97 39824146 = iter 97 358417313 := by
  decide +kernel
/-- Cell 5 at j = 2160: u = 3 + 2160*64 = 138243, B = 79628050, arrivals 131/158. -/
theorem cell5_arrivals :
    iter 131 79628050 = 1 ∧ iter 158 716652449 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 79628050 ↔ P 716652449 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 79628050 ≠ iter k 716652449 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2160: u = 99 + 2160*128 = 276579, B = 159309586, arrivals 132/167. -/
theorem cell6_arrivals :
    iter 132 159309586 = 1 ∧ iter 167 1433786273 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 159309586 ↔ P 1433786273 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 159309586 ≠ iter k 1433786273 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2160: u = 35 + 2160*256 = 552995, B = 318525202, arrivals 130/130. -/
theorem cell7_arrivals :
    iter 130 318525202 = 1 ∧ iter 130 2866726817 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 318525202 ↔ P 2866726817 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 31888487. -/
theorem cell7_meet : iter 16 318525202 = iter 16 2866726817 := by
  decide +kernel
/-- Cell 8 at j = 2160: u = 419 + 2160*512 = 1106339, B = 637251346, arrivals 85/85. -/
theorem cell8_arrivals :
    iter 85 637251346 = 1 ∧ iter 85 5735262113 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 637251346 ↔ P 5735262113 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 47847818. -/
theorem cell8_meet : iter 18 637251346 = iter 18 5735262113 := by
  decide +kernel
/-- Cell 9 at j = 2160: u = 675 + 2160*1024 = 2212515, B = 1274408722, arrivals 100/100. -/
theorem cell9_arrivals :
    iter 100 1274408722 = 1 ∧ iter 100 11469678497 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1274408722 ↔ P 11469678497 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 30, value 17030513. -/
theorem cell9_meet : iter 30 1274408722 = iter 30 11469678497 := by
  decide +kernel
/-- Cell 10 at j = 2160: u = 163 + 2160*2048 = 4423843, B = 2548133650, arrivals 171/190. -/
theorem cell10_arrivals :
    iter 171 2548133650 = 1 ∧ iter 190 22933202849 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2548133650 ↔ P 22933202849 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2548133650 ≠ iter k 22933202849 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2160: u = 1187 + 2160*4096 = 8848547, B = 5096763154, arrivals 134/134. -/
theorem cell11_arrivals :
    iter 134 5096763154 = 1 ∧ iter 134 45870868385 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5096763154 ↔ P 45870868385 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 91, value 54737. -/
theorem cell11_meet : iter 91 5096763154 = iter 91 45870868385 := by
  decide +kernel
/-- Cell 12 at j = 2160: u = 7331 + 2160*8192 = 17702051, B = 10196381458, arrivals 173/187. -/
theorem cell12_arrivals :
    iter 173 10196381458 = 1 ∧ iter 187 91767433121 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10196381458 ↔ P 91767433121 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 186, value 2. -/
theorem cell12_meet : iter 186 10196381458 = iter 186 91767433121 := by
  decide +kernel
/-- Cell 13 at j = 2160: u = 3235 + 2160*16384 = 35392675, B = 20386180882, arrivals 193/231. -/
theorem cell13_arrivals :
    iter 193 20386180882 = 1 ∧ iter 231 183475627937 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20386180882 ↔ P 183475627937 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 230, value 2. -/
theorem cell13_meet : iter 230 20386180882 = iter 230 183475627937 := by
  decide +kernel
/-- Cell 14 at j = 2160: u = 11427 + 2160*32768 = 70790307, B = 40775216914, arrivals 194/194. -/
theorem cell14_arrivals :
    iter 194 40775216914 = 1 ∧ iter 194 366976952225 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 40775216914 ↔ P 366976952225 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 49, value 20456750. -/
theorem cell14_meet : iter 49 40775216914 = iter 49 366976952225 := by
  decide +kernel
/-- Cell 16 at j = 2160: u = 27811 + 2160*131072 = 283143331, B = 163090558738, arrivals 169/223. -/
theorem cell16_arrivals :
    iter 169 163090558738 = 1 ∧ iter 223 1467815028641 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 163090558738 ↔ P 1467815028641 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 222, value 2. -/
theorem cell16_meet : iter 222 163090558738 = iter 222 1467815028641 := by
  decide +kernel
/-- Cell 17 at j = 2160: u = 224419 + 2160*262144 = 566455459, B = 326278344466, arrivals 143/170. -/
theorem cell17_arrivals :
    iter 143 326278344466 = 1 ∧ iter 170 2936505100193 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 326278344466 ↔ P 2936505100193 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 326278344466 ≠ iter k 2936505100193 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2160: u = 93347 + 2160*524288 = 1132555427, B = 652351926034, arrivals 198/171. -/
theorem cell18_arrivals :
    iter 198 652351926034 = 1 ∧ iter 171 5871167334305 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 652351926034 ↔ P 5871167334305 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 652351926034 ≠ iter k 5871167334305 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2160: u = 409824419 + 2160*452984832 = 978857061539, B = 563821667446546, arrivals 222/333. -/
theorem cell28_arrivals :
    iter 222 563821667446546 = 1 ∧ iter 333 5074395007018913 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 563821667446546 ↔ P 5074395007018913 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 563821667446546 ≠ iter k 5074395007018913 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 2160: [0, 5, 6, 10, 17, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2488402 ≠ iter k 22395617 ∧
    iter k 79628050 ≠ iter k 716652449 ∧
    iter k 159309586 ≠ iter k 1433786273 ∧
    iter k 2548133650 ≠ iter k 22933202849 ∧
    iter k 326278344466 ≠ iter k 2936505100193 ∧
    iter k 652351926034 ≠ iter k 5871167334305 ∧
    iter k 563821667446546 ≠ iter k 5074395007018913 :=
  ⟨cell0_never_meet k, cell5_never_meet k, cell6_never_meet k, cell10_never_meet k, cell17_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2160
