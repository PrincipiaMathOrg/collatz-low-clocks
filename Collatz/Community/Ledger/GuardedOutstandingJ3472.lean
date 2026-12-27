set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3472.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3472, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3472 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3472.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3472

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










/-- Cell 0 at j = 3472: u = 0 + 3472*2 = 6944, B = 3999826, arrivals 95/95. -/
theorem cell0_arrivals :
    iter 95 3999826 = 1 ∧ iter 95 35998433 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3999826 ↔ P 35998433 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 50, value 335. -/
theorem cell0_meet : iter 50 3999826 = iter 50 35998433 := by
  decide +kernel
/-- Cell 1 at j = 3472: u = 1 + 3472*4 = 13889, B = 8000146, arrivals 180/80. -/
theorem cell1_arrivals :
    iter 180 8000146 = 1 ∧ iter 80 72001313 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8000146 ↔ P 72001313 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 179, value 2. -/
theorem cell1_meet : iter 179 8000146 = iter 179 72001313 := by
  decide +kernel
/-- Cell 2 at j = 3472: u = 7 + 3472*8 = 27783, B = 16003090, arrivals 86/170. -/
theorem cell2_arrivals :
    iter 86 16003090 = 1 ∧ iter 170 144027809 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16003090 ↔ P 144027809 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 169, value 2. -/
theorem cell2_meet : iter 169 16003090 = iter 169 144027809 := by
  decide +kernel
/-- Cell 3 at j = 3472: u = 11 + 3472*16 = 55563, B = 32004370, arrivals 117/82. -/
theorem cell3_arrivals :
    iter 117 32004370 = 1 ∧ iter 82 288039329 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32004370 ↔ P 288039329 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 32004370 ≠ iter k 288039329 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3472: u = 19 + 3472*32 = 111123, B = 64006930, arrivals 172/172. -/
theorem cell4_arrivals :
    iter 172 64006930 = 1 ∧ iter 172 576062369 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 64006930 ↔ P 576062369 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 79, value 3863. -/
theorem cell4_meet : iter 79 64006930 = iter 79 576062369 := by
  decide +kernel
/-- Cell 5 at j = 3472: u = 3 + 3472*64 = 222211, B = 127993618, arrivals 173/100. -/
theorem cell5_arrivals :
    iter 173 127993618 = 1 ∧ iter 100 1151942561 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 127993618 ↔ P 1151942561 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 127993618 ≠ iter k 1151942561 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3472: u = 99 + 3472*128 = 444515, B = 256040722, arrivals 174/201. -/
theorem cell6_arrivals :
    iter 174 256040722 = 1 ∧ iter 201 2304366497 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 256040722 ↔ P 2304366497 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 256040722 ≠ iter k 2304366497 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3472: u = 35 + 3472*256 = 888867, B = 511987474, arrivals 186/186. -/
theorem cell7_arrivals :
    iter 186 511987474 = 1 ∧ iter 186 4607887265 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 511987474 ↔ P 4607887265 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 51256559. -/
theorem cell7_meet : iter 16 511987474 = iter 16 4607887265 := by
  decide +kernel
/-- Cell 8 at j = 3472: u = 419 + 3472*512 = 1778083, B = 1024175890, arrivals 176/176. -/
theorem cell8_arrivals :
    iter 176 1024175890 = 1 ∧ iter 176 9217583009 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1024175890 ↔ P 9217583009 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 76899926. -/
theorem cell8_meet : iter 18 1024175890 = iter 18 9217583009 := by
  decide +kernel
/-- Cell 9 at j = 3472: u = 675 + 3472*1024 = 3556003, B = 2048257810, arrivals 139/177. -/
theorem cell9_arrivals :
    iter 139 2048257810 = 1 ∧ iter 177 18434320289 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2048257810 ↔ P 18434320289 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 176, value 2. -/
theorem cell9_meet : iter 176 2048257810 = iter 176 18434320289 := by
  decide +kernel
/-- Cell 10 at j = 3472: u = 163 + 3472*2048 = 7110819, B = 4095831826, arrivals 105/178. -/
theorem cell10_arrivals :
    iter 105 4095831826 = 1 ∧ iter 178 36862486433 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4095831826 ↔ P 36862486433 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4095831826 ≠ iter k 36862486433 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3472: u = 1187 + 3472*4096 = 14222499, B = 8192159506, arrivals 190/263. -/
theorem cell11_arrivals :
    iter 190 8192159506 = 1 ∧ iter 263 73729435553 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8192159506 ↔ P 73729435553 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 8192159506 ≠ iter k 73729435553 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3472: u = 7331 + 3472*8192 = 28449955, B = 16387174162, arrivals 180/180. -/
theorem cell12_arrivals :
    iter 180 16387174162 = 1 ∧ iter 180 147484567457 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16387174162 ↔ P 147484567457 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 44, value 29231552. -/
theorem cell12_meet : iter 44 16387174162 = iter 44 147484567457 := by
  decide +kernel
/-- Cell 13 at j = 3472: u = 3235 + 3472*16384 = 56888483, B = 32767766290, arrivals 92/276. -/
theorem cell13_arrivals :
    iter 92 32767766290 = 1 ∧ iter 276 294909896609 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32767766290 ↔ P 294909896609 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 275, value 2. -/
theorem cell13_meet : iter 275 32767766290 = iter 275 294909896609 := by
  decide +kernel
/-- Cell 14 at j = 3472: u = 11427 + 3472*32768 = 113781923, B = 65538387730, arrivals 177/182. -/
theorem cell14_arrivals :
    iter 177 65538387730 = 1 ∧ iter 182 589845489569 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 65538387730 ↔ P 589845489569 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 65538387730 ≠ iter k 589845489569 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3472: u = 27811 + 3472*131072 = 455109795, B = 262143242002, arrivals 184/127. -/
theorem cell16_arrivals :
    iter 184 262143242002 = 1 ∧ iter 127 2359289178017 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 262143242002 ↔ P 2359289178017 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 262143242002 ≠ iter k 2359289178017 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3472: u = 224419 + 3472*262144 = 910388387, B = 524383710994, arrivals 96/185. -/
theorem cell17_arrivals :
    iter 96 524383710994 = 1 ∧ iter 185 4719453398945 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 524383710994 ↔ P 4719453398945 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 524383710994 ≠ iter k 4719453398945 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3472: u = 93347 + 3472*524288 = 1820421283, B = 1048562659090, arrivals 197/197. -/
theorem cell18_arrivals :
    iter 197 1048562659090 = 1 ∧ iter 197 9437063931809 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1048562659090 ↔ P 9437063931809 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 100, value 65981. -/
theorem cell18_meet : iter 100 1048562659090 = iter 100 9437063931809 := by
  decide +kernel
/-- Cell 28 at j = 3472: u = 409824419 + 3472*452984832 = 1573173161123, B = 906147740806930, arrivals 294/359. -/
theorem cell28_arrivals :
    iter 294 906147740806930 = 1 ∧ iter 359 8155329667262369 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 906147740806930 ↔ P 8155329667262369 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 906147740806930 ≠ iter k 8155329667262369 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 9 opposite-parity cells at j = 3472: [3, 5, 6, 10, 11, 14, 16, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 32004370 ≠ iter k 288039329 ∧
    iter k 127993618 ≠ iter k 1151942561 ∧
    iter k 256040722 ≠ iter k 2304366497 ∧
    iter k 4095831826 ≠ iter k 36862486433 ∧
    iter k 8192159506 ≠ iter k 73729435553 ∧
    iter k 65538387730 ≠ iter k 589845489569 ∧
    iter k 262143242002 ≠ iter k 2359289178017 ∧
    iter k 524383710994 ≠ iter k 4719453398945 ∧
    iter k 906147740806930 ≠ iter k 8155329667262369 :=
  ⟨cell3_never_meet k, cell5_never_meet k, cell6_never_meet k, cell10_never_meet k, cell11_never_meet k, cell14_never_meet k, cell16_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3472
