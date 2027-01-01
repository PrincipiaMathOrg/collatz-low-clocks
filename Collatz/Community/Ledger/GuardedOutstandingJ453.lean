set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 453.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 453, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 453 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 453.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ453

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










/-- Cell 0 at j = 453: u = 0 + 453*2 = 906, B = 521938, arrivals 116/127. -/
theorem cell0_arrivals :
    iter 116 521938 = 1 ∧ iter 127 4697441 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 521938 ↔ P 4697441 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 521938 ≠ iter k 4697441 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 453: u = 1 + 453*4 = 1813, B = 1044370, arrivals 74/55. -/
theorem cell1_arrivals :
    iter 74 1044370 = 1 ∧ iter 55 9399329 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1044370 ↔ P 9399329 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 1044370 ≠ iter k 9399329 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 453: u = 7 + 453*8 = 3631, B = 2091538, arrivals 129/91. -/
theorem cell2_arrivals :
    iter 129 2091538 = 1 ∧ iter 91 18823841 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2091538 ↔ P 18823841 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 128, value 2. -/
theorem cell2_meet : iter 128 2091538 = iter 128 18823841 := by
  decide +kernel
/-- Cell 3 at j = 453: u = 11 + 453*16 = 7259, B = 4181266, arrivals 122/149. -/
theorem cell3_arrivals :
    iter 122 4181266 = 1 ∧ iter 149 37631393 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4181266 ↔ P 37631393 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 4181266 ≠ iter k 37631393 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 453: u = 19 + 453*32 = 14515, B = 8360722, arrivals 93/196. -/
theorem cell4_arrivals :
    iter 93 8360722 = 1 ∧ iter 196 75246497 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8360722 ↔ P 75246497 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 8360722 ≠ iter k 75246497 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 453: u = 3 + 453*64 = 28995, B = 16701202, arrivals 140/121. -/
theorem cell5_arrivals :
    iter 140 16701202 = 1 ∧ iter 121 150310817 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16701202 ↔ P 150310817 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 16701202 ≠ iter k 150310817 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 453: u = 99 + 453*128 = 58083, B = 33455890, arrivals 125/125. -/
theorem cell6_arrivals :
    iter 125 33455890 = 1 ∧ iter 125 301103009 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33455890 ↔ P 301103009 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 26, value 2384462. -/
theorem cell6_meet : iter 26 33455890 = iter 26 301103009 := by
  decide +kernel
/-- Cell 7 at j = 453: u = 35 + 453*256 = 116003, B = 66817810, arrivals 153/96. -/
theorem cell7_arrivals :
    iter 153 66817810 = 1 ∧ iter 96 601360289 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 66817810 ↔ P 601360289 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 66817810 ≠ iter k 601360289 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 453: u = 419 + 453*512 = 232355, B = 133836562, arrivals 97/97. -/
theorem cell8_arrivals :
    iter 97 133836562 = 1 ∧ iter 97 1204529057 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 133836562 ↔ P 1204529057 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 82, value 38. -/
theorem cell8_meet : iter 82 133836562 = iter 82 1204529057 := by
  decide +kernel
/-- Cell 9 at j = 453: u = 675 + 453*1024 = 464547, B = 267579154, arrivals 136/136. -/
theorem cell9_arrivals :
    iter 136 267579154 = 1 ∧ iter 136 2408212385 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 267579154 ↔ P 2408212385 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 31, value 5363678. -/
theorem cell9_meet : iter 31 267579154 = iter 31 2408212385 := by
  decide +kernel
/-- Cell 10 at j = 453: u = 163 + 453*2048 = 927907, B = 534474514, arrivals 164/126. -/
theorem cell10_arrivals :
    iter 164 534474514 = 1 ∧ iter 126 4810270625 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 534474514 ↔ P 4810270625 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 163, value 2. -/
theorem cell10_meet : iter 163 534474514 = iter 163 4810270625 := by
  decide +kernel
/-- Cell 11 at j = 453: u = 1187 + 453*4096 = 1856675, B = 1069444882, arrivals 157/157. -/
theorem cell11_arrivals :
    iter 157 1069444882 = 1 ∧ iter 157 9625003937 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1069444882 ↔ P 9625003937 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 37, value 9043832. -/
theorem cell11_meet : iter 37 1069444882 = iter 37 9625003937 := by
  decide +kernel
/-- Cell 12 at j = 453: u = 7331 + 453*8192 = 3718307, B = 2141744914, arrivals 185/269. -/
theorem cell12_arrivals :
    iter 185 2141744914 = 1 ∧ iter 269 19275704225 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2141744914 ↔ P 19275704225 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 268, value 2. -/
theorem cell12_meet : iter 268 2141744914 = iter 268 19275704225 := by
  decide +kernel
/-- Cell 13 at j = 453: u = 3235 + 453*16384 = 7425187, B = 4276907794, arrivals 132/132. -/
theorem cell13_arrivals :
    iter 132 4276907794 = 1 ∧ iter 132 38492170145 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4276907794 ↔ P 38492170145 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 89, value 6806. -/
theorem cell13_meet : iter 89 4276907794 = iter 89 38492170145 := by
  decide +kernel
/-- Cell 14 at j = 453: u = 11427 + 453*32768 = 14855331, B = 8556670738, arrivals 160/160. -/
theorem cell14_arrivals :
    iter 160 8556670738 = 1 ∧ iter 160 77010036641 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8556670738 ↔ P 77010036641 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 39, value 162810101. -/
theorem cell14_meet : iter 39 8556670738 = iter 39 77010036641 := by
  decide +kernel
/-- Cell 16 at j = 453: u = 27811 + 453*131072 = 59403427, B = 34216374034, arrivals 135/135. -/
theorem cell16_arrivals :
    iter 135 34216374034 = 1 ∧ iter 135 307947366305 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34216374034 ↔ P 307947366305 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 58, value 73325189. -/
theorem cell16_meet : iter 58 34216374034 = iter 58 307947366305 := by
  decide +kernel
/-- Cell 17 at j = 453: u = 224419 + 453*262144 = 118975651, B = 68529975058, arrivals 106/106. -/
theorem cell17_arrivals :
    iter 106 68529975058 = 1 ∧ iter 106 616769775521 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 68529975058 ↔ P 616769775521 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 91, value 38. -/
theorem cell17_meet : iter 91 68529975058 = iter 91 616769775521 := by
  decide +kernel
/-- Cell 18 at j = 453: u = 93347 + 453*524288 = 237595811, B = 136855187218, arrivals 202/153. -/
theorem cell18_arrivals :
    iter 202 136855187218 = 1 ∧ iter 153 1231696684961 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 136855187218 ↔ P 1231696684961 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 136855187218 ≠ iter k 1231696684961 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 453: u = 409824419 + 453*452984832 = 205611953315, B = 118432485109522, arrivals 215/223. -/
theorem cell28_arrivals :
    iter 215 118432485109522 = 1 ∧ iter 223 1065892365985697 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 118432485109522 ↔ P 1065892365985697 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 222, value 2. -/
theorem cell28_meet : iter 222 118432485109522 = iter 222 1065892365985697 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 453: [0, 1, 3, 4, 5, 7, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 521938 ≠ iter k 4697441 ∧
    iter k 1044370 ≠ iter k 9399329 ∧
    iter k 4181266 ≠ iter k 37631393 ∧
    iter k 8360722 ≠ iter k 75246497 ∧
    iter k 16701202 ≠ iter k 150310817 ∧
    iter k 66817810 ≠ iter k 601360289 ∧
    iter k 136855187218 ≠ iter k 1231696684961 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell7_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ453
