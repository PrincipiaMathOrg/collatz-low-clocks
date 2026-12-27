set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3473.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3473, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3473 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3473.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3473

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










/-- Cell 0 at j = 3473: u = 0 + 3473*2 = 6946, B = 4000978, arrivals 95/114. -/
theorem cell0_arrivals :
    iter 95 4000978 = 1 ∧ iter 114 36008801 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4000978 ↔ P 36008801 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4000978 ≠ iter k 36008801 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3473: u = 1 + 3473*4 = 13893, B = 8002450, arrivals 96/264. -/
theorem cell1_arrivals :
    iter 96 8002450 = 1 ∧ iter 264 72022049 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8002450 ↔ P 72022049 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 263, value 2. -/
theorem cell1_meet : iter 263 8002450 = iter 263 72022049 := by
  decide +kernel
/-- Cell 2 at j = 3473: u = 7 + 3473*8 = 27791, B = 16007698, arrivals 67/97. -/
theorem cell2_arrivals :
    iter 67 16007698 = 1 ∧ iter 97 144069281 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16007698 ↔ P 144069281 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 96, value 2. -/
theorem cell2_meet : iter 96 16007698 = iter 96 144069281 := by
  decide +kernel
/-- Cell 3 at j = 3473: u = 11 + 3473*16 = 55579, B = 32013586, arrivals 209/136. -/
theorem cell3_arrivals :
    iter 209 32013586 = 1 ∧ iter 136 288122273 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32013586 ↔ P 288122273 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 32013586 ≠ iter k 288122273 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3473: u = 19 + 3473*32 = 111155, B = 64025362, arrivals 137/210. -/
theorem cell4_arrivals :
    iter 137 64025362 = 1 ∧ iter 210 576228257 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 64025362 ↔ P 576228257 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 64025362 ≠ iter k 576228257 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3473: u = 3 + 3473*64 = 222275, B = 128030482, arrivals 89/89. -/
theorem cell5_arrivals :
    iter 89 128030482 = 1 ∧ iter 89 1152274337 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 128030482 ↔ P 1152274337 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 65, value 2144. -/
theorem cell5_meet : iter 65 128030482 = iter 65 1152274337 := by
  decide +kernel
/-- Cell 6 at j = 3473: u = 99 + 3473*128 = 444643, B = 256114450, arrivals 85/85. -/
theorem cell6_arrivals :
    iter 85 256114450 = 1 ∧ iter 85 2305030049 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 256114450 ↔ P 2305030049 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 21, value 21634058. -/
theorem cell6_meet : iter 21 256114450 = iter 21 2305030049 := by
  decide +kernel
/-- Cell 7 at j = 3473: u = 35 + 3473*256 = 889123, B = 512134930, arrivals 202/202. -/
theorem cell7_arrivals :
    iter 202 512134930 = 1 ∧ iter 202 4609214369 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 512134930 ↔ P 4609214369 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 76906982. -/
theorem cell7_meet : iter 17 512134930 = iter 17 4609214369 := by
  decide +kernel
/-- Cell 8 at j = 3473: u = 419 + 3473*512 = 1778595, B = 1024470802, arrivals 141/92. -/
theorem cell8_arrivals :
    iter 141 1024470802 = 1 ∧ iter 92 9220237217 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1024470802 ↔ P 9220237217 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 1024470802 ≠ iter k 9220237217 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3473: u = 675 + 3473*1024 = 3557027, B = 2048847634, arrivals 142/142. -/
theorem cell9_arrivals :
    iter 142 2048847634 = 1 ∧ iter 142 18439628705 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2048847634 ↔ P 18439628705 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 72, value 586082. -/
theorem cell9_meet : iter 72 2048847634 = iter 72 18439628705 := by
  decide +kernel
/-- Cell 10 at j = 3473: u = 163 + 3473*2048 = 7112867, B = 4097011474, arrivals 89/124. -/
theorem cell10_arrivals :
    iter 89 4097011474 = 1 ∧ iter 124 36873103265 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4097011474 ↔ P 36873103265 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4097011474 ≠ iter k 36873103265 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3473: u = 1187 + 3473*4096 = 14226595, B = 8194518802, arrivals 125/190. -/
theorem cell11_arrivals :
    iter 125 8194518802 = 1 ∧ iter 190 73750669217 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8194518802 ↔ P 73750669217 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 8194518802 ≠ iter k 73750669217 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3473: u = 7331 + 3473*8192 = 28458147, B = 16391892754, arrivals 115/283. -/
theorem cell12_arrivals :
    iter 115 16391892754 = 1 ∧ iter 283 147527034785 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16391892754 ↔ P 147527034785 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 282, value 2. -/
theorem cell12_meet : iter 282 16391892754 = iter 282 147527034785 := by
  decide +kernel
/-- Cell 13 at j = 3473: u = 3235 + 3473*16384 = 56904867, B = 32777203474, arrivals 176/176. -/
theorem cell13_arrivals :
    iter 176 32777203474 = 1 ∧ iter 176 294994831265 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32777203474 ↔ P 294994831265 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 67, value 11112356. -/
theorem cell13_meet : iter 67 32777203474 = iter 67 294994831265 := by
  decide +kernel
/-- Cell 14 at j = 3473: u = 11427 + 3473*32768 = 113814691, B = 65557262098, arrivals 182/193. -/
theorem cell14_arrivals :
    iter 182 65557262098 = 1 ∧ iter 193 590015358881 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 65557262098 ↔ P 590015358881 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 65557262098 ≠ iter k 590015358881 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3473: u = 27811 + 3473*131072 = 455240867, B = 262218739474, arrivals 179/146. -/
theorem cell16_arrivals :
    iter 179 262218739474 = 1 ∧ iter 146 2359968655265 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 262218739474 ↔ P 2359968655265 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 262218739474 ≠ iter k 2359968655265 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3473: u = 224419 + 3473*262144 = 910650531, B = 524534705938, arrivals 180/180. -/
theorem cell17_arrivals :
    iter 180 524534705938 = 1 ∧ iter 180 4720812353441 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 524534705938 ↔ P 4720812353441 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 167, value 2720. -/
theorem cell17_meet : iter 167 524534705938 = iter 167 4720812353441 := by
  decide +kernel
/-- Cell 18 at j = 3473: u = 93347 + 3473*524288 = 1820945571, B = 1048864648978, arrivals 159/132. -/
theorem cell18_arrivals :
    iter 159 1048864648978 = 1 ∧ iter 132 9439781840801 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1048864648978 ↔ P 9439781840801 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1048864648978 ≠ iter k 9439781840801 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3473: u = 409824419 + 3473*452984832 = 1573626145955, B = 906408660070162, arrivals 202/202. -/
theorem cell28_arrivals :
    iter 202 906408660070162 = 1 ∧ iter 202 8157677940631457 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 906408660070162 ↔ P 8157677940631457 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 55, value 2368444124. -/
theorem cell28_meet : iter 55 906408660070162 = iter 55 8157677940631457 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 3473: [0, 3, 4, 8, 10, 11, 14, 16, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4000978 ≠ iter k 36008801 ∧
    iter k 32013586 ≠ iter k 288122273 ∧
    iter k 64025362 ≠ iter k 576228257 ∧
    iter k 1024470802 ≠ iter k 9220237217 ∧
    iter k 4097011474 ≠ iter k 36873103265 ∧
    iter k 8194518802 ≠ iter k 73750669217 ∧
    iter k 65557262098 ≠ iter k 590015358881 ∧
    iter k 262218739474 ≠ iter k 2359968655265 ∧
    iter k 1048864648978 ≠ iter k 9439781840801 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell4_never_meet k, cell8_never_meet k, cell10_never_meet k, cell11_never_meet k, cell14_never_meet k, cell16_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3473
