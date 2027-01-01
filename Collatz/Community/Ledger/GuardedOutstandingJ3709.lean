set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3709.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3709, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3709 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3709.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3709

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










/-- Cell 0 at j = 3709: u = 0 + 3709*2 = 7418, B = 4272850, arrivals 54/73. -/
theorem cell0_arrivals :
    iter 54 4272850 = 1 ∧ iter 73 38455649 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4272850 ↔ P 38455649 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4272850 ≠ iter k 38455649 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3709: u = 1 + 3709*4 = 14837, B = 8546194, arrivals 112/120. -/
theorem cell1_arrivals :
    iter 112 8546194 = 1 ∧ iter 120 76915745 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8546194 ↔ P 76915745 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 119, value 2. -/
theorem cell1_meet : iter 119 8546194 = iter 119 76915745 := by
  decide +kernel
/-- Cell 2 at j = 3709: u = 7 + 3709*8 = 29679, B = 17095186, arrivals 186/124. -/
theorem cell2_arrivals :
    iter 186 17095186 = 1 ∧ iter 124 153856673 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17095186 ↔ P 153856673 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 185, value 2. -/
theorem cell2_meet : iter 185 17095186 = iter 185 153856673 := by
  decide +kernel
/-- Cell 3 at j = 3709: u = 11 + 3709*16 = 59355, B = 34188562, arrivals 133/95. -/
theorem cell3_arrivals :
    iter 133 34188562 = 1 ∧ iter 95 307697057 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34188562 ↔ P 307697057 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 132, value 2. -/
theorem cell3_meet : iter 132 34188562 = iter 132 307697057 := by
  decide +kernel
/-- Cell 4 at j = 3709: u = 19 + 3709*32 = 118707, B = 68375314, arrivals 126/142. -/
theorem cell4_arrivals :
    iter 126 68375314 = 1 ∧ iter 142 615377825 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 68375314 ↔ P 615377825 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 141, value 2. -/
theorem cell4_meet : iter 141 68375314 = iter 141 615377825 := by
  decide +kernel
/-- Cell 5 at j = 3709: u = 3 + 3709*64 = 237379, B = 136730386, arrivals 157/257. -/
theorem cell5_arrivals :
    iter 157 136730386 = 1 ∧ iter 257 1230573473 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 136730386 ↔ P 1230573473 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 256, value 2. -/
theorem cell5_meet : iter 256 136730386 = iter 256 1230573473 := by
  decide +kernel
/-- Cell 6 at j = 3709: u = 99 + 3709*128 = 474851, B = 273514258, arrivals 128/98. -/
theorem cell6_arrivals :
    iter 128 273514258 = 1 ∧ iter 98 2461628321 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 273514258 ↔ P 2461628321 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 127, value 2. -/
theorem cell6_meet : iter 127 273514258 = iter 127 2461628321 := by
  decide +kernel
/-- Cell 7 at j = 3709: u = 35 + 3709*256 = 949539, B = 546934546, arrivals 110/137. -/
theorem cell7_arrivals :
    iter 110 546934546 = 1 ∧ iter 137 4922410913 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 546934546 ↔ P 4922410913 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 546934546 ≠ iter k 4922410913 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 3709: u = 419 + 3709*512 = 1899427, B = 1094070034, arrivals 184/184. -/
theorem cell8_arrivals :
    iter 184 1094070034 = 1 ∧ iter 184 9846630305 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1094070034 ↔ P 9846630305 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 27, value 12996056. -/
theorem cell8_meet : iter 27 1094070034 = iter 27 9846630305 := by
  decide +kernel
/-- Cell 9 at j = 3709: u = 675 + 3709*1024 = 3798691, B = 2188046098, arrivals 93/131. -/
theorem cell9_arrivals :
    iter 93 2188046098 = 1 ∧ iter 131 19692414881 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2188046098 ↔ P 19692414881 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 130, value 2. -/
theorem cell9_meet : iter 130 2188046098 = iter 130 19692414881 := by
  decide +kernel
/-- Cell 10 at j = 3709: u = 163 + 3709*2048 = 7596195, B = 4375408402, arrivals 178/113. -/
theorem cell10_arrivals :
    iter 178 4375408402 = 1 ∧ iter 113 39378675617 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4375408402 ↔ P 39378675617 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4375408402 ≠ iter k 39378675617 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3709: u = 1187 + 3709*4096 = 15193251, B = 8751312658, arrivals 130/168. -/
theorem cell11_arrivals :
    iter 130 8751312658 = 1 ∧ iter 168 78761813921 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8751312658 ↔ P 78761813921 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 167, value 2. -/
theorem cell11_meet : iter 167 8751312658 = iter 167 78761813921 := by
  decide +kernel
/-- Cell 12 at j = 3709: u = 7331 + 3709*8192 = 30391459, B = 17505480466, arrivals 196/188. -/
theorem cell12_arrivals :
    iter 196 17505480466 = 1 ∧ iter 188 157549324193 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17505480466 ↔ P 157549324193 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 195, value 2. -/
theorem cell12_meet : iter 195 17505480466 = iter 195 157549324193 := by
  decide +kernel
/-- Cell 13 at j = 3709: u = 3235 + 3709*16384 = 60771491, B = 35004378898, arrivals 143/227. -/
theorem cell13_arrivals :
    iter 143 35004378898 = 1 ∧ iter 227 315039410081 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35004378898 ↔ P 315039410081 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 226, value 2. -/
theorem cell13_meet : iter 226 35004378898 = iter 226 315039410081 := by
  decide +kernel
/-- Cell 14 at j = 3709: u = 11427 + 3709*32768 = 121547939, B = 70011612946, arrivals 209/144. -/
theorem cell14_arrivals :
    iter 209 70011612946 = 1 ∧ iter 144 630104516513 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 70011612946 ↔ P 630104516513 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 70011612946 ≠ iter k 630104516513 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3709: u = 27811 + 3709*131072 = 486173859, B = 280036142866, arrivals 146/119. -/
theorem cell16_arrivals :
    iter 146 280036142866 = 1 ∧ iter 119 2520325285793 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 280036142866 ↔ P 2520325285793 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 280036142866 ≠ iter k 2520325285793 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3709: u = 224419 + 3709*262144 = 972516515, B = 560169512722, arrivals 109/169. -/
theorem cell17_arrivals :
    iter 109 560169512722 = 1 ∧ iter 169 5041525614497 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 560169512722 ↔ P 5041525614497 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 168, value 2. -/
theorem cell17_meet : iter 168 560169512722 = iter 168 5041525614497 := by
  decide +kernel
/-- Cell 18 at j = 3709: u = 93347 + 3709*524288 = 1944677539, B = 1120134262546, arrivals 148/297. -/
theorem cell18_arrivals :
    iter 148 1120134262546 = 1 ∧ iter 297 10081208362913 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1120134262546 ↔ P 10081208362913 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1120134262546 ≠ iter k 10081208362913 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3709: u = 409824419 + 3709*452984832 = 1680530566307, B = 967985606192914, arrivals 210/175. -/
theorem cell28_arrivals :
    iter 210 967985606192914 = 1 ∧ iter 175 8711870455736225 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 967985606192914 ↔ P 8711870455736225 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 967985606192914 ≠ iter k 8711870455736225 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 3709: [0, 7, 10, 14, 16, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4272850 ≠ iter k 38455649 ∧
    iter k 546934546 ≠ iter k 4922410913 ∧
    iter k 4375408402 ≠ iter k 39378675617 ∧
    iter k 70011612946 ≠ iter k 630104516513 ∧
    iter k 280036142866 ≠ iter k 2520325285793 ∧
    iter k 1120134262546 ≠ iter k 10081208362913 ∧
    iter k 967985606192914 ≠ iter k 8711870455736225 :=
  ⟨cell0_never_meet k, cell7_never_meet k, cell10_never_meet k, cell14_never_meet k, cell16_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3709
