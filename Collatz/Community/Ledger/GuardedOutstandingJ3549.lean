set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3549.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3549, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3549 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3549.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3549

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










/-- Cell 0 at j = 3549: u = 0 + 3549*2 = 7098, B = 4088530, arrivals 130/157. -/
theorem cell0_arrivals :
    iter 130 4088530 = 1 ∧ iter 157 36796769 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4088530 ↔ P 36796769 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4088530 ≠ iter k 36796769 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3549: u = 1 + 3549*4 = 14197, B = 8177554, arrivals 112/150. -/
theorem cell1_arrivals :
    iter 112 8177554 = 1 ∧ iter 150 73597985 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8177554 ↔ P 73597985 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 149, value 2. -/
theorem cell1_meet : iter 149 8177554 = iter 149 73597985 := by
  decide +kernel
/-- Cell 2 at j = 3549: u = 7 + 3549*8 = 28399, B = 16357906, arrivals 151/105. -/
theorem cell2_arrivals :
    iter 151 16357906 = 1 ∧ iter 105 147221153 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16357906 ↔ P 147221153 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 150, value 2. -/
theorem cell2_meet : iter 150 16357906 = iter 150 147221153 := by
  decide +kernel
/-- Cell 3 at j = 3549: u = 11 + 3549*16 = 56795, B = 32714002, arrivals 68/95. -/
theorem cell3_arrivals :
    iter 68 32714002 = 1 ∧ iter 95 294426017 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32714002 ↔ P 294426017 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 32714002 ≠ iter k 294426017 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3549: u = 19 + 3549*32 = 113587, B = 65426194, arrivals 153/153. -/
theorem cell4_arrivals :
    iter 153 65426194 = 1 ∧ iter 153 588835745 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 65426194 ↔ P 588835745 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 33, value 2950832. -/
theorem cell4_meet : iter 33 65426194 = iter 33 588835745 := by
  decide +kernel
/-- Cell 5 at j = 3549: u = 3 + 3549*64 = 227139, B = 130832146, arrivals 200/130. -/
theorem cell5_arrivals :
    iter 200 130832146 = 1 ∧ iter 130 1177489313 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 130832146 ↔ P 1177489313 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 199, value 2. -/
theorem cell5_meet : iter 199 130832146 = iter 199 1177489313 := by
  decide +kernel
/-- Cell 6 at j = 3549: u = 99 + 3549*128 = 454371, B = 261717778, arrivals 98/98. -/
theorem cell6_arrivals :
    iter 98 261717778 = 1 ∧ iter 98 2355460001 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 261717778 ↔ P 2355460001 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 54, value 332363. -/
theorem cell6_meet : iter 54 261717778 = iter 54 2355460001 := by
  decide +kernel
/-- Cell 7 at j = 3549: u = 35 + 3549*256 = 908579, B = 523341586, arrivals 110/202. -/
theorem cell7_arrivals :
    iter 110 523341586 = 1 ∧ iter 202 4710074273 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 523341586 ↔ P 4710074273 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 201, value 2. -/
theorem cell7_meet : iter 201 523341586 = iter 201 4710074273 := by
  decide +kernel
/-- Cell 8 at j = 3549: u = 419 + 3549*512 = 1817507, B = 1046884114, arrivals 222/222. -/
theorem cell8_arrivals :
    iter 222 1046884114 = 1 ∧ iter 222 9421957025 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1046884114 ↔ P 9421957025 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 34, value 212473064. -/
theorem cell8_meet : iter 34 1046884114 = iter 34 9421957025 := by
  decide +kernel
/-- Cell 9 at j = 3549: u = 675 + 3549*1024 = 3634851, B = 2093674258, arrivals 223/101. -/
theorem cell9_arrivals :
    iter 223 2093674258 = 1 ∧ iter 101 18843068321 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2093674258 ↔ P 18843068321 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 222, value 2. -/
theorem cell9_meet : iter 222 2093674258 = iter 222 18843068321 := by
  decide +kernel
/-- Cell 10 at j = 3549: u = 163 + 3549*2048 = 7268515, B = 4186664722, arrivals 205/205. -/
theorem cell10_arrivals :
    iter 205 4186664722 = 1 ∧ iter 205 37679982497 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4186664722 ↔ P 37679982497 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 71, value 88715. -/
theorem cell10_meet : iter 71 4186664722 = iter 71 37679982497 := by
  decide +kernel
/-- Cell 11 at j = 3549: u = 1187 + 3549*4096 = 14537891, B = 8373825298, arrivals 160/103. -/
theorem cell11_arrivals :
    iter 160 8373825298 = 1 ∧ iter 103 75364427681 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8373825298 ↔ P 75364427681 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 8373825298 ≠ iter k 75364427681 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3549: u = 7331 + 3549*8192 = 29080739, B = 16750505746, arrivals 264/115. -/
theorem cell12_arrivals :
    iter 264 16750505746 = 1 ∧ iter 115 150754551713 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16750505746 ↔ P 150754551713 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 16750505746 ≠ iter k 150754551713 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3549: u = 3235 + 3549*16384 = 58150051, B = 33494429458, arrivals 162/116. -/
theorem cell13_arrivals :
    iter 162 33494429458 = 1 ∧ iter 116 301449865121 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33494429458 ↔ P 301449865121 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 161, value 2. -/
theorem cell13_meet : iter 161 33494429458 = iter 161 301449865121 := by
  decide +kernel
/-- Cell 14 at j = 3549: u = 11427 + 3549*32768 = 116305059, B = 66991714066, arrivals 163/155. -/
theorem cell14_arrivals :
    iter 163 66991714066 = 1 ∧ iter 155 602925426593 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 66991714066 ↔ P 602925426593 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 162, value 2. -/
theorem cell14_meet : iter 162 66991714066 = iter 162 602925426593 := by
  decide +kernel
/-- Cell 16 at j = 3549: u = 27811 + 3549*131072 = 465202339, B = 267956547346, arrivals 165/141. -/
theorem cell16_arrivals :
    iter 165 267956547346 = 1 ∧ iter 141 2411608926113 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 267956547346 ↔ P 2411608926113 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 164, value 2. -/
theorem cell16_meet : iter 164 267956547346 = iter 164 2411608926113 := by
  decide +kernel
/-- Cell 17 at j = 3549: u = 224419 + 3549*262144 = 930573475, B = 536010321682, arrivals 147/142. -/
theorem cell17_arrivals :
    iter 147 536010321682 = 1 ∧ iter 142 4824092895137 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 536010321682 ↔ P 4824092895137 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 536010321682 ≠ iter k 4824092895137 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3549: u = 93347 + 3549*524288 = 1860791459, B = 1071815880466, arrivals 121/205. -/
theorem cell18_arrivals :
    iter 121 1071815880466 = 1 ∧ iter 205 9646342924193 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1071815880466 ↔ P 9646342924193 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 204, value 2. -/
theorem cell18_meet : iter 204 1071815880466 = iter 204 9646342924193 := by
  decide +kernel
/-- Cell 28 at j = 3549: u = 409824419 + 3549*452984832 = 1608052993187, B = 926238524075794, arrivals 172/172. -/
theorem cell28_arrivals :
    iter 172 926238524075794 = 1 ∧ iter 172 8336146716682145 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 926238524075794 ↔ P 8336146716682145 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 74, value 30287405. -/
theorem cell28_meet : iter 74 926238524075794 = iter 74 8336146716682145 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 3549: [0, 3, 11, 12, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4088530 ≠ iter k 36796769 ∧
    iter k 32714002 ≠ iter k 294426017 ∧
    iter k 8373825298 ≠ iter k 75364427681 ∧
    iter k 16750505746 ≠ iter k 150754551713 ∧
    iter k 536010321682 ≠ iter k 4824092895137 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell11_never_meet k, cell12_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ3549
