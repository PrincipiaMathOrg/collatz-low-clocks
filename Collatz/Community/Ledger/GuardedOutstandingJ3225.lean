set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3225.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3225, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3225 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3225.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3225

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










/-- Cell 0 at j = 3225: u = 0 + 3225*2 = 6450, B = 3715282, arrivals 95/95. -/
theorem cell0_arrivals :
    iter 95 3715282 = 1 ∧ iter 95 33437537 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3715282 ↔ P 33437537 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 80, value 38. -/
theorem cell0_meet : iter 80 3715282 = iter 80 33437537 := by
  decide +kernel
/-- Cell 1 at j = 3225: u = 1 + 3225*4 = 12901, B = 7431058, arrivals 58/180. -/
theorem cell1_arrivals :
    iter 58 7431058 = 1 ∧ iter 180 66879521 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7431058 ↔ P 66879521 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 179, value 2. -/
theorem cell1_meet : iter 179 7431058 = iter 179 66879521 := by
  decide +kernel
/-- Cell 2 at j = 3225: u = 7 + 3225*8 = 25807, B = 14864914, arrivals 124/111. -/
theorem cell2_arrivals :
    iter 124 14864914 = 1 ∧ iter 111 133784225 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14864914 ↔ P 133784225 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 14864914 ≠ iter k 133784225 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3225: u = 11 + 3225*16 = 51611, B = 29728018, arrivals 155/155. -/
theorem cell3_arrivals :
    iter 155 29728018 = 1 ∧ iter 155 267552161 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29728018 ↔ P 267552161 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 45, value 6443030. -/
theorem cell3_meet : iter 45 29728018 = iter 45 267552161 := by
  decide +kernel
/-- Cell 4 at j = 3225: u = 19 + 3225*32 = 103219, B = 59454226, arrivals 156/148. -/
theorem cell4_arrivals :
    iter 156 59454226 = 1 ∧ iter 148 535088033 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 59454226 ↔ P 535088033 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 155, value 2. -/
theorem cell4_meet : iter 155 59454226 = iter 155 535088033 := by
  decide +kernel
/-- Cell 5 at j = 3225: u = 3 + 3225*64 = 206403, B = 118888210, arrivals 203/157. -/
theorem cell5_arrivals :
    iter 203 118888210 = 1 ∧ iter 157 1069993889 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 118888210 ↔ P 1069993889 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 202, value 2. -/
theorem cell5_meet : iter 202 118888210 = iter 202 1069993889 := by
  decide +kernel
/-- Cell 6 at j = 3225: u = 99 + 3225*128 = 412899, B = 237829906, arrivals 158/101. -/
theorem cell6_arrivals :
    iter 158 237829906 = 1 ∧ iter 101 2140469153 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 237829906 ↔ P 2140469153 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 237829906 ≠ iter k 2140469153 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3225: u = 35 + 3225*256 = 825635, B = 475565842, arrivals 159/159. -/
theorem cell7_arrivals :
    iter 159 475565842 = 1 ∧ iter 159 4280092577 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 475565842 ↔ P 4280092577 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 71415425. -/
theorem cell7_meet : iter 17 475565842 = iter 17 4280092577 := by
  decide +kernel
/-- Cell 8 at j = 3225: u = 419 + 3225*512 = 1651619, B = 951332626, arrivals 225/130. -/
theorem cell8_arrivals :
    iter 225 951332626 = 1 ∧ iter 130 8561993633 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 951332626 ↔ P 8561993633 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 951332626 ≠ iter k 8561993633 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3225: u = 675 + 3225*1024 = 3303075, B = 1902571282, arrivals 104/104. -/
theorem cell9_arrivals :
    iter 104 1902571282 = 1 ∧ iter 104 17123141537 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1902571282 ↔ P 17123141537 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 55, value 14915. -/
theorem cell9_meet : iter 55 1902571282 = iter 55 17123141537 := by
  decide +kernel
/-- Cell 10 at j = 3225: u = 163 + 3225*2048 = 6604963, B = 3804458770, arrivals 162/189. -/
theorem cell10_arrivals :
    iter 162 3804458770 = 1 ∧ iter 189 34240128929 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3804458770 ↔ P 34240128929 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3804458770 ≠ iter k 34240128929 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3225: u = 1187 + 3225*4096 = 13210787, B = 7609413394, arrivals 190/190. -/
theorem cell11_arrivals :
    iter 190 7609413394 = 1 ∧ iter 190 68484720545 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7609413394 ↔ P 68484720545 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 26, value 180778844. -/
theorem cell11_meet : iter 26 7609413394 = iter 26 68484720545 := by
  decide +kernel
/-- Cell 12 at j = 3225: u = 7331 + 3225*8192 = 26426531, B = 15221681938, arrivals 121/191. -/
theorem cell12_arrivals :
    iter 121 15221681938 = 1 ∧ iter 191 136995137441 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15221681938 ↔ P 136995137441 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 190, value 2. -/
theorem cell12_meet : iter 190 15221681938 = iter 190 136995137441 := by
  decide +kernel
/-- Cell 13 at j = 3225: u = 3235 + 3225*16384 = 52841635, B = 30436781842, arrivals 230/92. -/
theorem cell13_arrivals :
    iter 230 30436781842 = 1 ∧ iter 92 273931036577 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30436781842 ↔ P 273931036577 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 229, value 2. -/
theorem cell13_meet : iter 229 30436781842 = iter 229 273931036577 := by
  decide +kernel
/-- Cell 14 at j = 3225: u = 11427 + 3225*32768 = 105688227, B = 60876418834, arrivals 193/158. -/
theorem cell14_arrivals :
    iter 193 60876418834 = 1 ∧ iter 158 547887769505 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 60876418834 ↔ P 547887769505 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 60876418834 ≠ iter k 547887769505 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3225: u = 27811 + 3225*131072 = 422735011, B = 243495366418, arrivals 160/160. -/
theorem cell16_arrivals :
    iter 160 243495366418 = 1 ∧ iter 160 2191458297761 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 243495366418 ↔ P 2191458297761 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 35, value 305056955. -/
theorem cell16_meet : iter 35 243495366418 = iter 35 2191458297761 := by
  decide +kernel
/-- Cell 17 at j = 3225: u = 224419 + 3225*262144 = 845638819, B = 487087959826, arrivals 161/223. -/
theorem cell17_arrivals :
    iter 161 487087959826 = 1 ∧ iter 223 4383791638433 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 487087959826 ↔ P 4383791638433 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 222, value 2. -/
theorem cell17_meet : iter 222 487087959826 = iter 222 4383791638433 := by
  decide +kernel
/-- Cell 18 at j = 3225: u = 93347 + 3225*524288 = 1690922147, B = 973971156754, arrivals 143/224. -/
theorem cell18_arrivals :
    iter 143 973971156754 = 1 ∧ iter 224 8765740410785 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 973971156754 ↔ P 8765740410785 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 973971156754 ≠ iter k 8765740410785 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3225: u = 409824419 + 3225*452984832 = 1461285907619, B = 841700682788626, arrivals 167/167. -/
theorem cell28_arrivals :
    iter 167 841700682788626 = 1 ∧ iter 167 7575306145097633 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 841700682788626 ↔ P 7575306145097633 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 36, value 175750535261. -/
theorem cell28_meet : iter 36 841700682788626 = iter 36 7575306145097633 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 3225: [2, 6, 8, 10, 14, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 14864914 ≠ iter k 133784225 ∧
    iter k 237829906 ≠ iter k 2140469153 ∧
    iter k 951332626 ≠ iter k 8561993633 ∧
    iter k 3804458770 ≠ iter k 34240128929 ∧
    iter k 60876418834 ≠ iter k 547887769505 ∧
    iter k 973971156754 ≠ iter k 8765740410785 :=
  ⟨cell2_never_meet k, cell6_never_meet k, cell8_never_meet k, cell10_never_meet k, cell14_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3225
