set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2801.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2801, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2801 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2801.  For the 3 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2801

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










/-- Cell 0 at j = 2801: u = 0 + 2801*2 = 5602, B = 3226834, arrivals 155/117. -/
theorem cell0_arrivals :
    iter 155 3226834 = 1 ∧ iter 117 29041505 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3226834 ↔ P 29041505 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 154, value 2. -/
theorem cell0_meet : iter 154 3226834 = iter 154 29041505 := by
  decide +kernel
/-- Cell 1 at j = 2801: u = 1 + 2801*4 = 11205, B = 6454162, arrivals 129/156. -/
theorem cell1_arrivals :
    iter 129 6454162 = 1 ∧ iter 156 58087457 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6454162 ↔ P 58087457 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 6454162 ≠ iter k 58087457 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2801: u = 7 + 2801*8 = 22415, B = 12911122, arrivals 57/119. -/
theorem cell2_arrivals :
    iter 57 12911122 = 1 ∧ iter 119 116200097 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12911122 ↔ P 116200097 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 118, value 2. -/
theorem cell2_meet : iter 118 12911122 = iter 118 116200097 := by
  decide +kernel
/-- Cell 3 at j = 2801: u = 11 + 2801*16 = 44827, B = 25820434, arrivals 120/120. -/
theorem cell3_arrivals :
    iter 120 25820434 = 1 ∧ iter 120 232383905 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25820434 ↔ P 232383905 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 93, value 209. -/
theorem cell3_meet : iter 93 25820434 = iter 93 232383905 := by
  decide +kernel
/-- Cell 4 at j = 2801: u = 19 + 2801*32 = 89651, B = 51639058, arrivals 121/159. -/
theorem cell4_arrivals :
    iter 121 51639058 = 1 ∧ iter 159 464751521 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 51639058 ↔ P 464751521 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 158, value 2. -/
theorem cell4_meet : iter 158 51639058 = iter 158 464751521 := by
  decide +kernel
/-- Cell 5 at j = 2801: u = 3 + 2801*64 = 179267, B = 103257874, arrivals 84/122. -/
theorem cell5_arrivals :
    iter 84 103257874 = 1 ∧ iter 122 929320865 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 103257874 ↔ P 929320865 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 121, value 2. -/
theorem cell5_meet : iter 121 103257874 = iter 121 929320865 := by
  decide +kernel
/-- Cell 6 at j = 2801: u = 99 + 2801*128 = 358627, B = 206569234, arrivals 58/245. -/
theorem cell6_arrivals :
    iter 58 206569234 = 1 ∧ iter 245 1859123105 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 206569234 ↔ P 1859123105 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 206569234 ≠ iter k 1859123105 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2801: u = 35 + 2801*256 = 717091, B = 413044498, arrivals 135/135. -/
theorem cell7_arrivals :
    iter 135 413044498 = 1 ∧ iter 135 3717400481 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 413044498 ↔ P 3717400481 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 62026634. -/
theorem cell7_meet : iter 17 413044498 = iter 17 3717400481 := by
  decide +kernel
/-- Cell 8 at j = 2801: u = 419 + 2801*512 = 1434531, B = 826289938, arrivals 171/171. -/
theorem cell8_arrivals :
    iter 171 826289938 = 1 ∧ iter 171 7436609441 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 826289938 ↔ P 7436609441 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 21, value 69796937. -/
theorem cell8_meet : iter 21 826289938 = iter 21 7436609441 := by
  decide +kernel
/-- Cell 9 at j = 2801: u = 675 + 2801*1024 = 2868899, B = 1652485906, arrivals 126/126. -/
theorem cell9_arrivals :
    iter 126 1652485906 = 1 ∧ iter 126 14872373153 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1652485906 ↔ P 14872373153 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 22, value 69792968. -/
theorem cell9_meet : iter 22 1652485906 = iter 22 14872373153 := by
  decide +kernel
/-- Cell 10 at j = 2801: u = 163 + 2801*2048 = 5736611, B = 3304288018, arrivals 100/176. -/
theorem cell10_arrivals :
    iter 100 3304288018 = 1 ∧ iter 176 29738592161 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3304288018 ↔ P 29738592161 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 175, value 2. -/
theorem cell10_meet : iter 175 3304288018 = iter 175 29738592161 := by
  decide +kernel
/-- Cell 11 at j = 2801: u = 1187 + 2801*4096 = 11474083, B = 6609071890, arrivals 204/204. -/
theorem cell11_arrivals :
    iter 204 6609071890 = 1 ∧ iter 204 59481647009 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6609071890 ↔ P 59481647009 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 33, value 33120029. -/
theorem cell11_meet : iter 33 6609071890 = iter 33 59481647009 := by
  decide +kernel
/-- Cell 12 at j = 2801: u = 7331 + 2801*8192 = 22953123, B = 13220998930, arrivals 67/148. -/
theorem cell12_arrivals :
    iter 67 13220998930 = 1 ∧ iter 148 118988990369 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13220998930 ↔ P 118988990369 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 13220998930 ≠ iter k 118988990369 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2801: u = 3235 + 2801*16384 = 45894819, B = 26435415826, arrivals 179/95. -/
theorem cell13_arrivals :
    iter 179 26435415826 = 1 ∧ iter 95 237918742433 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26435415826 ↔ P 237918742433 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 178, value 2. -/
theorem cell13_meet : iter 178 26435415826 = iter 178 237918742433 := by
  decide +kernel
/-- Cell 14 at j = 2801: u = 11427 + 2801*32768 = 91794595, B = 52873686802, arrivals 150/150. -/
theorem cell14_arrivals :
    iter 150 52873686802 = 1 ∧ iter 150 475863181217 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 52873686802 ↔ P 475863181217 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 121, value 2531. -/
theorem cell14_meet : iter 121 52873686802 = iter 121 475863181217 := by
  decide +kernel
/-- Cell 16 at j = 2801: u = 27811 + 2801*131072 = 367160483, B = 211484438290, arrivals 133/209. -/
theorem cell16_arrivals :
    iter 133 211484438290 = 1 ∧ iter 209 1903359944609 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 211484438290 ↔ P 1903359944609 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 208, value 2. -/
theorem cell16_meet : iter 208 211484438290 = iter 208 1903359944609 := by
  decide +kernel
/-- Cell 17 at j = 2801: u = 224419 + 2801*262144 = 734489763, B = 423066103570, arrivals 134/134. -/
theorem cell17_arrivals :
    iter 134 423066103570 = 1 ∧ iter 134 3807594932129 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 423066103570 ↔ P 3807594932129 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 51, value 5895848. -/
theorem cell17_meet : iter 51 423066103570 = iter 51 3807594932129 := by
  decide +kernel
/-- Cell 18 at j = 2801: u = 93347 + 2801*524288 = 1468624035, B = 845927444242, arrivals 173/173. -/
theorem cell18_arrivals :
    iter 173 845927444242 = 1 ∧ iter 173 7613346998177 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 845927444242 ↔ P 7613346998177 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 81, value 4253573. -/
theorem cell18_meet : iter 81 845927444242 = iter 81 7613346998177 := by
  decide +kernel
/-- Cell 28 at j = 2801: u = 409824419 + 2801*452984832 = 1269220338851, B = 731070915178258, arrivals 189/159. -/
theorem cell28_arrivals :
    iter 189 731070915178258 = 1 ∧ iter 159 6579638236604321 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 731070915178258 ↔ P 6579638236604321 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 188, value 2. -/
theorem cell28_meet : iter 188 731070915178258 = iter 188 6579638236604321 := by
  decide +kernel
/-- The 3 opposite-parity cells at j = 2801: [1, 6, 12]. -/
theorem never_meet_cells (k : Nat) :
    iter k 6454162 ≠ iter k 58087457 ∧
    iter k 206569234 ≠ iter k 1859123105 ∧
    iter k 13220998930 ≠ iter k 118988990369 :=
  ⟨cell1_never_meet k, cell6_never_meet k, cell12_never_meet k⟩

end GuardedOutstandingJ2801
