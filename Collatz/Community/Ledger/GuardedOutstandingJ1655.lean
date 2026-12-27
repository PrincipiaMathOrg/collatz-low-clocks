set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1655.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1655, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1655 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1655.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1655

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










/-- Cell 0 at j = 1655: u = 0 + 1655*2 = 3310, B = 1906642, arrivals 159/83. -/
theorem cell0_arrivals :
    iter 159 1906642 = 1 ∧ iter 83 17159777 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1906642 ↔ P 17159777 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 158, value 2. -/
theorem cell0_meet : iter 158 1906642 = iter 158 17159777 := by
  decide +kernel
/-- Cell 1 at j = 1655: u = 1 + 1655*4 = 6621, B = 3813778, arrivals 160/141. -/
theorem cell1_arrivals :
    iter 160 3813778 = 1 ∧ iter 141 34324001 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3813778 ↔ P 34324001 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 3813778 ≠ iter k 34324001 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1655: u = 7 + 1655*8 = 13247, B = 7630354, arrivals 88/88. -/
theorem cell2_arrivals :
    iter 88 7630354 = 1 ∧ iter 88 68673185 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7630354 ↔ P 68673185 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 59, value 911. -/
theorem cell2_meet : iter 59 7630354 = iter 59 68673185 := by
  decide +kernel
/-- Cell 3 at j = 1655: u = 11 + 1655*16 = 26491, B = 15258898, arrivals 89/124. -/
theorem cell3_arrivals :
    iter 89 15258898 = 1 ∧ iter 124 137330081 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15258898 ↔ P 137330081 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 15258898 ≠ iter k 137330081 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1655: u = 19 + 1655*32 = 52979, B = 30515986, arrivals 60/136. -/
theorem cell4_arrivals :
    iter 60 30515986 = 1 ∧ iter 136 274643873 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30515986 ↔ P 274643873 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 135, value 2. -/
theorem cell4_meet : iter 135 30515986 = iter 135 274643873 := by
  decide +kernel
/-- Cell 5 at j = 1655: u = 3 + 1655*64 = 105923, B = 61011730, arrivals 145/164. -/
theorem cell5_arrivals :
    iter 145 61011730 = 1 ∧ iter 164 549105569 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 61011730 ↔ P 549105569 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 61011730 ≠ iter k 549105569 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1655: u = 99 + 1655*128 = 211939, B = 122076946, arrivals 127/127. -/
theorem cell6_arrivals :
    iter 127 122076946 = 1 ∧ iter 127 1098692513 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 122076946 ↔ P 1098692513 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 24, value 11600858. -/
theorem cell6_meet : iter 24 122076946 = iter 24 1098692513 := by
  decide +kernel
/-- Cell 7 at j = 1655: u = 35 + 1655*256 = 423715, B = 244059922, arrivals 185/185. -/
theorem cell7_arrivals :
    iter 185 244059922 = 1 ∧ iter 185 2196539297 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 244059922 ↔ P 2196539297 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 33, value 11007515. -/
theorem cell7_meet : iter 33 244059922 = iter 33 2196539297 := by
  decide +kernel
/-- Cell 8 at j = 1655: u = 419 + 1655*512 = 847779, B = 488320786, arrivals 148/148. -/
theorem cell8_arrivals :
    iter 148 488320786 = 1 ∧ iter 148 4394887073 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 488320786 ↔ P 4394887073 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 23, value 10312148. -/
theorem cell8_meet : iter 23 488320786 = iter 23 4394887073 := by
  decide +kernel
/-- Cell 9 at j = 1655: u = 675 + 1655*1024 = 1695395, B = 976547602, arrivals 111/111. -/
theorem cell9_arrivals :
    iter 111 976547602 = 1 ∧ iter 111 8788928417 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 976547602 ↔ P 8788928417 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 28, value 52200227. -/
theorem cell9_meet : iter 28 976547602 = iter 28 8788928417 := by
  decide +kernel
/-- Cell 10 at j = 1655: u = 163 + 1655*2048 = 3389603, B = 1952411410, arrivals 112/196. -/
theorem cell10_arrivals :
    iter 112 1952411410 = 1 ∧ iter 196 17571702689 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1952411410 ↔ P 17571702689 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 195, value 2. -/
theorem cell10_meet : iter 195 1952411410 = iter 195 17571702689 := by
  decide +kernel
/-- Cell 11 at j = 1655: u = 1187 + 1655*4096 = 6780067, B = 3905318674, arrivals 113/208. -/
theorem cell11_arrivals :
    iter 113 3905318674 = 1 ∧ iter 208 35147868065 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3905318674 ↔ P 35147868065 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 3905318674 ≠ iter k 35147868065 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1655: u = 7331 + 1655*8192 = 13565091, B = 7813492498, arrivals 133/171. -/
theorem cell12_arrivals :
    iter 133 7813492498 = 1 ∧ iter 171 70321432481 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7813492498 ↔ P 70321432481 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 170, value 2. -/
theorem cell12_meet : iter 170 7813492498 = iter 170 70321432481 := by
  decide +kernel
/-- Cell 13 at j = 1655: u = 3235 + 1655*16384 = 27118755, B = 15620402962, arrivals 134/256. -/
theorem cell13_arrivals :
    iter 134 15620402962 = 1 ∧ iter 256 140583626657 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15620402962 ↔ P 140583626657 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 255, value 2. -/
theorem cell13_meet : iter 255 15620402962 = iter 255 140583626657 := by
  decide +kernel
/-- Cell 14 at j = 1655: u = 11427 + 1655*32768 = 54242467, B = 31243661074, arrivals 154/154. -/
theorem cell14_arrivals :
    iter 154 31243661074 = 1 ∧ iter 154 281192949665 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31243661074 ↔ P 281192949665 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 61, value 929927. -/
theorem cell14_meet : iter 61 31243661074 = iter 61 281192949665 := by
  decide +kernel
/-- Cell 16 at j = 1655: u = 27811 + 1655*131072 = 216951971, B = 124964335378, arrivals 137/232. -/
theorem cell16_arrivals :
    iter 137 124964335378 = 1 ∧ iter 232 1124679018401 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 124964335378 ↔ P 1124679018401 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 124964335378 ≠ iter k 1124679018401 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1655: u = 224419 + 1655*262144 = 434072739, B = 250025897746, arrivals 138/214. -/
theorem cell17_arrivals :
    iter 138 250025897746 = 1 ∧ iter 214 2250233079713 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 250025897746 ↔ P 2250233079713 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 213, value 2. -/
theorem cell17_meet : iter 213 250025897746 = iter 213 2250233079713 := by
  decide +kernel
/-- Cell 18 at j = 1655: u = 93347 + 1655*524288 = 867789987, B = 499847032594, arrivals 177/269. -/
theorem cell18_arrivals :
    iter 177 499847032594 = 1 ∧ iter 269 4498623293345 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 499847032594 ↔ P 4498623293345 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 268, value 2. -/
theorem cell18_meet : iter 268 499847032594 = iter 268 4498623293345 := by
  decide +kernel
/-- Cell 28 at j = 1655: u = 409824419 + 1655*452984832 = 750099721379, B = 432057439514386, arrivals 201/201. -/
theorem cell28_arrivals :
    iter 201 432057439514386 = 1 ∧ iter 201 3888516955629473 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 432057439514386 ↔ P 3888516955629473 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 195, value 20. -/
theorem cell28_meet : iter 195 432057439514386 = iter 195 3888516955629473 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 1655: [1, 3, 5, 11, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3813778 ≠ iter k 34324001 ∧
    iter k 15258898 ≠ iter k 137330081 ∧
    iter k 61011730 ≠ iter k 549105569 ∧
    iter k 3905318674 ≠ iter k 35147868065 ∧
    iter k 124964335378 ≠ iter k 1124679018401 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell5_never_meet k, cell11_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ1655
