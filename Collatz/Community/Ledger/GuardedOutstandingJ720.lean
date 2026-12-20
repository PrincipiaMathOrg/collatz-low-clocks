set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 720.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 720, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 720 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 720.  For the 2 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ720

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










/-- Cell 0 at j = 720: u = 0 + 720*2 = 1440, B = 829522, arrivals 153/153. -/
theorem cell0_arrivals :
    iter 153 829522 = 1 ∧ iter 153 7465697 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 829522 ↔ P 7465697 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 54, value 3161. -/
theorem cell0_meet : iter 54 829522 = iter 54 7465697 := by
  decide +kernel
/-- Cell 1 at j = 720: u = 1 + 720*4 = 2881, B = 1659538, arrivals 162/70. -/
theorem cell1_arrivals :
    iter 162 1659538 = 1 ∧ iter 70 14935841 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1659538 ↔ P 14935841 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 161, value 2. -/
theorem cell1_meet : iter 161 1659538 = iter 161 14935841 := by
  decide +kernel
/-- Cell 2 at j = 720: u = 7 + 720*8 = 5767, B = 3321874, arrivals 71/93. -/
theorem cell2_arrivals :
    iter 71 3321874 = 1 ∧ iter 93 29896865 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3321874 ↔ P 29896865 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 92, value 2. -/
theorem cell2_meet : iter 92 3321874 = iter 92 29896865 := by
  decide +kernel
/-- Cell 3 at j = 720: u = 11 + 720*16 = 11531, B = 6641938, arrivals 72/156. -/
theorem cell3_arrivals :
    iter 72 6641938 = 1 ∧ iter 156 59777441 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6641938 ↔ P 59777441 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 155, value 2. -/
theorem cell3_meet : iter 155 6641938 = iter 155 59777441 := by
  decide +kernel
/-- Cell 4 at j = 720: u = 19 + 720*32 = 23059, B = 13282066, arrivals 73/203. -/
theorem cell4_arrivals :
    iter 73 13282066 = 1 ∧ iter 203 119538593 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13282066 ↔ P 119538593 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 202, value 2. -/
theorem cell4_meet : iter 202 13282066 = iter 202 119538593 := by
  decide +kernel
/-- Cell 5 at j = 720: u = 3 + 720*64 = 46083, B = 26543890, arrivals 166/112. -/
theorem cell5_arrivals :
    iter 166 26543890 = 1 ∧ iter 112 238895009 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26543890 ↔ P 238895009 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 165, value 2. -/
theorem cell5_meet : iter 165 26543890 = iter 165 238895009 := by
  decide +kernel
/-- Cell 6 at j = 720: u = 99 + 720*128 = 92259, B = 53141266, arrivals 97/113. -/
theorem cell6_arrivals :
    iter 97 53141266 = 1 ∧ iter 113 478271393 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 53141266 ↔ P 478271393 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 112, value 2. -/
theorem cell6_meet : iter 112 53141266 = iter 112 478271393 := by
  decide +kernel
/-- Cell 7 at j = 720: u = 35 + 720*256 = 184355, B = 106188562, arrivals 187/187. -/
theorem cell7_arrivals :
    iter 187 106188562 = 1 ∧ iter 187 955697057 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 106188562 ↔ P 955697057 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 10630847. -/
theorem cell7_meet : iter 16 106188562 = iter 16 955697057 := by
  decide +kernel
/-- Cell 8 at j = 720: u = 419 + 720*512 = 369059, B = 212578066, arrivals 115/115. -/
theorem cell8_arrivals :
    iter 115 212578066 = 1 ∧ iter 115 1913202593 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 212578066 ↔ P 1913202593 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 15961358. -/
theorem cell8_meet : iter 18 212578066 = iter 18 1913202593 := by
  decide +kernel
/-- Cell 9 at j = 720: u = 675 + 720*1024 = 737955, B = 425062162, arrivals 100/100. -/
theorem cell9_arrivals :
    iter 100 425062162 = 1 ∧ iter 100 3825559457 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 425062162 ↔ P 3825559457 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 38, value 599096. -/
theorem cell9_meet : iter 38 425062162 = iter 38 3825559457 := by
  decide +kernel
/-- Cell 10 at j = 720: u = 163 + 720*2048 = 1474723, B = 849440530, arrivals 87/247. -/
theorem cell10_arrivals :
    iter 87 849440530 = 1 ∧ iter 247 7644964769 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 849440530 ↔ P 7644964769 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 246, value 2. -/
theorem cell10_meet : iter 246 849440530 = iter 246 7644964769 := by
  decide +kernel
/-- Cell 11 at j = 720: u = 1187 + 720*4096 = 2950307, B = 1699376914, arrivals 80/137. -/
theorem cell11_arrivals :
    iter 80 1699376914 = 1 ∧ iter 137 15294392225 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1699376914 ↔ P 15294392225 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 1699376914 ≠ iter k 15294392225 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 720: u = 7331 + 720*8192 = 5905571, B = 3401608978, arrivals 103/211. -/
theorem cell12_arrivals :
    iter 103 3401608978 = 1 ∧ iter 211 30614480801 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3401608978 ↔ P 30614480801 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 210, value 2. -/
theorem cell12_meet : iter 210 3401608978 = iter 210 30614480801 := by
  decide +kernel
/-- Cell 13 at j = 720: u = 3235 + 720*16384 = 11799715, B = 6796635922, arrivals 166/212. -/
theorem cell13_arrivals :
    iter 166 6796635922 = 1 ∧ iter 212 61169723297 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6796635922 ↔ P 61169723297 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 211, value 2. -/
theorem cell13_meet : iter 211 6796635922 = iter 211 61169723297 := by
  decide +kernel
/-- Cell 14 at j = 720: u = 11427 + 720*32768 = 23604387, B = 13596126994, arrivals 205/213. -/
theorem cell14_arrivals :
    iter 205 13596126994 = 1 ∧ iter 213 122365142945 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13596126994 ↔ P 122365142945 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 212, value 2. -/
theorem cell14_meet : iter 212 13596126994 = iter 212 122365142945 := by
  decide +kernel
/-- Cell 16 at j = 720: u = 27811 + 720*131072 = 94399651, B = 54374199058, arrivals 188/223. -/
theorem cell16_arrivals :
    iter 188 54374199058 = 1 ∧ iter 223 489367791521 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 54374199058 ↔ P 489367791521 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 54374199058 ≠ iter k 489367791521 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 720: u = 224419 + 720*262144 = 188968099, B = 108845625106, arrivals 140/140. -/
theorem cell17_arrivals :
    iter 140 108845625106 = 1 ∧ iter 140 979610625953 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 108845625106 ↔ P 979610625953 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 56, value 3839582. -/
theorem cell17_meet : iter 56 108845625106 = iter 56 979610625953 := by
  decide +kernel
/-- Cell 18 at j = 720: u = 93347 + 720*524288 = 377580707, B = 217486487314, arrivals 141/141. -/
theorem cell18_arrivals :
    iter 141 217486487314 = 1 ∧ iter 141 1957378385825 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 217486487314 ↔ P 1957378385825 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 106, value 1925. -/
theorem cell18_meet : iter 106 217486487314 = iter 106 1957378385825 := by
  decide +kernel
/-- Cell 28 at j = 720: u = 409824419 + 720*452984832 = 326558903459, B = 188097928392466, arrivals 195/287. -/
theorem cell28_arrivals :
    iter 195 188097928392466 = 1 ∧ iter 287 1692881355532193 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 188097928392466 ↔ P 1692881355532193 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 286, value 2. -/
theorem cell28_meet : iter 286 188097928392466 = iter 286 1692881355532193 := by
  decide +kernel
/-- The 2 opposite-parity cells at j = 720: [11, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1699376914 ≠ iter k 15294392225 ∧
    iter k 54374199058 ≠ iter k 489367791521 :=
  ⟨cell11_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ720
