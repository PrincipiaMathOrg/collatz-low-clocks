set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1878.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1878, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1878 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1878.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1878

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










/-- Cell 0 at j = 1878: u = 0 + 1878*2 = 3756, B = 2163538, arrivals 156/110. -/
theorem cell0_arrivals :
    iter 156 2163538 = 1 ∧ iter 110 19471841 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2163538 ↔ P 19471841 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 155, value 2. -/
theorem cell0_meet : iter 155 2163538 = iter 155 19471841 := by
  decide +kernel
/-- Cell 1 at j = 1878: u = 1 + 1878*4 = 7513, B = 4327570, arrivals 157/157. -/
theorem cell1_arrivals :
    iter 157 4327570 = 1 ∧ iter 157 38948129 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4327570 ↔ P 38948129 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 68, value 19808. -/
theorem cell1_meet : iter 68 4327570 = iter 68 38948129 := by
  decide +kernel
/-- Cell 2 at j = 1878: u = 7 + 1878*8 = 15031, B = 8657938, arrivals 50/120. -/
theorem cell2_arrivals :
    iter 50 8657938 = 1 ∧ iter 120 77921441 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8657938 ↔ P 77921441 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 119, value 2. -/
theorem cell2_meet : iter 119 8657938 = iter 119 77921441 := by
  decide +kernel
/-- Cell 3 at j = 1878: u = 11 + 1878*16 = 30059, B = 17314066, arrivals 167/151. -/
theorem cell3_arrivals :
    iter 167 17314066 = 1 ∧ iter 151 155826593 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17314066 ↔ P 155826593 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 166, value 2. -/
theorem cell3_meet : iter 166 17314066 = iter 166 155826593 := by
  decide +kernel
/-- Cell 4 at j = 1878: u = 19 + 1878*32 = 60115, B = 34626322, arrivals 103/103. -/
theorem cell4_arrivals :
    iter 103 34626322 = 1 ∧ iter 103 311636897 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34626322 ↔ P 311636897 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 52, value 527672. -/
theorem cell4_meet : iter 52 34626322 = iter 52 311636897 := by
  decide +kernel
/-- Cell 5 at j = 1878: u = 3 + 1878*64 = 120195, B = 69232402, arrivals 104/69. -/
theorem cell5_arrivals :
    iter 104 69232402 = 1 ∧ iter 69 623091617 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 69232402 ↔ P 623091617 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 69232402 ≠ iter k 623091617 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1878: u = 99 + 1878*128 = 240483, B = 138518290, arrivals 105/105. -/
theorem cell6_arrivals :
    iter 105 138518290 = 1 ∧ iter 105 1246664609 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 138518290 ↔ P 1246664609 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 89, value 74. -/
theorem cell6_meet : iter 89 138518290 = iter 89 1246664609 := by
  decide +kernel
/-- Cell 7 at j = 1878: u = 35 + 1878*256 = 480803, B = 276942610, arrivals 171/171. -/
theorem cell7_arrivals :
    iter 171 276942610 = 1 ∧ iter 171 2492483489 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 276942610 ↔ P 2492483489 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 46, value 370514. -/
theorem cell7_meet : iter 46 276942610 = iter 46 2492483489 := by
  decide +kernel
/-- Cell 8 at j = 1878: u = 419 + 1878*512 = 961955, B = 554086162, arrivals 107/164. -/
theorem cell8_arrivals :
    iter 107 554086162 = 1 ∧ iter 164 4986775457 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 554086162 ↔ P 4986775457 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 554086162 ≠ iter k 4986775457 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1878: u = 675 + 1878*1024 = 1923747, B = 1108078354, arrivals 127/127. -/
theorem cell9_arrivals :
    iter 127 1108078354 = 1 ∧ iter 127 9972705185 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1108078354 ↔ P 9972705185 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 32, value 11105822. -/
theorem cell9_meet : iter 32 1108078354 = iter 32 9972705185 := by
  decide +kernel
/-- Cell 10 at j = 1878: u = 163 + 1878*2048 = 3846307, B = 2215472914, arrivals 120/250. -/
theorem cell10_arrivals :
    iter 120 2215472914 = 1 ∧ iter 250 19939256225 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2215472914 ↔ P 19939256225 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 249, value 2. -/
theorem cell10_meet : iter 249 2215472914 = iter 249 19939256225 := by
  decide +kernel
/-- Cell 11 at j = 1878: u = 1187 + 1878*4096 = 7693475, B = 4431441682, arrivals 167/167. -/
theorem cell11_arrivals :
    iter 167 4431441682 = 1 ∧ iter 167 39882975137 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4431441682 ↔ P 39882975137 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 54, value 625286. -/
theorem cell11_meet : iter 54 4431441682 = iter 54 39882975137 := by
  decide +kernel
/-- Cell 12 at j = 1878: u = 7331 + 1878*8192 = 15391907, B = 8865738514, arrivals 206/233. -/
theorem cell12_arrivals :
    iter 206 8865738514 = 1 ∧ iter 233 79791646625 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8865738514 ↔ P 79791646625 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 8865738514 ≠ iter k 79791646625 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1878: u = 3235 + 1878*16384 = 30772387, B = 17724894994, arrivals 145/145. -/
theorem cell13_arrivals :
    iter 145 17724894994 = 1 ∧ iter 145 159524054945 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17724894994 ↔ P 159524054945 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 104, value 16940. -/
theorem cell13_meet : iter 104 17724894994 = iter 104 159524054945 := by
  decide +kernel
/-- Cell 14 at j = 1878: u = 11427 + 1878*32768 = 61549731, B = 35452645138, arrivals 178/178. -/
theorem cell14_arrivals :
    iter 178 35452645138 = 1 ∧ iter 178 319073806241 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35452645138 ↔ P 319073806241 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 140, value 1721. -/
theorem cell14_meet : iter 140 35452645138 = iter 140 319073806241 := by
  decide +kernel
/-- Cell 16 at j = 1878: u = 27811 + 1878*131072 = 246181027, B = 141800271634, arrivals 96/180. -/
theorem cell16_arrivals :
    iter 96 141800271634 = 1 ∧ iter 180 1276202444705 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 141800271634 ↔ P 1276202444705 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 179, value 2. -/
theorem cell16_meet : iter 179 141800271634 = iter 179 1276202444705 := by
  decide +kernel
/-- Cell 17 at j = 1878: u = 224419 + 1878*262144 = 492530851, B = 283697770258, arrivals 135/149. -/
theorem cell17_arrivals :
    iter 135 283697770258 = 1 ∧ iter 149 2553279932321 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 283697770258 ↔ P 2553279932321 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 148, value 2. -/
theorem cell17_meet : iter 148 283697770258 = iter 148 2553279932321 := by
  decide +kernel
/-- Cell 18 at j = 1878: u = 93347 + 1878*524288 = 984706211, B = 567190777618, arrivals 239/239. -/
theorem cell18_arrivals :
    iter 239 567190777618 = 1 ∧ iter 239 5104716998561 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 567190777618 ↔ P 5104716998561 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 53, value 5928275. -/
theorem cell18_meet : iter 53 567190777618 = iter 53 5104716998561 := by
  decide +kernel
/-- Cell 28 at j = 1878: u = 409824419 + 1878*452984832 = 851115338915, B = 490242435215122, arrivals 122/263. -/
theorem cell28_arrivals :
    iter 122 490242435215122 = 1 ∧ iter 263 4412181916936097 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 490242435215122 ↔ P 4412181916936097 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 490242435215122 ≠ iter k 4412181916936097 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 4 opposite-parity cells at j = 1878: [5, 8, 12, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 69232402 ≠ iter k 623091617 ∧
    iter k 554086162 ≠ iter k 4986775457 ∧
    iter k 8865738514 ≠ iter k 79791646625 ∧
    iter k 490242435215122 ≠ iter k 4412181916936097 :=
  ⟨cell5_never_meet k, cell8_never_meet k, cell12_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1878
