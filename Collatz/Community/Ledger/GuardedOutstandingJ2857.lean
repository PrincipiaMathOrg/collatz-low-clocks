set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2857.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2857, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2857 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2857.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2857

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










/-- Cell 0 at j = 2857: u = 0 + 2857*2 = 5714, B = 3291346, arrivals 63/98. -/
theorem cell0_arrivals :
    iter 63 3291346 = 1 ∧ iter 98 29622113 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3291346 ↔ P 29622113 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3291346 ≠ iter k 29622113 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2857: u = 1 + 2857*4 = 11429, B = 6583186, arrivals 129/145. -/
theorem cell1_arrivals :
    iter 129 6583186 = 1 ∧ iter 145 59248673 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6583186 ↔ P 59248673 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 144, value 2. -/
theorem cell1_meet : iter 144 6583186 = iter 144 59248673 := by
  decide +kernel
/-- Cell 2 at j = 2857: u = 7 + 2857*8 = 22863, B = 13169170, arrivals 81/146. -/
theorem cell2_arrivals :
    iter 81 13169170 = 1 ∧ iter 146 118522529 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13169170 ↔ P 118522529 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 13169170 ≠ iter k 118522529 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2857: u = 11 + 2857*16 = 45723, B = 26336530, arrivals 185/185. -/
theorem cell3_arrivals :
    iter 185 26336530 = 1 ∧ iter 185 237028769 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26336530 ↔ P 237028769 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 34, value 593912. -/
theorem cell3_meet : iter 34 26336530 = iter 34 237028769 := by
  decide +kernel
/-- Cell 4 at j = 2857: u = 19 + 2857*32 = 91443, B = 52671250, arrivals 132/132. -/
theorem cell4_arrivals :
    iter 132 52671250 = 1 ∧ iter 132 474041249 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 52671250 ↔ P 474041249 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 22, value 6673733. -/
theorem cell4_meet : iter 22 52671250 = iter 22 474041249 := by
  decide +kernel
/-- Cell 5 at j = 2857: u = 3 + 2857*64 = 182851, B = 105322258, arrivals 103/117. -/
theorem cell5_arrivals :
    iter 103 105322258 = 1 ∧ iter 117 947900321 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 105322258 ↔ P 947900321 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 116, value 2. -/
theorem cell5_meet : iter 116 105322258 = iter 116 947900321 := by
  decide +kernel
/-- Cell 6 at j = 2857: u = 99 + 2857*128 = 365795, B = 210698002, arrivals 123/134. -/
theorem cell6_arrivals :
    iter 123 210698002 = 1 ∧ iter 134 1896282017 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 210698002 ↔ P 1896282017 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 210698002 ≠ iter k 1896282017 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2857: u = 35 + 2857*256 = 731427, B = 421302034, arrivals 119/119. -/
theorem cell7_arrivals :
    iter 119 421302034 = 1 ∧ iter 119 3791718305 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 421302034 ↔ P 3791718305 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 63266663. -/
theorem cell7_meet : iter 17 421302034 = iter 17 3791718305 := by
  decide +kernel
/-- Cell 8 at j = 2857: u = 419 + 2857*512 = 1463203, B = 842805010, arrivals 87/87. -/
theorem cell8_arrivals :
    iter 87 842805010 = 1 ∧ iter 87 7585245089 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 842805010 ↔ P 7585245089 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 47461313. -/
theorem cell8_meet : iter 20 842805010 = iter 20 7585245089 := by
  decide +kernel
/-- Cell 9 at j = 2857: u = 675 + 2857*1024 = 2926243, B = 1685516050, arrivals 137/137. -/
theorem cell9_arrivals :
    iter 137 1685516050 = 1 ∧ iter 137 15169644449 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1685516050 ↔ P 15169644449 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 21, value 47458667. -/
theorem cell9_meet : iter 21 1685516050 = iter 21 15169644449 := by
  decide +kernel
/-- Cell 10 at j = 2857: u = 163 + 2857*2048 = 5851299, B = 3370348306, arrivals 127/249. -/
theorem cell10_arrivals :
    iter 127 3370348306 = 1 ∧ iter 249 30333134753 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3370348306 ↔ P 30333134753 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 248, value 2. -/
theorem cell10_meet : iter 248 3370348306 = iter 248 30333134753 := by
  decide +kernel
/-- Cell 11 at j = 2857: u = 1187 + 2857*4096 = 11703459, B = 6741192466, arrivals 109/109. -/
theorem cell11_arrivals :
    iter 109 6741192466 = 1 ∧ iter 109 60670732193 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6741192466 ↔ P 60670732193 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 28, value 120114218. -/
theorem cell11_meet : iter 28 6741192466 = iter 28 60670732193 := by
  decide +kernel
/-- Cell 12 at j = 2857: u = 7331 + 2857*8192 = 23411875, B = 13485240082, arrivals 140/140. -/
theorem cell12_arrivals :
    iter 140 13485240082 = 1 ∧ iter 140 121367160737 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13485240082 ↔ P 121367160737 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 68, value 84665. -/
theorem cell12_meet : iter 68 13485240082 = iter 68 121367160737 := by
  decide +kernel
/-- Cell 13 at j = 2857: u = 3235 + 2857*16384 = 46812323, B = 26963898130, arrivals 157/225. -/
theorem cell13_arrivals :
    iter 157 26963898130 = 1 ∧ iter 225 242675083169 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26963898130 ↔ P 242675083169 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 224, value 2. -/
theorem cell13_meet : iter 224 26963898130 = iter 224 242675083169 := by
  decide +kernel
/-- Cell 14 at j = 2857: u = 11427 + 2857*32768 = 93629603, B = 53930651410, arrivals 215/215. -/
theorem cell14_arrivals :
    iter 215 53930651410 = 1 ∧ iter 215 485375862689 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 53930651410 ↔ P 485375862689 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 46, value 649362545. -/
theorem cell14_meet : iter 46 53930651410 = iter 46 485375862689 := by
  decide +kernel
/-- Cell 16 at j = 2857: u = 27811 + 2857*131072 = 374500515, B = 215712296722, arrivals 128/160. -/
theorem cell16_arrivals :
    iter 128 215712296722 = 1 ∧ iter 160 1941410670497 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 215712296722 ↔ P 1941410670497 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 159, value 2. -/
theorem cell16_meet : iter 159 215712296722 = iter 159 1941410670497 := by
  decide +kernel
/-- Cell 17 at j = 2857: u = 224419 + 2857*262144 = 749169827, B = 431521820434, arrivals 145/145. -/
theorem cell17_arrivals :
    iter 145 431521820434 = 1 ∧ iter 145 3883696383905 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 431521820434 ↔ P 3883696383905 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 39, value 33788819. -/
theorem cell17_meet : iter 39 431521820434 = iter 39 3883696383905 := by
  decide +kernel
/-- Cell 18 at j = 2857: u = 93347 + 2857*524288 = 1497984163, B = 862838877970, arrivals 257/238. -/
theorem cell18_arrivals :
    iter 257 862838877970 = 1 ∧ iter 238 7765549901729 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 862838877970 ↔ P 7765549901729 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 862838877970 ≠ iter k 7765549901729 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2857: u = 409824419 + 2857*452984832 = 1294587489443, B = 745682393919250, arrivals 243/243. -/
theorem cell28_arrivals :
    iter 243 745682393919250 = 1 ∧ iter 243 6711141545273249 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 745682393919250 ↔ P 6711141545273249 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 37, value 233552287433. -/
theorem cell28_meet : iter 37 745682393919250 = iter 37 6711141545273249 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 2857: [0, 2, 6, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3291346 ≠ iter k 29622113 ∧
    iter k 13169170 ≠ iter k 118522529 ∧
    iter k 210698002 ≠ iter k 1896282017 ∧
    iter k 862838877970 ≠ iter k 7765549901729 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell6_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2857
