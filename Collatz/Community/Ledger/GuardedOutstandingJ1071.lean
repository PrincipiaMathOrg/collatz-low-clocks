set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1071.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1071, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1071 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1071.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1071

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










/-- Cell 0 at j = 1071: u = 0 + 1071*2 = 2142, B = 1233874, arrivals 133/133. -/
theorem cell0_arrivals :
    iter 133 1233874 = 1 ∧ iter 133 11104865 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1233874 ↔ P 11104865 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 67, value 47. -/
theorem cell0_meet : iter 67 1233874 = iter 67 11104865 := by
  decide +kernel
/-- Cell 1 at j = 1071: u = 1 + 1071*4 = 4285, B = 2468242, arrivals 88/77. -/
theorem cell1_arrivals :
    iter 88 2468242 = 1 ∧ iter 77 22214177 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2468242 ↔ P 22214177 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 2468242 ≠ iter k 22214177 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1071: u = 7 + 1071*8 = 8575, B = 4939282, arrivals 78/97. -/
theorem cell2_arrivals :
    iter 78 4939282 = 1 ∧ iter 97 44453537 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4939282 ↔ P 44453537 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 4939282 ≠ iter k 44453537 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1071: u = 11 + 1071*16 = 17147, B = 9876754, arrivals 79/79. -/
theorem cell3_arrivals :
    iter 79 9876754 = 1 ∧ iter 79 88890785 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9876754 ↔ P 88890785 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 31, value 197984. -/
theorem cell3_meet : iter 31 9876754 = iter 31 88890785 := by
  decide +kernel
/-- Cell 4 at j = 1071: u = 19 + 1071*32 = 34291, B = 19751698, arrivals 129/99. -/
theorem cell4_arrivals :
    iter 129 19751698 = 1 ∧ iter 99 177765281 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19751698 ↔ P 177765281 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 128, value 2. -/
theorem cell4_meet : iter 128 19751698 = iter 128 177765281 := by
  decide +kernel
/-- Cell 5 at j = 1071: u = 3 + 1071*64 = 68547, B = 39483154, arrivals 146/146. -/
theorem cell5_arrivals :
    iter 146 39483154 = 1 ∧ iter 146 355348385 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39483154 ↔ P 355348385 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 108, value 1721. -/
theorem cell5_meet : iter 108 39483154 = iter 108 355348385 := by
  decide +kernel
/-- Cell 6 at j = 1071: u = 99 + 1071*128 = 137187, B = 79019794, arrivals 112/115. -/
theorem cell6_arrivals :
    iter 112 79019794 = 1 ∧ iter 115 711178145 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 79019794 ↔ P 711178145 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 79019794 ≠ iter k 711178145 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1071: u = 35 + 1071*256 = 274211, B = 157945618, arrivals 140/140. -/
theorem cell7_arrivals :
    iter 140 157945618 = 1 ∧ iter 140 1421510561 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 157945618 ↔ P 1421510561 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 35577893. -/
theorem cell7_meet : iter 18 157945618 = iter 18 1421510561 := by
  decide +kernel
/-- Cell 8 at j = 1071: u = 419 + 1071*512 = 548771, B = 316092178, arrivals 114/160. -/
theorem cell8_arrivals :
    iter 114 316092178 = 1 ∧ iter 160 2844829601 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 316092178 ↔ P 2844829601 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 159, value 2. -/
theorem cell8_meet : iter 159 316092178 = iter 159 2844829601 := by
  decide +kernel
/-- Cell 9 at j = 1071: u = 675 + 1071*1024 = 1097379, B = 632090386, arrivals 188/188. -/
theorem cell9_arrivals :
    iter 188 632090386 = 1 ∧ iter 188 5688813473 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 632090386 ↔ P 5688813473 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 91, value 61094. -/
theorem cell9_meet : iter 91 632090386 = iter 91 5688813473 := by
  decide +kernel
/-- Cell 10 at j = 1071: u = 163 + 1071*2048 = 2193571, B = 1263496978, arrivals 143/135. -/
theorem cell10_arrivals :
    iter 143 1263496978 = 1 ∧ iter 135 11371472801 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1263496978 ↔ P 11371472801 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 142, value 2. -/
theorem cell10_meet : iter 142 1263496978 = iter 142 11371472801 := by
  decide +kernel
/-- Cell 11 at j = 1071: u = 1187 + 1071*4096 = 4388003, B = 2527489810, arrivals 182/182. -/
theorem cell11_arrivals :
    iter 182 2527489810 = 1 ∧ iter 182 22747408289 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2527489810 ↔ P 22747408289 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 41, value 36068429. -/
theorem cell11_meet : iter 41 2527489810 = iter 41 22747408289 := by
  decide +kernel
/-- Cell 12 at j = 1071: u = 7331 + 1071*8192 = 8780963, B = 5057834770, arrivals 88/294. -/
theorem cell12_arrivals :
    iter 88 5057834770 = 1 ∧ iter 294 45520512929 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5057834770 ↔ P 45520512929 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 293, value 2. -/
theorem cell12_meet : iter 293 5057834770 = iter 293 45520512929 := by
  decide +kernel
/-- Cell 13 at j = 1071: u = 3235 + 1071*16384 = 17550499, B = 10109087506, arrivals 89/89. -/
theorem cell13_arrivals :
    iter 89 10109087506 = 1 ∧ iter 89 90981787553 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10109087506 ↔ P 90981787553 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 45, value 3005444. -/
theorem cell13_meet : iter 45 10109087506 = iter 45 90981787553 := by
  decide +kernel
/-- Cell 14 at j = 1071: u = 11427 + 1071*32768 = 35105955, B = 20221030162, arrivals 109/185. -/
theorem cell14_arrivals :
    iter 109 20221030162 = 1 ∧ iter 185 181989271457 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20221030162 ↔ P 181989271457 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 184, value 2. -/
theorem cell14_meet : iter 184 20221030162 = iter 184 181989271457 := by
  decide +kernel
/-- Cell 16 at j = 1071: u = 27811 + 1071*131072 = 140405923, B = 80873811730, arrivals 141/141. -/
theorem cell16_arrivals :
    iter 141 80873811730 = 1 ∧ iter 141 727864305569 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 80873811730 ↔ P 727864305569 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 35, value 33773564. -/
theorem cell16_meet : iter 35 80873811730 = iter 35 727864305569 := by
  decide +kernel
/-- Cell 17 at j = 1071: u = 224419 + 1071*262144 = 280980643, B = 161844850450, arrivals 142/253. -/
theorem cell17_arrivals :
    iter 142 161844850450 = 1 ∧ iter 253 1456603654049 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 161844850450 ↔ P 1456603654049 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 161844850450 ≠ iter k 1456603654049 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1071: u = 93347 + 1071*524288 = 561605795, B = 323484938002, arrivals 189/189. -/
theorem cell18_arrivals :
    iter 189 323484938002 = 1 ∧ iter 189 2911364442017 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 323484938002 ↔ P 2911364442017 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 57, value 5705543. -/
theorem cell18_meet : iter 57 323484938002 = iter 57 2911364442017 := by
  decide +kernel
/-- Cell 28 at j = 1071: u = 409824419 + 1071*452984832 = 485556579491, B = 279680589786898, arrivals 132/132. -/
theorem cell28_arrivals :
    iter 132 279680589786898 = 1 ∧ iter 132 2517125308082081 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 279680589786898 ↔ P 2517125308082081 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 44, value 166298704769. -/
theorem cell28_meet : iter 44 279680589786898 = iter 44 2517125308082081 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 1071: [1, 2, 6, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2468242 ≠ iter k 22214177 ∧
    iter k 4939282 ≠ iter k 44453537 ∧
    iter k 79019794 ≠ iter k 711178145 ∧
    iter k 161844850450 ≠ iter k 1456603654049 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell6_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ1071
