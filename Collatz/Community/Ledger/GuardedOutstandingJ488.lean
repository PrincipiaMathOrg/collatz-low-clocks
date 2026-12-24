set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 488.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 488, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 488 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 488.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ488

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










/-- Cell 0 at j = 488: u = 0 + 488*2 = 976, B = 562258, arrivals 89/105. -/
theorem cell0_arrivals :
    iter 89 562258 = 1 ∧ iter 105 5060321 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 562258 ↔ P 5060321 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 104, value 2. -/
theorem cell0_meet : iter 104 562258 = iter 104 5060321 := by
  decide +kernel
/-- Cell 1 at j = 488: u = 1 + 488*4 = 1953, B = 1125010, arrivals 90/74. -/
theorem cell1_arrivals :
    iter 90 1125010 = 1 ∧ iter 74 10125089 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1125010 ↔ P 10125089 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 89, value 2. -/
theorem cell1_meet : iter 89 1125010 = iter 89 10125089 := by
  decide +kernel
/-- Cell 2 at j = 488: u = 7 + 488*8 = 3911, B = 2252818, arrivals 64/164. -/
theorem cell2_arrivals :
    iter 64 2252818 = 1 ∧ iter 164 20275361 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2252818 ↔ P 20275361 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 163, value 2. -/
theorem cell2_meet : iter 163 2252818 = iter 163 20275361 := by
  decide +kernel
/-- Cell 3 at j = 488: u = 11 + 488*16 = 7819, B = 4503826, arrivals 65/192. -/
theorem cell3_arrivals :
    iter 65 4503826 = 1 ∧ iter 192 40534433 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4503826 ↔ P 40534433 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 4503826 ≠ iter k 40534433 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 488: u = 19 + 488*32 = 15635, B = 9005842, arrivals 93/166. -/
theorem cell4_arrivals :
    iter 93 9005842 = 1 ∧ iter 166 81052577 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9005842 ↔ P 81052577 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 9005842 ≠ iter k 81052577 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 488: u = 3 + 488*64 = 31235, B = 17991442, arrivals 167/167. -/
theorem cell5_arrivals :
    iter 167 17991442 = 1 ∧ iter 167 161922977 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17991442 ↔ P 161922977 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 30, value 2163854. -/
theorem cell5_meet : iter 30 17991442 = iter 30 161922977 := by
  decide +kernel
/-- Cell 6 at j = 488: u = 99 + 488*128 = 62563, B = 36036370, arrivals 65/68. -/
theorem cell6_arrivals :
    iter 65 36036370 = 1 ∧ iter 68 324327329 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36036370 ↔ P 324327329 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 36036370 ≠ iter k 324327329 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 488: u = 35 + 488*256 = 124963, B = 71978770, arrivals 80/80. -/
theorem cell7_arrivals :
    iter 80 71978770 = 1 ∧ iter 80 647808929 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 71978770 ↔ P 647808929 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 7206005. -/
theorem cell7_meet : iter 16 71978770 = iter 16 647808929 := by
  decide +kernel
/-- Cell 8 at j = 488: u = 419 + 488*512 = 250275, B = 144158482, arrivals 170/170. -/
theorem cell8_arrivals :
    iter 170 144158482 = 1 ∧ iter 170 1297426337 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 144158482 ↔ P 1297426337 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 10824095. -/
theorem cell8_meet : iter 18 144158482 = iter 18 1297426337 := by
  decide +kernel
/-- Cell 9 at j = 488: u = 675 + 488*1024 = 500387, B = 288222994, arrivals 114/114. -/
theorem cell9_arrivals :
    iter 114 288222994 = 1 ∧ iter 114 2594006945 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 288222994 ↔ P 2594006945 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 24, value 9129854. -/
theorem cell9_meet : iter 24 288222994 = iter 24 2594006945 := by
  decide +kernel
/-- Cell 10 at j = 488: u = 163 + 488*2048 = 999587, B = 575762194, arrivals 191/118. -/
theorem cell10_arrivals :
    iter 191 575762194 = 1 ∧ iter 118 5181859745 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 575762194 ↔ P 5181859745 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 575762194 ≠ iter k 5181859745 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 488: u = 1187 + 488*4096 = 2000035, B = 1152020242, arrivals 173/100. -/
theorem cell11_arrivals :
    iter 173 1152020242 = 1 ∧ iter 100 10368182177 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1152020242 ↔ P 10368182177 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 1152020242 ≠ iter k 10368182177 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 488: u = 7331 + 488*8192 = 4005027, B = 2306895634, arrivals 174/212. -/
theorem cell12_arrivals :
    iter 174 2306895634 = 1 ∧ iter 212 20762060705 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2306895634 ↔ P 20762060705 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 211, value 2. -/
theorem cell12_meet : iter 211 2306895634 = iter 211 20762060705 := by
  decide +kernel
/-- Cell 13 at j = 488: u = 3235 + 488*16384 = 7998627, B = 4607209234, arrivals 175/170. -/
theorem cell13_arrivals :
    iter 175 4607209234 = 1 ∧ iter 170 41464883105 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4607209234 ↔ P 41464883105 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 4607209234 ≠ iter k 41464883105 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 488: u = 11427 + 488*32768 = 16002211, B = 9217273618, arrivals 157/157. -/
theorem cell14_arrivals :
    iter 157 9217273618 = 1 ∧ iter 157 82955462561 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9217273618 ↔ P 82955462561 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 34, value 23095253. -/
theorem cell14_meet : iter 34 9217273618 = iter 34 82955462561 := by
  decide +kernel
/-- Cell 16 at j = 488: u = 27811 + 488*131072 = 63990947, B = 36858785554, arrivals 178/262. -/
theorem cell16_arrivals :
    iter 178 36858785554 = 1 ∧ iter 262 331729069985 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36858785554 ↔ P 331729069985 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 261, value 2. -/
theorem cell16_meet : iter 261 36858785554 = iter 261 331729069985 := by
  decide +kernel
/-- Cell 17 at j = 488: u = 224419 + 488*262144 = 128150691, B = 73814798098, arrivals 141/179. -/
theorem cell17_arrivals :
    iter 141 73814798098 = 1 ∧ iter 179 664333182881 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 73814798098 ↔ P 664333182881 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 178, value 2. -/
theorem cell17_meet : iter 178 73814798098 = iter 178 664333182881 := by
  decide +kernel
/-- Cell 18 at j = 488: u = 93347 + 488*524288 = 255945891, B = 147424833298, arrivals 91/175. -/
theorem cell18_arrivals :
    iter 91 147424833298 = 1 ∧ iter 175 1326823499681 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 147424833298 ↔ P 1326823499681 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 174, value 2. -/
theorem cell18_meet : iter 174 147424833298 = iter 174 1326823499681 := by
  decide +kernel
/-- Cell 28 at j = 488: u = 409824419 + 488*452984832 = 221466422435, B = 127564659322642, arrivals 559/559. -/
theorem cell28_arrivals :
    iter 559 127564659322642 = 1 ∧ iter 559 1148081933903777 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 127564659322642 ↔ P 1148081933903777 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 41, value 202267285319. -/
theorem cell28_meet : iter 41 127564659322642 = iter 41 1148081933903777 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 488: [3, 4, 6, 10, 11, 13]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4503826 ≠ iter k 40534433 ∧
    iter k 9005842 ≠ iter k 81052577 ∧
    iter k 36036370 ≠ iter k 324327329 ∧
    iter k 575762194 ≠ iter k 5181859745 ∧
    iter k 1152020242 ≠ iter k 10368182177 ∧
    iter k 4607209234 ≠ iter k 41464883105 :=
  ⟨cell3_never_meet k, cell4_never_meet k, cell6_never_meet k, cell10_never_meet k, cell11_never_meet k, cell13_never_meet k⟩

end GuardedOutstandingJ488
