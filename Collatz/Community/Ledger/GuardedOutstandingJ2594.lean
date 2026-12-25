set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2594.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2594, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2594 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2594.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2594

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










/-- Cell 0 at j = 2594: u = 0 + 2594*2 = 5188, B = 2988370, arrivals 139/82. -/
theorem cell0_arrivals :
    iter 139 2988370 = 1 ∧ iter 82 26895329 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2988370 ↔ P 26895329 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2988370 ≠ iter k 26895329 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2594: u = 1 + 2594*4 = 10377, B = 5977234, arrivals 64/83. -/
theorem cell1_arrivals :
    iter 64 5977234 = 1 ∧ iter 83 53795105 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5977234 ↔ P 53795105 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 5977234 ≠ iter k 53795105 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2594: u = 7 + 2594*8 = 20759, B = 11957266, arrivals 95/168. -/
theorem cell2_arrivals :
    iter 95 11957266 = 1 ∧ iter 168 107615393 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11957266 ↔ P 107615393 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 11957266 ≠ iter k 107615393 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2594: u = 11 + 2594*16 = 41515, B = 23912722, arrivals 96/96. -/
theorem cell3_arrivals :
    iter 96 23912722 = 1 ∧ iter 96 215214497 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23912722 ↔ P 215214497 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 20, value 4039829. -/
theorem cell3_meet : iter 20 23912722 = iter 20 215214497 := by
  decide +kernel
/-- Cell 4 at j = 2594: u = 19 + 2594*32 = 83027, B = 47823634, arrivals 67/170. -/
theorem cell4_arrivals :
    iter 67 47823634 = 1 ∧ iter 170 430412705 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 47823634 ↔ P 430412705 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 47823634 ≠ iter k 430412705 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2594: u = 3 + 2594*64 = 166019, B = 95627026, arrivals 152/152. -/
theorem cell5_arrivals :
    iter 152 95627026 = 1 ∧ iter 152 860643233 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 95627026 ↔ P 860643233 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 54, value 1092953. -/
theorem cell5_meet : iter 54 95627026 = iter 54 860643233 := by
  decide +kernel
/-- Cell 6 at j = 2594: u = 99 + 2594*128 = 332131, B = 191307538, arrivals 191/229. -/
theorem cell6_arrivals :
    iter 191 191307538 = 1 ∧ iter 229 1721767841 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 191307538 ↔ P 1721767841 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 228, value 2. -/
theorem cell6_meet : iter 228 191307538 = iter 228 1721767841 := by
  decide +kernel
/-- Cell 7 at j = 2594: u = 35 + 2594*256 = 664099, B = 382521106, arrivals 192/146. -/
theorem cell7_arrivals :
    iter 192 382521106 = 1 ∧ iter 146 3442689953 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 382521106 ↔ P 3442689953 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 191, value 2. -/
theorem cell7_meet : iter 191 382521106 = iter 191 3442689953 := by
  decide +kernel
/-- Cell 8 at j = 2594: u = 419 + 2594*512 = 1328547, B = 765243154, arrivals 117/174. -/
theorem cell8_arrivals :
    iter 117 765243154 = 1 ∧ iter 174 6887188385 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 765243154 ↔ P 6887188385 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 765243154 ≠ iter k 6887188385 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2594: u = 675 + 2594*1024 = 2656931, B = 1530392338, arrivals 175/175. -/
theorem cell9_arrivals :
    iter 175 1530392338 = 1 ∧ iter 175 13773531041 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1530392338 ↔ P 13773531041 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 32, value 138046538. -/
theorem cell9_meet : iter 32 1530392338 = iter 32 13773531041 := by
  decide +kernel
/-- Cell 10 at j = 2594: u = 163 + 2594*2048 = 5312675, B = 3060100882, arrivals 57/195. -/
theorem cell10_arrivals :
    iter 57 3060100882 = 1 ∧ iter 195 27540907937 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3060100882 ↔ P 27540907937 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 194, value 2. -/
theorem cell10_meet : iter 194 3060100882 = iter 194 27540907937 := by
  decide +kernel
/-- Cell 11 at j = 2594: u = 1187 + 2594*4096 = 10626211, B = 6120697618, arrivals 196/196. -/
theorem cell11_arrivals :
    iter 196 6120697618 = 1 ∧ iter 196 55086278561 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6120697618 ↔ P 55086278561 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 53, value 15545558. -/
theorem cell11_meet : iter 53 6120697618 = iter 53 55086278561 := by
  decide +kernel
/-- Cell 12 at j = 2594: u = 7331 + 2594*8192 = 21257379, B = 12244250386, arrivals 243/243. -/
theorem cell12_arrivals :
    iter 243 12244250386 = 1 ∧ iter 243 110198253473 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12244250386 ↔ P 110198253473 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 52, value 62196734. -/
theorem cell12_meet : iter 52 12244250386 = iter 52 110198253473 := by
  decide +kernel
/-- Cell 13 at j = 2594: u = 3235 + 2594*16384 = 42503331, B = 24481918738, arrivals 244/206. -/
theorem cell13_arrivals :
    iter 244 24481918738 = 1 ∧ iter 206 220337268641 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24481918738 ↔ P 220337268641 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 243, value 2. -/
theorem cell13_meet : iter 243 24481918738 = iter 243 220337268641 := by
  decide +kernel
/-- Cell 14 at j = 2594: u = 11427 + 2594*32768 = 85011619, B = 48966692626, arrivals 207/180. -/
theorem cell14_arrivals :
    iter 207 48966692626 = 1 ∧ iter 180 440700233633 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 48966692626 ↔ P 440700233633 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 48966692626 ≠ iter k 440700233633 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2594: u = 27811 + 2594*131072 = 340028579, B = 195856461586, arrivals 125/182. -/
theorem cell16_arrivals :
    iter 125 195856461586 = 1 ∧ iter 182 1762708154273 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 195856461586 ↔ P 1762708154273 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 195856461586 ≠ iter k 1762708154273 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2594: u = 224419 + 2594*262144 = 680225955, B = 391810150162, arrivals 202/202. -/
theorem cell17_arrivals :
    iter 202 391810150162 = 1 ∧ iter 202 3526291351457 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 391810150162 ↔ P 3526291351457 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 101, value 36983. -/
theorem cell17_meet : iter 101 391810150162 = iter 101 3526291351457 := by
  decide +kernel
/-- Cell 18 at j = 2594: u = 93347 + 2594*524288 = 1360096419, B = 783415537426, arrivals 157/165. -/
theorem cell18_arrivals :
    iter 157 783415537426 = 1 ∧ iter 165 7050739836833 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 783415537426 ↔ P 7050739836833 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 164, value 2. -/
theorem cell18_meet : iter 164 783415537426 = iter 164 7050739836833 := by
  decide +kernel
/-- Cell 28 at j = 2594: u = 409824419 + 2594*452984832 = 1175452478627, B = 677060627689234, arrivals 219/219. -/
theorem cell28_arrivals :
    iter 219 677060627689234 = 1 ∧ iter 219 6093545649203105 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 677060627689234 ↔ P 6093545649203105 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 44, value 44731307207. -/
theorem cell28_meet : iter 44 677060627689234 = iter 44 6093545649203105 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 2594: [0, 1, 2, 4, 8, 14, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2988370 ≠ iter k 26895329 ∧
    iter k 5977234 ≠ iter k 53795105 ∧
    iter k 11957266 ≠ iter k 107615393 ∧
    iter k 47823634 ≠ iter k 430412705 ∧
    iter k 765243154 ≠ iter k 6887188385 ∧
    iter k 48966692626 ≠ iter k 440700233633 ∧
    iter k 195856461586 ≠ iter k 1762708154273 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell4_never_meet k, cell8_never_meet k, cell14_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ2594
