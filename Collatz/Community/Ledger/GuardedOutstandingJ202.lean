set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 202.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 202, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 202 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 202.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ202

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










/-- Cell 0 at j = 202: u = 0 + 202*2 = 404, B = 232786, arrivals 118/118. -/
theorem cell0_arrivals :
    iter 118 232786 = 1 ∧ iter 118 2095073 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 232786 ↔ P 2095073 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 95, value 344. -/
theorem cell0_meet : iter 95 232786 = iter 95 2095073 := by
  decide +kernel
/-- Cell 1 at j = 202: u = 1 + 202*4 = 809, B = 466066, arrivals 73/73. -/
theorem cell1_arrivals :
    iter 73 466066 = 1 ∧ iter 73 4194593 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 466066 ↔ P 4194593 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 46, value 209. -/
theorem cell1_meet : iter 46 466066 = iter 46 4194593 := by
  decide +kernel
/-- Cell 2 at j = 202: u = 7 + 202*8 = 1623, B = 934930, arrivals 39/158. -/
theorem cell2_arrivals :
    iter 39 934930 = 1 ∧ iter 158 8414369 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 934930 ↔ P 8414369 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 934930 ≠ iter k 8414369 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 202: u = 11 + 202*16 = 3243, B = 1868050, arrivals 67/216. -/
theorem cell3_arrivals :
    iter 67 1868050 = 1 ∧ iter 216 16812449 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1868050 ↔ P 16812449 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 1868050 ≠ iter k 16812449 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 202: u = 19 + 202*32 = 6483, B = 3734290, arrivals 76/160. -/
theorem cell4_arrivals :
    iter 76 3734290 = 1 ∧ iter 160 33608609 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3734290 ↔ P 33608609 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 159, value 2. -/
theorem cell4_meet : iter 159 3734290 = iter 159 33608609 := by
  decide +kernel
/-- Cell 5 at j = 202: u = 3 + 202*64 = 12931, B = 7448338, arrivals 96/123. -/
theorem cell5_arrivals :
    iter 96 7448338 = 1 ∧ iter 123 67035041 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7448338 ↔ P 67035041 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 7448338 ≠ iter k 67035041 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 202: u = 99 + 202*128 = 25955, B = 14950162, arrivals 92/154. -/
theorem cell6_arrivals :
    iter 92 14950162 = 1 ∧ iter 154 134551457 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14950162 ↔ P 134551457 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 153, value 2. -/
theorem cell6_meet : iter 153 14950162 = iter 153 134551457 := by
  decide +kernel
/-- Cell 7 at j = 202: u = 35 + 202*256 = 51747, B = 29806354, arrivals 109/109. -/
theorem cell7_arrivals :
    iter 109 29806354 = 1 ∧ iter 109 268257185 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29806354 ↔ P 268257185 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 25, value 472079. -/
theorem cell7_meet : iter 25 29806354 = iter 25 268257185 := by
  decide +kernel
/-- Cell 8 at j = 202: u = 419 + 202*512 = 103843, B = 59813650, arrivals 110/164. -/
theorem cell8_arrivals :
    iter 110 59813650 = 1 ∧ iter 164 538322849 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 59813650 ↔ P 538322849 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 163, value 2. -/
theorem cell8_meet : iter 163 59813650 = iter 163 538322849 := by
  decide +kernel
/-- Cell 9 at j = 202: u = 675 + 202*1024 = 207523, B = 119533330, arrivals 95/100. -/
theorem cell9_arrivals :
    iter 95 119533330 = 1 ∧ iter 100 1075799969 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 119533330 ↔ P 1075799969 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 119533330 ≠ iter k 1075799969 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 202: u = 163 + 202*2048 = 413859, B = 238382866, arrivals 131/101. -/
theorem cell10_arrivals :
    iter 131 238382866 = 1 ∧ iter 101 2145445793 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 238382866 ↔ P 2145445793 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 130, value 2. -/
theorem cell10_meet : iter 130 238382866 = iter 130 2145445793 := by
  decide +kernel
/-- Cell 11 at j = 202: u = 1187 + 202*4096 = 828579, B = 477261586, arrivals 186/140. -/
theorem cell11_arrivals :
    iter 186 477261586 = 1 ∧ iter 140 4295354273 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 477261586 ↔ P 4295354273 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 185, value 2. -/
theorem cell11_meet : iter 185 477261586 = iter 185 4295354273 := by
  decide +kernel
/-- Cell 12 at j = 202: u = 7331 + 202*8192 = 1662115, B = 957378322, arrivals 168/149. -/
theorem cell12_arrivals :
    iter 168 957378322 = 1 ∧ iter 149 8616404897 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 957378322 ↔ P 8616404897 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 957378322 ≠ iter k 8616404897 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 202: u = 3235 + 202*16384 = 3312803, B = 1908174610, arrivals 131/150. -/
theorem cell13_arrivals :
    iter 131 1908174610 = 1 ∧ iter 150 17173571489 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1908174610 ↔ P 17173571489 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 1908174610 ≠ iter k 17173571489 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 202: u = 11427 + 202*32768 = 6630563, B = 3819204370, arrivals 170/135. -/
theorem cell14_arrivals :
    iter 170 3819204370 = 1 ∧ iter 135 34372839329 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3819204370 ↔ P 34372839329 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 3819204370 ≠ iter k 34372839329 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 202: u = 27811 + 202*131072 = 26504355, B = 15266508562, arrivals 248/248. -/
theorem cell16_arrivals :
    iter 248 15266508562 = 1 ∧ iter 248 137398577057 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15266508562 ↔ P 137398577057 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 87, value 2623187. -/
theorem cell16_meet : iter 87 15266508562 = iter 87 137398577057 := by
  decide +kernel
/-- Cell 17 at j = 202: u = 224419 + 202*262144 = 53177507, B = 30630244114, arrivals 165/135. -/
theorem cell17_arrivals :
    iter 165 30630244114 = 1 ∧ iter 135 275672197025 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30630244114 ↔ P 275672197025 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 164, value 2. -/
theorem cell17_meet : iter 164 30630244114 = iter 164 275672197025 := by
  decide +kernel
/-- Cell 18 at j = 202: u = 93347 + 202*524288 = 105999523, B = 61055725330, arrivals 174/212. -/
theorem cell18_arrivals :
    iter 174 61055725330 = 1 ∧ iter 212 549501527969 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 61055725330 ↔ P 549501527969 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 211, value 2. -/
theorem cell18_meet : iter 211 61055725330 = iter 211 549501527969 := by
  decide +kernel
/-- Cell 28 at j = 202: u = 409824419 + 202*452984832 = 91912760483, B = 52941750038290, arrivals 160/152. -/
theorem cell28_arrivals :
    iter 160 52941750038290 = 1 ∧ iter 152 476475750344609 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 52941750038290 ↔ P 476475750344609 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 159, value 2. -/
theorem cell28_meet : iter 159 52941750038290 = iter 159 476475750344609 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 202: [2, 3, 5, 9, 12, 13, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 934930 ≠ iter k 8414369 ∧
    iter k 1868050 ≠ iter k 16812449 ∧
    iter k 7448338 ≠ iter k 67035041 ∧
    iter k 119533330 ≠ iter k 1075799969 ∧
    iter k 957378322 ≠ iter k 8616404897 ∧
    iter k 1908174610 ≠ iter k 17173571489 ∧
    iter k 3819204370 ≠ iter k 34372839329 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell5_never_meet k, cell9_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ202
