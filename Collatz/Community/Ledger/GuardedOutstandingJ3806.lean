set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3806.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3806, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3806 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3806.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3806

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










/-- Cell 0 at j = 3806: u = 0 + 3806*2 = 7612, B = 4384594, arrivals 114/46. -/
theorem cell0_arrivals :
    iter 114 4384594 = 1 ∧ iter 46 39461345 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4384594 ↔ P 39461345 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 113, value 2. -/
theorem cell0_meet : iter 113 4384594 = iter 113 39461345 := by
  decide +kernel
/-- Cell 1 at j = 3806: u = 1 + 3806*4 = 15225, B = 8769682, arrivals 131/131. -/
theorem cell1_arrivals :
    iter 131 8769682 = 1 ∧ iter 131 78927137 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8769682 ↔ P 78927137 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 66, value 17840. -/
theorem cell1_meet : iter 66 8769682 = iter 66 78927137 := by
  decide +kernel
/-- Cell 2 at j = 3806: u = 7 + 3806*8 = 30455, B = 17542162, arrivals 148/148. -/
theorem cell2_arrivals :
    iter 148 17542162 = 1 ∧ iter 148 157879457 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17542162 ↔ P 157879457 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 106, value 1019. -/
theorem cell2_meet : iter 106 17542162 = iter 106 157879457 := by
  decide +kernel
/-- Cell 3 at j = 3806: u = 11 + 3806*16 = 60907, B = 35082514, arrivals 117/187. -/
theorem cell3_arrivals :
    iter 117 35082514 = 1 ∧ iter 187 315742625 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35082514 ↔ P 315742625 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 186, value 2. -/
theorem cell3_meet : iter 186 35082514 = iter 186 315742625 := by
  decide +kernel
/-- Cell 4 at j = 3806: u = 19 + 3806*32 = 121811, B = 70163218, arrivals 161/104. -/
theorem cell4_arrivals :
    iter 161 70163218 = 1 ∧ iter 104 631468961 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 70163218 ↔ P 631468961 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 70163218 ≠ iter k 631468961 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3806: u = 3 + 3806*64 = 243587, B = 140306194, arrivals 135/170. -/
theorem cell5_arrivals :
    iter 135 140306194 = 1 ∧ iter 170 1262755745 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 140306194 ↔ P 1262755745 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 140306194 ≠ iter k 1262755745 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3806: u = 99 + 3806*128 = 487267, B = 280665874, arrivals 136/106. -/
theorem cell6_arrivals :
    iter 136 280665874 = 1 ∧ iter 106 2525992865 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 280665874 ↔ P 2525992865 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 135, value 2. -/
theorem cell6_meet : iter 135 280665874 = iter 135 2525992865 := by
  decide +kernel
/-- Cell 7 at j = 3806: u = 35 + 3806*256 = 974371, B = 561237778, arrivals 145/88. -/
theorem cell7_arrivals :
    iter 145 561237778 = 1 ∧ iter 88 5051140001 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 561237778 ↔ P 5051140001 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 561237778 ≠ iter k 5051140001 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 3806: u = 419 + 3806*512 = 1949091, B = 1122676498, arrivals 238/238. -/
theorem cell8_arrivals :
    iter 238 1122676498 = 1 ∧ iter 238 10104088481 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1122676498 ↔ P 10104088481 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 126443720. -/
theorem cell8_meet : iter 19 1122676498 = iter 19 10104088481 := by
  decide +kernel
/-- Cell 9 at j = 3806: u = 675 + 3806*1024 = 3898019, B = 2245259026, arrivals 166/193. -/
theorem cell9_arrivals :
    iter 166 2245259026 = 1 ∧ iter 193 20207331233 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2245259026 ↔ P 20207331233 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2245259026 ≠ iter k 20207331233 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3806: u = 163 + 3806*2048 = 7794851, B = 4489834258, arrivals 110/240. -/
theorem cell10_arrivals :
    iter 110 4489834258 = 1 ∧ iter 240 40408508321 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4489834258 ↔ P 40408508321 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 239, value 2. -/
theorem cell10_meet : iter 239 4489834258 = iter 239 40408508321 := by
  decide +kernel
/-- Cell 11 at j = 3806: u = 1187 + 3806*4096 = 15590563, B = 8980164370, arrivals 111/141. -/
theorem cell11_arrivals :
    iter 111 8980164370 = 1 ∧ iter 141 80821479329 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8980164370 ↔ P 80821479329 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 140, value 2. -/
theorem cell11_meet : iter 140 8980164370 = iter 140 80821479329 := by
  decide +kernel
/-- Cell 12 at j = 3806: u = 7331 + 3806*8192 = 31186083, B = 17963183890, arrivals 112/112. -/
theorem cell12_arrivals :
    iter 112 17963183890 = 1 ∧ iter 112 161668655009 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17963183890 ↔ P 161668655009 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 102, value 11. -/
theorem cell12_meet : iter 102 17963183890 = iter 102 161668655009 := by
  decide +kernel
/-- Cell 13 at j = 3806: u = 3235 + 3806*16384 = 62360739, B = 35919785746, arrivals 216/143. -/
theorem cell13_arrivals :
    iter 216 35919785746 = 1 ∧ iter 143 323278071713 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35919785746 ↔ P 323278071713 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 35919785746 ≠ iter k 323278071713 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3806: u = 11427 + 3806*32768 = 124726435, B = 71842426642, arrivals 255/144. -/
theorem cell14_arrivals :
    iter 255 71842426642 = 1 ∧ iter 144 646581839777 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 71842426642 ↔ P 646581839777 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 71842426642 ≠ iter k 646581839777 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3806: u = 27811 + 3806*131072 = 498887843, B = 287359397650, arrivals 219/219. -/
theorem cell16_arrivals :
    iter 219 287359397650 = 1 ∧ iter 219 2586234578849 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 287359397650 ↔ P 2586234578849 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 55, value 60820436. -/
theorem cell16_meet : iter 55 287359397650 = iter 55 2586234578849 := by
  decide +kernel
/-- Cell 17 at j = 3806: u = 224419 + 3806*262144 = 997944483, B = 574816022290, arrivals 201/220. -/
theorem cell17_arrivals :
    iter 201 574816022290 = 1 ∧ iter 220 5173344200609 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 574816022290 ↔ P 5173344200609 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 574816022290 ≠ iter k 5173344200609 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3806: u = 93347 + 3806*524288 = 1995533475, B = 1149427281682, arrivals 259/221. -/
theorem cell18_arrivals :
    iter 259 1149427281682 = 1 ∧ iter 221 10344845535137 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1149427281682 ↔ P 10344845535137 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 258, value 2. -/
theorem cell18_meet : iter 258 1149427281682 = iter 258 10344845535137 := by
  decide +kernel
/-- Cell 28 at j = 3806: u = 409824419 + 3806*452984832 = 1724470095011, B = 993294774726418, arrivals 207/207. -/
theorem cell28_arrivals :
    iter 207 993294774726418 = 1 ∧ iter 207 8939652972537761 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 993294774726418 ↔ P 8939652972537761 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 85, value 8428348262. -/
theorem cell28_meet : iter 85 993294774726418 = iter 85 8939652972537761 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 3806: [4, 5, 7, 9, 13, 14, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 70163218 ≠ iter k 631468961 ∧
    iter k 140306194 ≠ iter k 1262755745 ∧
    iter k 561237778 ≠ iter k 5051140001 ∧
    iter k 2245259026 ≠ iter k 20207331233 ∧
    iter k 35919785746 ≠ iter k 323278071713 ∧
    iter k 71842426642 ≠ iter k 646581839777 ∧
    iter k 574816022290 ≠ iter k 5173344200609 :=
  ⟨cell4_never_meet k, cell5_never_meet k, cell7_never_meet k, cell9_never_meet k, cell13_never_meet k, cell14_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ3806
