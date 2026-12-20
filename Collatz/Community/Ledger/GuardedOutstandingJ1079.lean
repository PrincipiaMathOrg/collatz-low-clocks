set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1079.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1079, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1079 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1079.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1079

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










/-- Cell 0 at j = 1079: u = 0 + 1079*2 = 2158, B = 1243090, arrivals 133/76. -/
theorem cell0_arrivals :
    iter 133 1243090 = 1 ∧ iter 76 11187809 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1243090 ↔ P 11187809 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1243090 ≠ iter k 11187809 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1079: u = 1 + 1079*4 = 4317, B = 2486674, arrivals 50/96. -/
theorem cell1_arrivals :
    iter 50 2486674 = 1 ∧ iter 96 22380065 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2486674 ↔ P 22380065 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 95, value 2. -/
theorem cell1_meet : iter 95 2486674 = iter 95 22380065 := by
  decide +kernel
/-- Cell 2 at j = 1079: u = 7 + 1079*8 = 8639, B = 4976146, arrivals 154/78. -/
theorem cell2_arrivals :
    iter 154 4976146 = 1 ∧ iter 78 44785313 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4976146 ↔ P 44785313 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 153, value 2. -/
theorem cell2_meet : iter 153 4976146 = iter 153 44785313 := by
  decide +kernel
/-- Cell 3 at j = 1079: u = 11 + 1079*16 = 17275, B = 9950482, arrivals 109/247. -/
theorem cell3_arrivals :
    iter 109 9950482 = 1 ∧ iter 247 89554337 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9950482 ↔ P 89554337 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 246, value 2. -/
theorem cell3_meet : iter 246 9950482 = iter 246 89554337 := by
  decide +kernel
/-- Cell 4 at j = 1079: u = 19 + 1079*32 = 34547, B = 19899154, arrivals 80/248. -/
theorem cell4_arrivals :
    iter 80 19899154 = 1 ∧ iter 248 179092385 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19899154 ↔ P 179092385 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 247, value 2. -/
theorem cell4_meet : iter 247 19899154 = iter 247 179092385 := by
  decide +kernel
/-- Cell 5 at j = 1079: u = 3 + 1079*64 = 69059, B = 39778066, arrivals 138/203. -/
theorem cell5_arrivals :
    iter 138 39778066 = 1 ∧ iter 203 358002593 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39778066 ↔ P 358002593 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 39778066 ≠ iter k 358002593 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1079: u = 99 + 1079*128 = 138211, B = 79609618, arrivals 204/139. -/
theorem cell6_arrivals :
    iter 204 79609618 = 1 ∧ iter 139 716486561 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 79609618 ↔ P 716486561 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 79609618 ≠ iter k 716486561 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1079: u = 35 + 1079*256 = 276259, B = 159125266, arrivals 102/140. -/
theorem cell7_arrivals :
    iter 102 159125266 = 1 ∧ iter 140 1432127393 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 159125266 ↔ P 1432127393 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 139, value 2. -/
theorem cell7_meet : iter 139 159125266 = iter 139 1432127393 := by
  decide +kernel
/-- Cell 8 at j = 1079: u = 419 + 1079*512 = 552867, B = 318451474, arrivals 103/103. -/
theorem cell8_arrivals :
    iter 103 318451474 = 1 ∧ iter 103 2866063265 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 318451474 ↔ P 2866063265 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 24, value 10087382. -/
theorem cell8_meet : iter 24 318451474 = iter 24 2866063265 := by
  decide +kernel
/-- Cell 9 at j = 1079: u = 675 + 1079*1024 = 1105571, B = 636808978, arrivals 69/69. -/
theorem cell9_arrivals :
    iter 69 636808978 = 1 ∧ iter 69 5731280801 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 636808978 ↔ P 5731280801 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 24, value 6723929. -/
theorem cell9_meet : iter 24 636808978 = iter 24 5731280801 := by
  decide +kernel
/-- Cell 10 at j = 1079: u = 163 + 1079*2048 = 2209955, B = 1272934162, arrivals 86/208. -/
theorem cell10_arrivals :
    iter 86 1272934162 = 1 ∧ iter 208 11456407457 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1272934162 ↔ P 11456407457 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 207, value 2. -/
theorem cell10_meet : iter 207 1272934162 = iter 207 11456407457 := by
  decide +kernel
/-- Cell 11 at j = 1079: u = 1187 + 1079*4096 = 4420771, B = 2546364178, arrivals 136/136. -/
theorem cell11_arrivals :
    iter 136 2546364178 = 1 ∧ iter 136 22917277601 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2546364178 ↔ P 22917277601 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 36, value 43066991. -/
theorem cell11_meet : iter 36 2546364178 = iter 36 22917277601 := by
  decide +kernel
/-- Cell 12 at j = 1079: u = 7331 + 1079*8192 = 8846499, B = 5095583506, arrivals 118/191. -/
theorem cell12_arrivals :
    iter 118 5095583506 = 1 ∧ iter 191 45860251553 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5095583506 ↔ P 45860251553 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 5095583506 ≠ iter k 45860251553 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1079: u = 3235 + 1079*16384 = 17681571, B = 10184584978, arrivals 173/165. -/
theorem cell13_arrivals :
    iter 173 10184584978 = 1 ∧ iter 165 91661264801 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10184584978 ↔ P 91661264801 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 172, value 2. -/
theorem cell13_meet : iter 172 10184584978 = iter 172 91661264801 := by
  decide +kernel
/-- Cell 14 at j = 1079: u = 11427 + 1079*32768 = 35368099, B = 20372025106, arrivals 193/174. -/
theorem cell14_arrivals :
    iter 193 20372025106 = 1 ∧ iter 174 183348225953 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20372025106 ↔ P 183348225953 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 20372025106 ≠ iter k 183348225953 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1079: u = 27811 + 1079*131072 = 141454499, B = 81477791506, arrivals 190/190. -/
theorem cell16_arrivals :
    iter 190 81477791506 = 1 ∧ iter 190 733300123553 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 81477791506 ↔ P 733300123553 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 43, value 96893759. -/
theorem cell16_meet : iter 43 81477791506 = iter 43 733300123553 := by
  decide +kernel
/-- Cell 17 at j = 1079: u = 224419 + 1079*262144 = 283077795, B = 163052810002, arrivals 196/196. -/
theorem cell17_arrivals :
    iter 196 163052810002 = 1 ∧ iter 196 1467475290017 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 163052810002 ↔ P 1467475290017 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 121, value 290. -/
theorem cell17_meet : iter 121 163052810002 = iter 121 1467475290017 := by
  decide +kernel
/-- Cell 18 at j = 1079: u = 93347 + 1079*524288 = 565800099, B = 325900857106, arrivals 132/140. -/
theorem cell18_arrivals :
    iter 132 325900857106 = 1 ∧ iter 140 2933107713953 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 325900857106 ↔ P 2933107713953 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 139, value 2. -/
theorem cell18_meet : iter 139 325900857106 = iter 139 2933107713953 := by
  decide +kernel
/-- Cell 28 at j = 1079: u = 409824419 + 1079*452984832 = 489180458147, B = 281767943892754, arrivals 229/248. -/
theorem cell28_arrivals :
    iter 229 281767943892754 = 1 ∧ iter 248 2535911495034785 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 281767943892754 ↔ P 2535911495034785 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 281767943892754 ≠ iter k 2535911495034785 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 6 opposite-parity cells at j = 1079: [0, 5, 6, 12, 14, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1243090 ≠ iter k 11187809 ∧
    iter k 39778066 ≠ iter k 358002593 ∧
    iter k 79609618 ≠ iter k 716486561 ∧
    iter k 5095583506 ≠ iter k 45860251553 ∧
    iter k 20372025106 ≠ iter k 183348225953 ∧
    iter k 281767943892754 ≠ iter k 2535911495034785 :=
  ⟨cell0_never_meet k, cell5_never_meet k, cell6_never_meet k, cell12_never_meet k, cell14_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1079
