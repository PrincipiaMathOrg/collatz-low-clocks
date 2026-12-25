set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2167.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2167, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2167 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2167.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2167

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










/-- Cell 0 at j = 2167: u = 0 + 2167*2 = 4334, B = 2496466, arrivals 123/180. -/
theorem cell0_arrivals :
    iter 123 2496466 = 1 ∧ iter 180 22468193 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2496466 ↔ P 22468193 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2496466 ≠ iter k 22468193 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2167: u = 1 + 2167*4 = 8669, B = 4993426, arrivals 92/92. -/
theorem cell1_arrivals :
    iter 92 4993426 = 1 ∧ iter 92 44940833 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4993426 ↔ P 44940833 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 67, value 1694. -/
theorem cell1_meet : iter 67 4993426 = iter 67 44940833 := by
  decide +kernel
/-- Cell 2 at j = 2167: u = 7 + 2167*8 = 17343, B = 9989650, arrivals 93/109. -/
theorem cell2_arrivals :
    iter 93 9989650 = 1 ∧ iter 109 89906849 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9989650 ↔ P 89906849 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 108, value 2. -/
theorem cell2_meet : iter 108 9989650 = iter 108 89906849 := by
  decide +kernel
/-- Cell 3 at j = 2167: u = 11 + 2167*16 = 34683, B = 19977490, arrivals 94/94. -/
theorem cell3_arrivals :
    iter 94 19977490 = 1 ∧ iter 94 179797409 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19977490 ↔ P 179797409 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 76, value 1073. -/
theorem cell3_meet : iter 76 19977490 = iter 76 179797409 := by
  decide +kernel
/-- Cell 4 at j = 2167: u = 19 + 2167*32 = 69363, B = 39953170, arrivals 184/111. -/
theorem cell4_arrivals :
    iter 184 39953170 = 1 ∧ iter 111 359578529 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39953170 ↔ P 359578529 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 39953170 ≠ iter k 359578529 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2167: u = 3 + 2167*64 = 138691, B = 79886098, arrivals 185/185. -/
theorem cell5_arrivals :
    iter 185 79886098 = 1 ∧ iter 185 718974881 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 79886098 ↔ P 718974881 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 61, value 64199. -/
theorem cell5_meet : iter 61 79886098 = iter 61 718974881 := by
  decide +kernel
/-- Cell 6 at j = 2167: u = 99 + 2167*128 = 277475, B = 159825682, arrivals 186/186. -/
theorem cell6_arrivals :
    iter 186 159825682 = 1 ∧ iter 186 1438431137 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 159825682 ↔ P 1438431137 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 26, value 34173191. -/
theorem cell6_meet : iter 26 159825682 = iter 26 1438431137 := by
  decide +kernel
/-- Cell 7 at j = 2167: u = 35 + 2167*256 = 554787, B = 319557394, arrivals 114/187. -/
theorem cell7_arrivals :
    iter 114 319557394 = 1 ∧ iter 187 2876016545 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 319557394 ↔ P 2876016545 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 319557394 ≠ iter k 2876016545 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 2167: u = 419 + 2167*512 = 1109923, B = 639315730, arrivals 188/188. -/
theorem cell8_arrivals :
    iter 188 639315730 = 1 ∧ iter 188 5753841569 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 639315730 ↔ P 5753841569 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 23, value 13500794. -/
theorem cell8_meet : iter 23 639315730 = iter 23 5753841569 := by
  decide +kernel
/-- Cell 9 at j = 2167: u = 675 + 2167*1024 = 2219683, B = 1278537490, arrivals 100/216. -/
theorem cell9_arrivals :
    iter 100 1278537490 = 1 ∧ iter 216 11506837409 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1278537490 ↔ P 11506837409 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 215, value 2. -/
theorem cell9_meet : iter 215 1278537490 = iter 215 11506837409 := by
  decide +kernel
/-- Cell 10 at j = 2167: u = 163 + 2167*2048 = 4438179, B = 2556391186, arrivals 101/133. -/
theorem cell10_arrivals :
    iter 101 2556391186 = 1 ∧ iter 133 23007520673 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2556391186 ↔ P 23007520673 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 132, value 2. -/
theorem cell10_meet : iter 132 2556391186 = iter 132 23007520673 := by
  decide +kernel
/-- Cell 11 at j = 2167: u = 1187 + 2167*4096 = 8877219, B = 5113278226, arrivals 153/118. -/
theorem cell11_arrivals :
    iter 153 5113278226 = 1 ∧ iter 118 46019504033 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5113278226 ↔ P 46019504033 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 5113278226 ≠ iter k 46019504033 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2167: u = 7331 + 2167*8192 = 17759395, B = 10229411602, arrivals 211/192. -/
theorem cell12_arrivals :
    iter 211 10229411602 = 1 ∧ iter 192 92064704417 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10229411602 ↔ P 92064704417 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 10229411602 ≠ iter k 92064704417 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2167: u = 3235 + 2167*16384 = 35507363, B = 20452241170, arrivals 139/155. -/
theorem cell13_arrivals :
    iter 139 20452241170 = 1 ∧ iter 155 184070170529 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20452241170 ↔ P 184070170529 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 154, value 2. -/
theorem cell13_meet : iter 154 20452241170 = iter 154 184070170529 := by
  decide +kernel
/-- Cell 14 at j = 2167: u = 11427 + 2167*32768 = 71019683, B = 40907337490, arrivals 316/175. -/
theorem cell14_arrivals :
    iter 316 40907337490 = 1 ∧ iter 175 368166037409 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 40907337490 ↔ P 368166037409 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 40907337490 ≠ iter k 368166037409 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2167: u = 27811 + 2167*131072 = 284060835, B = 163619041042, arrivals 107/139. -/
theorem cell16_arrivals :
    iter 107 163619041042 = 1 ∧ iter 139 1472571369377 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 163619041042 ↔ P 1472571369377 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 138, value 2. -/
theorem cell16_meet : iter 138 163619041042 = iter 138 1472571369377 := by
  decide +kernel
/-- Cell 17 at j = 2167: u = 224419 + 2167*262144 = 568290467, B = 327335309074, arrivals 108/178. -/
theorem cell17_arrivals :
    iter 108 327335309074 = 1 ∧ iter 178 2946017781665 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 327335309074 ↔ P 2946017781665 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 177, value 2. -/
theorem cell17_meet : iter 177 327335309074 = iter 177 2946017781665 := by
  decide +kernel
/-- Cell 18 at j = 2167: u = 93347 + 2167*524288 = 1136225443, B = 654465855250, arrivals 109/109. -/
theorem cell18_arrivals :
    iter 109 654465855250 = 1 ∧ iter 109 5890192697249 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 654465855250 ↔ P 5890192697249 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 49, value 36482519. -/
theorem cell18_meet : iter 49 654465855250 = iter 49 5890192697249 := by
  decide +kernel
/-- Cell 28 at j = 2167: u = 409824419 + 2167*452984832 = 982027955363, B = 565648102289170, arrivals 214/146. -/
theorem cell28_arrivals :
    iter 214 565648102289170 = 1 ∧ iter 146 5090832920602529 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 565648102289170 ↔ P 5090832920602529 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 213, value 2. -/
theorem cell28_meet : iter 213 565648102289170 = iter 213 5090832920602529 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 2167: [0, 4, 7, 11, 12, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2496466 ≠ iter k 22468193 ∧
    iter k 39953170 ≠ iter k 359578529 ∧
    iter k 319557394 ≠ iter k 2876016545 ∧
    iter k 5113278226 ≠ iter k 46019504033 ∧
    iter k 10229411602 ≠ iter k 92064704417 ∧
    iter k 40907337490 ≠ iter k 368166037409 :=
  ⟨cell0_never_meet k, cell4_never_meet k, cell7_never_meet k, cell11_never_meet k, cell12_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ2167
