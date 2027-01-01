set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3700.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3700, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3700 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3700.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3700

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










/-- Cell 0 at j = 3700: u = 0 + 3700*2 = 7400, B = 4262482, arrivals 157/176. -/
theorem cell0_arrivals :
    iter 157 4262482 = 1 ∧ iter 176 38362337 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4262482 ↔ P 38362337 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4262482 ≠ iter k 38362337 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3700: u = 1 + 3700*4 = 14801, B = 8525458, arrivals 131/169. -/
theorem cell1_arrivals :
    iter 131 8525458 = 1 ∧ iter 169 76729121 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8525458 ↔ P 76729121 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 168, value 2. -/
theorem cell1_meet : iter 168 8525458 = iter 168 76729121 := by
  decide +kernel
/-- Cell 2 at j = 3700: u = 7 + 3700*8 = 29607, B = 17053714, arrivals 86/170. -/
theorem cell2_arrivals :
    iter 86 17053714 = 1 ∧ iter 170 153483425 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17053714 ↔ P 153483425 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 169, value 2. -/
theorem cell2_meet : iter 169 17053714 = iter 169 153483425 := by
  decide +kernel
/-- Cell 3 at j = 3700: u = 11 + 3700*16 = 59211, B = 34105618, arrivals 87/87. -/
theorem cell3_arrivals :
    iter 87 34105618 = 1 ∧ iter 87 306950561 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34105618 ↔ P 306950561 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 34, value 2307332. -/
theorem cell3_meet : iter 34 34105618 = iter 34 306950561 := by
  decide +kernel
/-- Cell 4 at j = 3700: u = 19 + 3700*32 = 118419, B = 68209426, arrivals 88/88. -/
theorem cell4_arrivals :
    iter 88 68209426 = 1 ∧ iter 88 613884833 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 68209426 ↔ P 613884833 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 60, value 4061. -/
theorem cell4_meet : iter 60 68209426 = iter 60 613884833 := by
  decide +kernel
/-- Cell 5 at j = 3700: u = 3 + 3700*64 = 236803, B = 136398610, arrivals 157/105. -/
theorem cell5_arrivals :
    iter 157 136398610 = 1 ∧ iter 105 1227587489 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 136398610 ↔ P 1227587489 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 156, value 2. -/
theorem cell5_meet : iter 156 136398610 = iter 156 1227587489 := by
  decide +kernel
/-- Cell 6 at j = 3700: u = 99 + 3700*128 = 473699, B = 272850706, arrivals 136/163. -/
theorem cell6_arrivals :
    iter 136 272850706 = 1 ∧ iter 163 2455656353 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 272850706 ↔ P 2455656353 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 272850706 ≠ iter k 2455656353 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3700: u = 35 + 3700*256 = 947235, B = 545607442, arrivals 91/91. -/
theorem cell7_arrivals :
    iter 91 545607442 = 1 ∧ iter 91 4910466977 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 545607442 ↔ P 4910466977 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 54622352. -/
theorem cell7_meet : iter 16 545607442 = iter 16 4910466977 := by
  decide +kernel
/-- Cell 8 at j = 3700: u = 419 + 3700*512 = 1894819, B = 1091415826, arrivals 241/165. -/
theorem cell8_arrivals :
    iter 241 1091415826 = 1 ∧ iter 165 9822742433 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1091415826 ↔ P 9822742433 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 240, value 2. -/
theorem cell8_meet : iter 240 1091415826 = iter 240 9822742433 := by
  decide +kernel
/-- Cell 9 at j = 3700: u = 675 + 3700*1024 = 3789475, B = 2182737682, arrivals 250/196. -/
theorem cell9_arrivals :
    iter 250 2182737682 = 1 ∧ iter 196 19644639137 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2182737682 ↔ P 19644639137 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 249, value 2. -/
theorem cell9_meet : iter 249 2182737682 = iter 249 19644639137 := by
  decide +kernel
/-- Cell 10 at j = 3700: u = 163 + 3700*2048 = 7577763, B = 4364791570, arrivals 167/162. -/
theorem cell10_arrivals :
    iter 167 4364791570 = 1 ∧ iter 162 39283124129 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4364791570 ↔ P 39283124129 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4364791570 ≠ iter k 39283124129 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3700: u = 1187 + 3700*4096 = 15156387, B = 8730078994, arrivals 79/79. -/
theorem cell11_arrivals :
    iter 79 8730078994 = 1 ∧ iter 79 78570710945 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8730078994 ↔ P 78570710945 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 24, value 92179019. -/
theorem cell11_meet : iter 24 8730078994 = iter 24 78570710945 := by
  decide +kernel
/-- Cell 12 at j = 3700: u = 7331 + 3700*8192 = 30317731, B = 17463013138, arrivals 96/180. -/
theorem cell12_arrivals :
    iter 96 17463013138 = 1 ∧ iter 180 157167118241 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17463013138 ↔ P 157167118241 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 179, value 2. -/
theorem cell12_meet : iter 179 17463013138 = iter 179 157167118241 := by
  decide +kernel
/-- Cell 13 at j = 3700: u = 3235 + 3700*16384 = 60624035, B = 34919444242, arrivals 162/235. -/
theorem cell13_arrivals :
    iter 162 34919444242 = 1 ∧ iter 235 314274998177 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34919444242 ↔ P 314274998177 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 34919444242 ≠ iter k 314274998177 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3700: u = 11427 + 3700*32768 = 121253027, B = 69841743634, arrivals 98/182. -/
theorem cell14_arrivals :
    iter 98 69841743634 = 1 ∧ iter 182 628575692705 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 69841743634 ↔ P 628575692705 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 181, value 2. -/
theorem cell14_meet : iter 181 69841743634 = iter 181 628575692705 := by
  decide +kernel
/-- Cell 16 at j = 3700: u = 27811 + 3700*131072 = 484994211, B = 279356665618, arrivals 165/165. -/
theorem cell16_arrivals :
    iter 165 279356665618 = 1 ∧ iter 165 2514209990561 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 279356665618 ↔ P 2514209990561 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 39, value 196866488. -/
theorem cell16_meet : iter 39 279356665618 = iter 39 2514209990561 := by
  decide +kernel
/-- Cell 17 at j = 3700: u = 224419 + 3700*262144 = 970157219, B = 558810558226, arrivals 101/101. -/
theorem cell17_arrivals :
    iter 101 558810558226 = 1 ∧ iter 101 5029295024033 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 558810558226 ↔ P 5029295024033 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 68, value 129944. -/
theorem cell17_meet : iter 68 558810558226 = iter 68 5029295024033 := by
  decide +kernel
/-- Cell 18 at j = 3700: u = 93347 + 3700*524288 = 1939958947, B = 1117416353554, arrivals 118/259. -/
theorem cell18_arrivals :
    iter 118 1117416353554 = 1 ∧ iter 259 10056747181985 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1117416353554 ↔ P 10056747181985 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1117416353554 ≠ iter k 10056747181985 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3700: u = 409824419 + 3700*452984832 = 1676453702819, B = 965637332823826, arrivals 180/191. -/
theorem cell28_arrivals :
    iter 180 965637332823826 = 1 ∧ iter 191 8690735995414433 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 965637332823826 ↔ P 8690735995414433 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 965637332823826 ≠ iter k 8690735995414433 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 6 opposite-parity cells at j = 3700: [0, 6, 10, 13, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4262482 ≠ iter k 38362337 ∧
    iter k 272850706 ≠ iter k 2455656353 ∧
    iter k 4364791570 ≠ iter k 39283124129 ∧
    iter k 34919444242 ≠ iter k 314274998177 ∧
    iter k 1117416353554 ≠ iter k 10056747181985 ∧
    iter k 965637332823826 ≠ iter k 8690735995414433 :=
  ⟨cell0_never_meet k, cell6_never_meet k, cell10_never_meet k, cell13_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3700
