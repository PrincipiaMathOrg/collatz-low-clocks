set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2804.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2804, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2804 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2804.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2804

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










/-- Cell 0 at j = 2804: u = 0 + 2804*2 = 5608, B = 3230290, arrivals 109/117. -/
theorem cell0_arrivals :
    iter 109 3230290 = 1 ∧ iter 117 29072609 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3230290 ↔ P 29072609 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 116, value 2. -/
theorem cell0_meet : iter 116 3230290 = iter 116 29072609 := by
  decide +kernel
/-- Cell 1 at j = 2804: u = 1 + 2804*4 = 11217, B = 6461074, arrivals 202/137. -/
theorem cell1_arrivals :
    iter 202 6461074 = 1 ∧ iter 137 58149665 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6461074 ↔ P 58149665 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 6461074 ≠ iter k 58149665 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2804: u = 7 + 2804*8 = 22439, B = 12924946, arrivals 81/138. -/
theorem cell2_arrivals :
    iter 81 12924946 = 1 ∧ iter 138 116324513 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12924946 ↔ P 116324513 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 12924946 ≠ iter k 116324513 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2804: u = 11 + 2804*16 = 44875, B = 25848082, arrivals 101/158. -/
theorem cell3_arrivals :
    iter 101 25848082 = 1 ∧ iter 158 232632737 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25848082 ↔ P 232632737 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 25848082 ≠ iter k 232632737 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2804: u = 19 + 2804*32 = 89747, B = 51694354, arrivals 113/83. -/
theorem cell4_arrivals :
    iter 113 51694354 = 1 ∧ iter 83 465249185 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 51694354 ↔ P 465249185 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 112, value 2. -/
theorem cell4_meet : iter 112 51694354 = iter 112 465249185 := by
  decide +kernel
/-- Cell 5 at j = 2804: u = 3 + 2804*64 = 179459, B = 103368466, arrivals 263/114. -/
theorem cell5_arrivals :
    iter 263 103368466 = 1 ∧ iter 114 930316193 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 103368466 ↔ P 930316193 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 103368466 ≠ iter k 930316193 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2804: u = 99 + 2804*128 = 359011, B = 206790418, arrivals 77/123. -/
theorem cell6_arrivals :
    iter 77 206790418 = 1 ∧ iter 123 1861113761 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 206790418 ↔ P 1861113761 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 122, value 2. -/
theorem cell6_meet : iter 122 206790418 = iter 122 1861113761 := by
  decide +kernel
/-- Cell 7 at j = 2804: u = 35 + 2804*256 = 717859, B = 413486866, arrivals 162/162. -/
theorem cell7_arrivals :
    iter 162 413486866 = 1 ∧ iter 162 3721381793 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 413486866 ↔ P 3721381793 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 41395376. -/
theorem cell7_meet : iter 16 413486866 = iter 16 3721381793 := by
  decide +kernel
/-- Cell 8 at j = 2804: u = 419 + 2804*512 = 1436067, B = 827174674, arrivals 247/117. -/
theorem cell8_arrivals :
    iter 247 827174674 = 1 ∧ iter 117 7444572065 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 827174674 ↔ P 7444572065 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 246, value 2. -/
theorem cell8_meet : iter 246 827174674 = iter 246 7444572065 := by
  decide +kernel
/-- Cell 9 at j = 2804: u = 675 + 2804*1024 = 2871971, B = 1654255378, arrivals 91/107. -/
theorem cell9_arrivals :
    iter 91 1654255378 = 1 ∧ iter 107 14888298401 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1654255378 ↔ P 14888298401 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 106, value 2. -/
theorem cell9_meet : iter 106 1654255378 = iter 106 14888298401 := by
  decide +kernel
/-- Cell 10 at j = 2804: u = 163 + 2804*2048 = 5742755, B = 3307826962, arrivals 225/127. -/
theorem cell10_arrivals :
    iter 225 3307826962 = 1 ∧ iter 127 29770442657 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3307826962 ↔ P 29770442657 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 224, value 2. -/
theorem cell10_meet : iter 224 3307826962 = iter 224 29770442657 := by
  decide +kernel
/-- Cell 11 at j = 2804: u = 1187 + 2804*4096 = 11486371, B = 6616149778, arrivals 82/82. -/
theorem cell11_arrivals :
    iter 82 6616149778 = 1 ∧ iter 82 59545348001 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6616149778 ↔ P 59545348001 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 24, value 69858497. -/
theorem cell11_meet : iter 24 6616149778 = iter 24 59545348001 := by
  decide +kernel
/-- Cell 12 at j = 2804: u = 7331 + 2804*8192 = 22977699, B = 13235154706, arrivals 91/251. -/
theorem cell12_arrivals :
    iter 91 13235154706 = 1 ∧ iter 251 119116392353 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13235154706 ↔ P 119116392353 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 250, value 2. -/
theorem cell12_meet : iter 250 13235154706 = iter 250 119116392353 := by
  decide +kernel
/-- Cell 13 at j = 2804: u = 3235 + 2804*16384 = 45943971, B = 26463727378, arrivals 206/228. -/
theorem cell13_arrivals :
    iter 206 26463727378 = 1 ∧ iter 228 238173546401 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26463727378 ↔ P 238173546401 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 227, value 2. -/
theorem cell13_meet : iter 227 26463727378 = iter 227 238173546401 := by
  decide +kernel
/-- Cell 14 at j = 2804: u = 11427 + 2804*32768 = 91892899, B = 52930309906, arrivals 272/96. -/
theorem cell14_arrivals :
    iter 272 52930309906 = 1 ∧ iter 96 476372789153 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 52930309906 ↔ P 476372789153 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 271, value 2. -/
theorem cell14_meet : iter 271 52930309906 = iter 271 476372789153 := by
  decide +kernel
/-- Cell 16 at j = 2804: u = 27811 + 2804*131072 = 367553699, B = 211710930706, arrivals 217/133. -/
theorem cell16_arrivals :
    iter 217 211710930706 = 1 ∧ iter 133 1905398376353 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 211710930706 ↔ P 1905398376353 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 216, value 2. -/
theorem cell16_meet : iter 216 211710930706 = iter 216 1905398376353 := by
  decide +kernel
/-- Cell 17 at j = 2804: u = 224419 + 2804*262144 = 735276195, B = 423519088402, arrivals 172/232. -/
theorem cell17_arrivals :
    iter 172 423519088402 = 1 ∧ iter 232 3811671795617 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 423519088402 ↔ P 3811671795617 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 231, value 2. -/
theorem cell17_meet : iter 231 423519088402 = iter 231 3811671795617 := by
  decide +kernel
/-- Cell 18 at j = 2804: u = 93347 + 2804*524288 = 1470196899, B = 846833413906, arrivals 127/368. -/
theorem cell18_arrivals :
    iter 127 846833413906 = 1 ∧ iter 368 7621500725153 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 846833413906 ↔ P 7621500725153 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 846833413906 ≠ iter k 7621500725153 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2804: u = 409824419 + 2804*452984832 = 1270579293347, B = 731853672967954, arrivals 238/289. -/
theorem cell28_arrivals :
    iter 238 731853672967954 = 1 ∧ iter 289 6586683056711585 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 731853672967954 ↔ P 6586683056711585 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 731853672967954 ≠ iter k 6586683056711585 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 6 opposite-parity cells at j = 2804: [1, 2, 3, 5, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 6461074 ≠ iter k 58149665 ∧
    iter k 12924946 ≠ iter k 116324513 ∧
    iter k 25848082 ≠ iter k 232632737 ∧
    iter k 103368466 ≠ iter k 930316193 ∧
    iter k 846833413906 ≠ iter k 7621500725153 ∧
    iter k 731853672967954 ≠ iter k 6586683056711585 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell5_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2804
