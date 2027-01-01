set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 625.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 625, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 625 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 625.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ625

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










/-- Cell 0 at j = 625: u = 0 + 625*2 = 1250, B = 720082, arrivals 91/91. -/
theorem cell0_arrivals :
    iter 91 720082 = 1 ∧ iter 91 6480737 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 720082 ↔ P 6480737 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 67, value 2198. -/
theorem cell0_meet : iter 67 720082 = iter 67 6480737 := by
  decide +kernel
/-- Cell 1 at j = 625: u = 1 + 625*4 = 2501, B = 1440658, arrivals 81/73. -/
theorem cell1_arrivals :
    iter 81 1440658 = 1 ∧ iter 73 12965921 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1440658 ↔ P 12965921 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 80, value 2. -/
theorem cell1_meet : iter 80 1440658 = iter 80 12965921 := by
  decide +kernel
/-- Cell 2 at j = 625: u = 7 + 625*8 = 5007, B = 2884114, arrivals 101/101. -/
theorem cell2_arrivals :
    iter 101 2884114 = 1 ∧ iter 101 25957025 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2884114 ↔ P 25957025 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 23, value 182717. -/
theorem cell2_meet : iter 23 2884114 = iter 23 25957025 := by
  decide +kernel
/-- Cell 3 at j = 625: u = 11 + 625*16 = 10011, B = 5766418, arrivals 75/167. -/
theorem cell3_arrivals :
    iter 75 5766418 = 1 ∧ iter 167 51897761 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5766418 ↔ P 51897761 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 166, value 2. -/
theorem cell3_meet : iter 166 5766418 = iter 166 51897761 := by
  decide +kernel
/-- Cell 4 at j = 625: u = 19 + 625*32 = 20019, B = 11531026, arrivals 152/136. -/
theorem cell4_arrivals :
    iter 152 11531026 = 1 ∧ iter 136 103779233 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11531026 ↔ P 103779233 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 151, value 2. -/
theorem cell4_meet : iter 151 11531026 = iter 151 103779233 := by
  decide +kernel
/-- Cell 5 at j = 625: u = 3 + 625*64 = 40003, B = 23041810, arrivals 226/96. -/
theorem cell5_arrivals :
    iter 226 23041810 = 1 ∧ iter 96 207376289 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23041810 ↔ P 207376289 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 225, value 2. -/
theorem cell5_meet : iter 225 23041810 = iter 225 207376289 := by
  decide +kernel
/-- Cell 6 at j = 625: u = 99 + 625*128 = 80099, B = 46137106, arrivals 143/170. -/
theorem cell6_arrivals :
    iter 143 46137106 = 1 ∧ iter 170 415233953 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 46137106 ↔ P 415233953 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 46137106 ≠ iter k 415233953 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 625: u = 35 + 625*256 = 160035, B = 92180242, arrivals 163/163. -/
theorem cell7_arrivals :
    iter 163 92180242 = 1 ∧ iter 163 829622177 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 92180242 ↔ P 829622177 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 13842650. -/
theorem cell7_meet : iter 17 92180242 = iter 17 829622177 := by
  decide +kernel
/-- Cell 8 at j = 625: u = 419 + 625*512 = 320419, B = 184561426, arrivals 107/107. -/
theorem cell8_arrivals :
    iter 107 184561426 = 1 ∧ iter 107 1661052833 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 184561426 ↔ P 1661052833 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 21, value 15589955. -/
theorem cell8_meet : iter 21 184561426 = iter 21 1661052833 := by
  decide +kernel
/-- Cell 9 at j = 625: u = 675 + 625*1024 = 640675, B = 369028882, arrivals 130/130. -/
theorem cell9_arrivals :
    iter 130 369028882 = 1 ∧ iter 130 3321259937 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 369028882 ↔ P 3321259937 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 22, value 15585986. -/
theorem cell9_meet : iter 22 369028882 = iter 22 3321259937 := by
  decide +kernel
/-- Cell 10 at j = 625: u = 163 + 625*2048 = 1280163, B = 737373970, arrivals 231/101. -/
theorem cell10_arrivals :
    iter 231 737373970 = 1 ∧ iter 101 6636365729 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 737373970 ↔ P 6636365729 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 230, value 2. -/
theorem cell10_meet : iter 230 737373970 = iter 230 6636365729 := by
  decide +kernel
/-- Cell 11 at j = 625: u = 1187 + 625*4096 = 2561187, B = 1475243794, arrivals 148/75. -/
theorem cell11_arrivals :
    iter 148 1475243794 = 1 ∧ iter 75 13277194145 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1475243794 ↔ P 13277194145 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 1475243794 ≠ iter k 13277194145 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 625: u = 7331 + 625*8192 = 5127331, B = 2953342738, arrivals 144/168. -/
theorem cell12_arrivals :
    iter 144 2953342738 = 1 ∧ iter 168 26580084641 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2953342738 ↔ P 26580084641 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 167, value 2. -/
theorem cell12_meet : iter 167 2953342738 = iter 167 26580084641 := by
  decide +kernel
/-- Cell 13 at j = 625: u = 3235 + 625*16384 = 10243235, B = 5900103442, arrivals 161/234. -/
theorem cell13_arrivals :
    iter 161 5900103442 = 1 ∧ iter 234 53100930977 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5900103442 ↔ P 53100930977 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 5900103442 ≠ iter k 53100930977 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 625: u = 11427 + 625*32768 = 20491427, B = 11803062034, arrivals 170/162. -/
theorem cell14_arrivals :
    iter 170 11803062034 = 1 ∧ iter 162 106227558305 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11803062034 ↔ P 106227558305 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 169, value 2. -/
theorem cell14_meet : iter 169 11803062034 = iter 169 106227558305 := by
  decide +kernel
/-- Cell 16 at j = 625: u = 27811 + 625*131072 = 81947811, B = 47201939218, arrivals 134/134. -/
theorem cell16_arrivals :
    iter 134 47201939218 = 1 ∧ iter 134 424817452961 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 47201939218 ↔ P 424817452961 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 96, value 15842. -/
theorem cell16_meet : iter 96 47201939218 = iter 96 424817452961 := by
  decide +kernel
/-- Cell 17 at j = 625: u = 224419 + 625*262144 = 164064419, B = 94501105426, arrivals 116/135. -/
theorem cell17_arrivals :
    iter 116 94501105426 = 1 ∧ iter 135 850509948833 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 94501105426 ↔ P 850509948833 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 94501105426 ≠ iter k 850509948833 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 625: u = 93347 + 625*524288 = 327773347, B = 188797447954, arrivals 239/109. -/
theorem cell18_arrivals :
    iter 239 188797447954 = 1 ∧ iter 109 1699177031585 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 188797447954 ↔ P 1699177031585 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 238, value 2. -/
theorem cell18_meet : iter 238 188797447954 = iter 238 1699177031585 := by
  decide +kernel
/-- Cell 28 at j = 625: u = 409824419 + 625*452984832 = 283525344419, B = 163310598385426, arrivals 252/252. -/
theorem cell28_arrivals :
    iter 252 163310598385426 = 1 ∧ iter 252 1469795385468833 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 163310598385426 ↔ P 1469795385468833 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 38, value 25574939228. -/
theorem cell28_meet : iter 38 163310598385426 = iter 38 1469795385468833 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 625: [6, 11, 13, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 46137106 ≠ iter k 415233953 ∧
    iter k 1475243794 ≠ iter k 13277194145 ∧
    iter k 5900103442 ≠ iter k 53100930977 ∧
    iter k 94501105426 ≠ iter k 850509948833 :=
  ⟨cell6_never_meet k, cell11_never_meet k, cell13_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ625
