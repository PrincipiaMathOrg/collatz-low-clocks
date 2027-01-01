set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3525.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3525, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3525 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3525.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3525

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










/-- Cell 0 at j = 3525: u = 0 + 3525*2 = 7050, B = 4060882, arrivals 149/76. -/
theorem cell0_arrivals :
    iter 149 4060882 = 1 ∧ iter 76 36547937 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4060882 ↔ P 36547937 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4060882 ≠ iter k 36547937 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3525: u = 1 + 3525*4 = 14101, B = 8122258, arrivals 150/215. -/
theorem cell1_arrivals :
    iter 150 8122258 = 1 ∧ iter 215 73100321 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8122258 ↔ P 73100321 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 8122258 ≠ iter k 73100321 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3525: u = 7 + 3525*8 = 28207, B = 16247314, arrivals 62/151. -/
theorem cell2_arrivals :
    iter 62 16247314 = 1 ∧ iter 151 146225825 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16247314 ↔ P 146225825 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 16247314 ≠ iter k 146225825 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3525: u = 11 + 3525*16 = 56411, B = 32492818, arrivals 95/114. -/
theorem cell3_arrivals :
    iter 95 32492818 = 1 ∧ iter 114 292435361 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32492818 ↔ P 292435361 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 32492818 ≠ iter k 292435361 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3525: u = 19 + 3525*32 = 112819, B = 64983826, arrivals 96/172. -/
theorem cell4_arrivals :
    iter 96 64983826 = 1 ∧ iter 172 584854433 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 64983826 ↔ P 584854433 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 171, value 2. -/
theorem cell4_meet : iter 171 64983826 = iter 171 584854433 := by
  decide +kernel
/-- Cell 5 at j = 3525: u = 3 + 3525*64 = 225603, B = 129947410, arrivals 238/154. -/
theorem cell5_arrivals :
    iter 238 129947410 = 1 ∧ iter 154 1169526689 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 129947410 ↔ P 1169526689 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 237, value 2. -/
theorem cell5_meet : iter 237 129947410 = iter 237 1169526689 := by
  decide +kernel
/-- Cell 6 at j = 3525: u = 99 + 3525*128 = 451299, B = 259948306, arrivals 128/128. -/
theorem cell6_arrivals :
    iter 128 259948306 = 1 ∧ iter 128 2339534753 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 259948306 ↔ P 2339534753 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 28, value 13895237. -/
theorem cell6_meet : iter 28 259948306 = iter 28 2339534753 := by
  decide +kernel
/-- Cell 7 at j = 3525: u = 35 + 3525*256 = 902435, B = 519802642, arrivals 194/156. -/
theorem cell7_arrivals :
    iter 194 519802642 = 1 ∧ iter 156 4678223777 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 519802642 ↔ P 4678223777 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 193, value 2. -/
theorem cell7_meet : iter 193 519802642 = iter 193 4678223777 := by
  decide +kernel
/-- Cell 8 at j = 3525: u = 419 + 3525*512 = 1805219, B = 1039806226, arrivals 119/119. -/
theorem cell8_arrivals :
    iter 119 1039806226 = 1 ∧ iter 119 9358256033 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1039806226 ↔ P 9358256033 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 97, value 524. -/
theorem cell8_meet : iter 97 1039806226 = iter 97 9358256033 := by
  decide +kernel
/-- Cell 9 at j = 3525: u = 675 + 3525*1024 = 3610275, B = 2079518482, arrivals 101/101. -/
theorem cell9_arrivals :
    iter 101 2079518482 = 1 ∧ iter 101 18715666337 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2079518482 ↔ P 18715666337 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 28, value 12350918. -/
theorem cell9_meet : iter 28 2079518482 = iter 28 18715666337 := by
  decide +kernel
/-- Cell 10 at j = 3525: u = 163 + 3525*2048 = 7219363, B = 4158353170, arrivals 197/94. -/
theorem cell10_arrivals :
    iter 197 4158353170 = 1 ∧ iter 94 37425178529 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4158353170 ↔ P 37425178529 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4158353170 ≠ iter k 37425178529 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3525: u = 1187 + 3525*4096 = 14439587, B = 8317202194, arrivals 187/141. -/
theorem cell11_arrivals :
    iter 187 8317202194 = 1 ∧ iter 141 74854819745 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8317202194 ↔ P 74854819745 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 186, value 2. -/
theorem cell11_meet : iter 186 8317202194 = iter 186 74854819745 := by
  decide +kernel
/-- Cell 12 at j = 3525: u = 7331 + 3525*8192 = 28884131, B = 16637259538, arrivals 275/161. -/
theorem cell12_arrivals :
    iter 275 16637259538 = 1 ∧ iter 161 149735335841 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16637259538 ↔ P 149735335841 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 274, value 2. -/
theorem cell12_meet : iter 274 16637259538 = iter 274 149735335841 := by
  decide +kernel
/-- Cell 13 at j = 3525: u = 3235 + 3525*16384 = 57756835, B = 33267937042, arrivals 143/89. -/
theorem cell13_arrivals :
    iter 143 33267937042 = 1 ∧ iter 89 299411433377 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33267937042 ↔ P 299411433377 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 142, value 2. -/
theorem cell13_meet : iter 142 33267937042 = iter 142 299411433377 := by
  decide +kernel
/-- Cell 14 at j = 3525: u = 11427 + 3525*32768 = 115518627, B = 66538729234, arrivals 190/144. -/
theorem cell14_arrivals :
    iter 190 66538729234 = 1 ∧ iter 144 598848563105 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 66538729234 ↔ P 598848563105 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 189, value 2. -/
theorem cell14_meet : iter 189 66538729234 = iter 189 598848563105 := by
  decide +kernel
/-- Cell 16 at j = 3525: u = 27811 + 3525*131072 = 462056611, B = 266144608018, arrivals 241/146. -/
theorem cell16_arrivals :
    iter 241 266144608018 = 1 ∧ iter 146 2395301472161 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 266144608018 ↔ P 2395301472161 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 266144608018 ≠ iter k 2395301472161 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3525: u = 224419 + 3525*262144 = 924282019, B = 532386443026, arrivals 139/269. -/
theorem cell17_arrivals :
    iter 139 532386443026 = 1 ∧ iter 269 4791477987233 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 532386443026 ↔ P 4791477987233 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 268, value 2. -/
theorem cell17_meet : iter 268 532386443026 = iter 268 4791477987233 := by
  decide +kernel
/-- Cell 18 at j = 3525: u = 93347 + 3525*524288 = 1848208547, B = 1064568123154, arrivals 232/175. -/
theorem cell18_arrivals :
    iter 232 1064568123154 = 1 ∧ iter 175 9581113108385 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1064568123154 ↔ P 9581113108385 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1064568123154 ≠ iter k 9581113108385 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3525: u = 409824419 + 3525*452984832 = 1597181357219, B = 919976461758226, arrivals 248/283. -/
theorem cell28_arrivals :
    iter 248 919976461758226 = 1 ∧ iter 283 8279788155824033 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 919976461758226 ↔ P 8279788155824033 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 919976461758226 ≠ iter k 8279788155824033 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 3525: [0, 1, 2, 3, 10, 16, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4060882 ≠ iter k 36547937 ∧
    iter k 8122258 ≠ iter k 73100321 ∧
    iter k 16247314 ≠ iter k 146225825 ∧
    iter k 32492818 ≠ iter k 292435361 ∧
    iter k 4158353170 ≠ iter k 37425178529 ∧
    iter k 266144608018 ≠ iter k 2395301472161 ∧
    iter k 1064568123154 ≠ iter k 9581113108385 ∧
    iter k 919976461758226 ≠ iter k 8279788155824033 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell10_never_meet k, cell16_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3525
