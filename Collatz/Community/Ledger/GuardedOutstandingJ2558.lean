set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2558.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2558, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2558 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2558.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2558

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










/-- Cell 0 at j = 2558: u = 0 + 2558*2 = 5116, B = 2946898, arrivals 166/204. -/
theorem cell0_arrivals :
    iter 166 2946898 = 1 ∧ iter 204 26522081 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2946898 ↔ P 26522081 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 203, value 2. -/
theorem cell0_meet : iter 203 2946898 = iter 203 26522081 := by
  decide +kernel
/-- Cell 1 at j = 2558: u = 1 + 2558*4 = 10233, B = 5894290, arrivals 83/83. -/
theorem cell1_arrivals :
    iter 83 5894290 = 1 ∧ iter 83 53048609 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5894290 ↔ P 53048609 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 22, value 746840. -/
theorem cell1_meet : iter 22 5894290 = iter 22 53048609 := by
  decide +kernel
/-- Cell 2 at j = 2558: u = 7 + 2558*8 = 20471, B = 11791378, arrivals 68/198. -/
theorem cell2_arrivals :
    iter 68 11791378 = 1 ∧ iter 198 106122401 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11791378 ↔ P 106122401 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 197, value 2. -/
theorem cell2_meet : iter 197 11791378 = iter 197 106122401 := by
  decide +kernel
/-- Cell 3 at j = 2558: u = 11 + 2558*16 = 40939, B = 23580946, arrivals 85/131. -/
theorem cell3_arrivals :
    iter 85 23580946 = 1 ∧ iter 131 212228513 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23580946 ↔ P 212228513 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 130, value 2. -/
theorem cell3_meet : iter 130 23580946 = iter 130 212228513 := by
  decide +kernel
/-- Cell 4 at j = 2558: u = 19 + 2558*32 = 81875, B = 47160082, arrivals 162/162. -/
theorem cell4_arrivals :
    iter 162 47160082 = 1 ∧ iter 162 424440737 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 47160082 ↔ P 424440737 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 24, value 497954. -/
theorem cell4_meet : iter 24 47160082 = iter 24 424440737 := by
  decide +kernel
/-- Cell 5 at j = 2558: u = 3 + 2558*64 = 163715, B = 94299922, arrivals 209/190. -/
theorem cell5_arrivals :
    iter 209 94299922 = 1 ∧ iter 190 848699297 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 94299922 ↔ P 848699297 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 94299922 ≠ iter k 848699297 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2558: u = 99 + 2558*128 = 327523, B = 188653330, arrivals 126/107. -/
theorem cell6_arrivals :
    iter 126 188653330 = 1 ∧ iter 107 1697879969 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 188653330 ↔ P 1697879969 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 188653330 ≠ iter k 1697879969 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2558: u = 35 + 2558*256 = 654883, B = 377212690, arrivals 165/73. -/
theorem cell7_arrivals :
    iter 165 377212690 = 1 ∧ iter 73 3394914209 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 377212690 ↔ P 3394914209 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 164, value 2. -/
theorem cell7_meet : iter 164 377212690 = iter 164 3394914209 := by
  decide +kernel
/-- Cell 8 at j = 2558: u = 419 + 2558*512 = 1310115, B = 754626322, arrivals 90/90. -/
theorem cell8_arrivals :
    iter 90 754626322 = 1 ∧ iter 90 6791636897 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 754626322 ↔ P 6791636897 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 84991322. -/
theorem cell8_meet : iter 19 754626322 = iter 19 6791636897 := by
  decide +kernel
/-- Cell 9 at j = 2558: u = 675 + 2558*1024 = 2620067, B = 1509158674, arrivals 137/167. -/
theorem cell9_arrivals :
    iter 137 1509158674 = 1 ∧ iter 167 13582428065 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1509158674 ↔ P 13582428065 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 166, value 2. -/
theorem cell9_meet : iter 166 1509158674 = iter 166 13582428065 := by
  decide +kernel
/-- Cell 10 at j = 2558: u = 163 + 2558*2048 = 5238947, B = 3017633554, arrivals 214/195. -/
theorem cell10_arrivals :
    iter 214 3017633554 = 1 ∧ iter 195 27158701985 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3017633554 ↔ P 27158701985 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3017633554 ≠ iter k 27158701985 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2558: u = 1187 + 2558*4096 = 10478755, B = 6035762962, arrivals 223/275. -/
theorem cell11_arrivals :
    iter 223 6035762962 = 1 ∧ iter 275 54321866657 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6035762962 ↔ P 54321866657 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 274, value 2. -/
theorem cell11_meet : iter 274 6035762962 = iter 274 54321866657 := by
  decide +kernel
/-- Cell 12 at j = 2558: u = 7331 + 2558*8192 = 20962467, B = 12074381074, arrivals 94/143. -/
theorem cell12_arrivals :
    iter 94 12074381074 = 1 ∧ iter 143 108669429665 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12074381074 ↔ P 108669429665 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 12074381074 ≠ iter k 108669429665 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2558: u = 3235 + 2558*16384 = 41913507, B = 24142180114, arrivals 171/217. -/
theorem cell13_arrivals :
    iter 171 24142180114 = 1 ∧ iter 217 217279621025 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24142180114 ↔ P 217279621025 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 216, value 2. -/
theorem cell13_meet : iter 216 24142180114 = iter 216 217279621025 := by
  decide +kernel
/-- Cell 14 at j = 2558: u = 11427 + 2558*32768 = 83831971, B = 48287215378, arrivals 145/145. -/
theorem cell14_arrivals :
    iter 145 48287215378 = 1 ∧ iter 145 434584938401 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 48287215378 ↔ P 434584938401 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 64, value 43655114. -/
theorem cell14_meet : iter 64 48287215378 = iter 64 434584938401 := by
  decide +kernel
/-- Cell 16 at j = 2558: u = 27811 + 2558*131072 = 335309987, B = 193138552594, arrivals 147/239. -/
theorem cell16_arrivals :
    iter 147 193138552594 = 1 ∧ iter 239 1738246973345 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 193138552594 ↔ P 1738246973345 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 238, value 2. -/
theorem cell16_meet : iter 238 193138552594 = iter 238 1738246973345 := by
  decide +kernel
/-- Cell 17 at j = 2558: u = 224419 + 2558*262144 = 670788771, B = 386374332178, arrivals 118/202. -/
theorem cell17_arrivals :
    iter 118 386374332178 = 1 ∧ iter 202 3477368989601 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 386374332178 ↔ P 3477368989601 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 201, value 2. -/
theorem cell17_meet : iter 201 386374332178 = iter 201 3477368989601 := by
  decide +kernel
/-- Cell 18 at j = 2558: u = 93347 + 2558*524288 = 1341222051, B = 772543901458, arrivals 203/203. -/
theorem cell18_arrivals :
    iter 203 772543901458 = 1 ∧ iter 203 6952895113121 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 772543901458 ↔ P 6952895113121 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 62, value 34490630. -/
theorem cell18_meet : iter 62 772543901458 = iter 62 6952895113121 := by
  decide +kernel
/-- Cell 28 at j = 2558: u = 409824419 + 2558*452984832 = 1159145024675, B = 667667534212882, arrivals 227/154. -/
theorem cell28_arrivals :
    iter 227 667667534212882 = 1 ∧ iter 154 6009007807915937 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 667667534212882 ↔ P 6009007807915937 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 667667534212882 ≠ iter k 6009007807915937 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 5 opposite-parity cells at j = 2558: [5, 6, 10, 12, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 94299922 ≠ iter k 848699297 ∧
    iter k 188653330 ≠ iter k 1697879969 ∧
    iter k 3017633554 ≠ iter k 27158701985 ∧
    iter k 12074381074 ≠ iter k 108669429665 ∧
    iter k 667667534212882 ≠ iter k 6009007807915937 :=
  ⟨cell5_never_meet k, cell6_never_meet k, cell10_never_meet k, cell12_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2558
