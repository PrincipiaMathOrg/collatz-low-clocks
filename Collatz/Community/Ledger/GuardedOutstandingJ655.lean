set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 655.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 655, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 655 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 655.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ655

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










/-- Cell 0 at j = 655: u = 0 + 655*2 = 1310, B = 754642, arrivals 164/88. -/
theorem cell0_arrivals :
    iter 164 754642 = 1 ∧ iter 88 6791777 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 754642 ↔ P 6791777 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 163, value 2. -/
theorem cell0_meet : iter 163 754642 = iter 163 6791777 := by
  decide +kernel
/-- Cell 1 at j = 655: u = 1 + 655*4 = 2621, B = 1509778, arrivals 62/119. -/
theorem cell1_arrivals :
    iter 62 1509778 = 1 ∧ iter 119 13588001 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1509778 ↔ P 13588001 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 1509778 ≠ iter k 13588001 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 655: u = 7 + 655*8 = 5247, B = 3022354, arrivals 185/185. -/
theorem cell2_arrivals :
    iter 185 3022354 = 1 ∧ iter 185 27201185 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3022354 ↔ P 27201185 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 30, value 363503. -/
theorem cell2_meet : iter 30 3022354 = iter 30 27201185 := by
  decide +kernel
/-- Cell 3 at j = 655: u = 11 + 655*16 = 10491, B = 6042898, arrivals 148/94. -/
theorem cell3_arrivals :
    iter 148 6042898 = 1 ∧ iter 94 54386081 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6042898 ↔ P 54386081 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 147, value 2. -/
theorem cell3_meet : iter 147 6042898 = iter 147 54386081 := by
  decide +kernel
/-- Cell 4 at j = 655: u = 19 + 655*32 = 20979, B = 12083986, arrivals 141/149. -/
theorem cell4_arrivals :
    iter 141 12083986 = 1 ∧ iter 149 108755873 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12083986 ↔ P 108755873 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 148, value 2. -/
theorem cell4_meet : iter 148 12083986 = iter 148 108755873 := by
  decide +kernel
/-- Cell 5 at j = 655: u = 3 + 655*64 = 41923, B = 24147730, arrivals 123/150. -/
theorem cell5_arrivals :
    iter 123 24147730 = 1 ∧ iter 150 217329569 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24147730 ↔ P 217329569 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 24147730 ≠ iter k 217329569 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 655: u = 99 + 655*128 = 83939, B = 48348946, arrivals 132/67. -/
theorem cell6_arrivals :
    iter 132 48348946 = 1 ∧ iter 67 435140513 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 48348946 ↔ P 435140513 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 48348946 ≠ iter k 435140513 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 655: u = 35 + 655*256 = 167715, B = 96603922, arrivals 152/152. -/
theorem cell7_arrivals :
    iter 152 96603922 = 1 ∧ iter 152 869435297 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 96603922 ↔ P 869435297 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 21760427. -/
theorem cell7_meet : iter 18 96603922 = iter 18 869435297 := by
  decide +kernel
/-- Cell 8 at j = 655: u = 419 + 655*512 = 335779, B = 193408786, arrivals 126/134. -/
theorem cell8_arrivals :
    iter 126 193408786 = 1 ∧ iter 134 1740679073 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 193408786 ↔ P 1740679073 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 133, value 2. -/
theorem cell8_meet : iter 133 193408786 = iter 133 1740679073 := by
  decide +kernel
/-- Cell 9 at j = 655: u = 675 + 655*1024 = 671395, B = 386723602, arrivals 100/135. -/
theorem cell9_arrivals :
    iter 100 386723602 = 1 ∧ iter 135 3480512417 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 386723602 ↔ P 3480512417 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 386723602 ≠ iter k 3480512417 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 655: u = 163 + 655*2048 = 1341603, B = 772763410, arrivals 71/117. -/
theorem cell10_arrivals :
    iter 71 772763410 = 1 ∧ iter 117 6954870689 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 772763410 ↔ P 6954870689 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 116, value 2. -/
theorem cell10_meet : iter 116 772763410 = iter 116 6954870689 := by
  decide +kernel
/-- Cell 11 at j = 655: u = 1187 + 655*4096 = 2684067, B = 1546022674, arrivals 183/183. -/
theorem cell11_arrivals :
    iter 183 1546022674 = 1 ∧ iter 183 13914204065 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1546022674 ↔ P 13914204065 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 146, value 7688. -/
theorem cell11_meet : iter 146 1546022674 = iter 146 13914204065 := by
  decide +kernel
/-- Cell 12 at j = 655: u = 7331 + 655*8192 = 5373091, B = 3094900498, arrivals 149/149. -/
theorem cell12_arrivals :
    iter 149 3094900498 = 1 ∧ iter 149 27854104481 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3094900498 ↔ P 27854104481 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 60, value 184232. -/
theorem cell12_meet : iter 60 3094900498 = iter 60 27854104481 := by
  decide +kernel
/-- Cell 13 at j = 655: u = 3235 + 655*16384 = 10734755, B = 6183218962, arrivals 185/215. -/
theorem cell13_arrivals :
    iter 185 6183218962 = 1 ∧ iter 215 55648970657 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6183218962 ↔ P 55648970657 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 214, value 2. -/
theorem cell13_meet : iter 214 6183218962 = iter 214 55648970657 := by
  decide +kernel
/-- Cell 14 at j = 655: u = 11427 + 655*32768 = 21474467, B = 12369293074, arrivals 186/178. -/
theorem cell14_arrivals :
    iter 186 12369293074 = 1 ∧ iter 178 111323637665 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12369293074 ↔ P 111323637665 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 185, value 2. -/
theorem cell14_meet : iter 185 12369293074 = iter 185 111323637665 := by
  decide +kernel
/-- Cell 16 at j = 655: u = 27811 + 655*131072 = 85879971, B = 49466863378, arrivals 123/126. -/
theorem cell16_arrivals :
    iter 123 49466863378 = 1 ∧ iter 126 445201770401 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 49466863378 ↔ P 445201770401 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 49466863378 ≠ iter k 445201770401 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 655: u = 224419 + 655*262144 = 171928739, B = 99030953746, arrivals 135/162. -/
theorem cell17_arrivals :
    iter 135 99030953746 = 1 ∧ iter 162 891278583713 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 99030953746 ↔ P 891278583713 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 99030953746 ≠ iter k 891278583713 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 655: u = 93347 + 655*524288 = 343501987, B = 197857144594, arrivals 136/128. -/
theorem cell18_arrivals :
    iter 136 197857144594 = 1 ∧ iter 128 1780714301345 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 197857144594 ↔ P 1780714301345 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 135, value 2. -/
theorem cell18_meet : iter 135 197857144594 = iter 135 1780714301345 := by
  decide +kernel
/-- Cell 28 at j = 655: u = 409824419 + 655*452984832 = 297114889379, B = 171138176282386, arrivals 206/195. -/
theorem cell28_arrivals :
    iter 206 171138176282386 = 1 ∧ iter 195 1540243586541473 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 171138176282386 ↔ P 1540243586541473 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 171138176282386 ≠ iter k 1540243586541473 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 655: [1, 5, 6, 9, 16, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1509778 ≠ iter k 13588001 ∧
    iter k 24147730 ≠ iter k 217329569 ∧
    iter k 48348946 ≠ iter k 435140513 ∧
    iter k 386723602 ≠ iter k 3480512417 ∧
    iter k 49466863378 ≠ iter k 445201770401 ∧
    iter k 99030953746 ≠ iter k 891278583713 ∧
    iter k 171138176282386 ≠ iter k 1540243586541473 :=
  ⟨cell1_never_meet k, cell5_never_meet k, cell6_never_meet k, cell9_never_meet k, cell16_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ655
