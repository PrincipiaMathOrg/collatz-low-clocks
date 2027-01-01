set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1698.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1698, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1698 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1698.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1698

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










/-- Cell 0 at j = 1698: u = 0 + 1698*2 = 3396, B = 1956178, arrivals 102/121. -/
theorem cell0_arrivals :
    iter 102 1956178 = 1 ∧ iter 121 17605601 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1956178 ↔ P 17605601 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1956178 ≠ iter k 17605601 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1698: u = 1 + 1698*4 = 6793, B = 3912850, arrivals 133/141. -/
theorem cell1_arrivals :
    iter 133 3912850 = 1 ∧ iter 141 35215649 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3912850 ↔ P 35215649 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 140, value 2. -/
theorem cell1_meet : iter 140 3912850 = iter 140 35215649 := by
  decide +kernel
/-- Cell 2 at j = 1698: u = 7 + 1698*8 = 13591, B = 7828498, arrivals 66/104. -/
theorem cell2_arrivals :
    iter 66 7828498 = 1 ∧ iter 104 70456481 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7828498 ↔ P 70456481 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 103, value 2. -/
theorem cell2_meet : iter 103 7828498 = iter 103 70456481 := by
  decide +kernel
/-- Cell 3 at j = 1698: u = 11 + 1698*16 = 27179, B = 15655186, arrivals 135/135. -/
theorem cell3_arrivals :
    iter 135 15655186 = 1 ∧ iter 135 140896673 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15655186 ↔ P 140896673 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 28, value 836831. -/
theorem cell3_meet : iter 28 15655186 = iter 28 140896673 := by
  decide +kernel
/-- Cell 4 at j = 1698: u = 19 + 1698*32 = 54355, B = 31308562, arrivals 106/106. -/
theorem cell4_arrivals :
    iter 106 31308562 = 1 ∧ iter 106 281777057 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31308562 ↔ P 281777057 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 44, value 167546. -/
theorem cell4_meet : iter 44 31308562 = iter 44 281777057 := by
  decide +kernel
/-- Cell 5 at j = 1698: u = 3 + 1698*64 = 108675, B = 62596882, arrivals 107/107. -/
theorem cell5_arrivals :
    iter 107 62596882 = 1 ∧ iter 107 563371937 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 62596882 ↔ P 563371937 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 66, value 4718. -/
theorem cell5_meet : iter 66 62596882 = iter 66 563371937 := by
  decide +kernel
/-- Cell 6 at j = 1698: u = 99 + 1698*128 = 217443, B = 125247250, arrivals 165/165. -/
theorem cell6_arrivals :
    iter 165 125247250 = 1 ∧ iter 165 1127225249 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 125247250 ↔ P 1127225249 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 76, value 181379. -/
theorem cell6_meet : iter 76 125247250 = iter 76 1127225249 := by
  decide +kernel
/-- Cell 7 at j = 1698: u = 35 + 1698*256 = 434723, B = 250400530, arrivals 250/204. -/
theorem cell7_arrivals :
    iter 250 250400530 = 1 ∧ iter 204 2253604769 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 250400530 ↔ P 2253604769 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 249, value 2. -/
theorem cell7_meet : iter 249 250400530 = iter 249 2253604769 := by
  decide +kernel
/-- Cell 8 at j = 1698: u = 419 + 1698*512 = 869795, B = 501002002, arrivals 194/194. -/
theorem cell8_arrivals :
    iter 194 501002002 = 1 ∧ iter 194 4509018017 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 501002002 ↔ P 4509018017 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 102, value 155135. -/
theorem cell8_meet : iter 102 501002002 = iter 102 4509018017 := by
  decide +kernel
/-- Cell 9 at j = 1698: u = 675 + 1698*1024 = 1739427, B = 1001910034, arrivals 138/157. -/
theorem cell9_arrivals :
    iter 138 1001910034 = 1 ∧ iter 157 9017190305 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1001910034 ↔ P 9017190305 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1001910034 ≠ iter k 9017190305 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1698: u = 163 + 1698*2048 = 3477667, B = 2003136274, arrivals 139/158. -/
theorem cell10_arrivals :
    iter 139 2003136274 = 1 ∧ iter 158 18028226465 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2003136274 ↔ P 18028226465 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2003136274 ≠ iter k 18028226465 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1698: u = 1187 + 1698*4096 = 6956195, B = 4006768402, arrivals 151/216. -/
theorem cell11_arrivals :
    iter 151 4006768402 = 1 ∧ iter 216 36060915617 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4006768402 ↔ P 36060915617 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 4006768402 ≠ iter k 36060915617 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1698: u = 7331 + 1698*8192 = 13917347, B = 8016391954, arrivals 114/114. -/
theorem cell12_arrivals :
    iter 114 8016391954 = 1 ∧ iter 114 72147527585 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8016391954 ↔ P 72147527585 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 99, value 38. -/
theorem cell12_meet : iter 99 8016391954 = iter 99 72147527585 := by
  decide +kernel
/-- Cell 13 at j = 1698: u = 3235 + 1698*16384 = 27823267, B = 16026201874, arrivals 172/172. -/
theorem cell13_arrivals :
    iter 172 16026201874 = 1 ∧ iter 172 144235816865 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16026201874 ↔ P 144235816865 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 37, value 15058514. -/
theorem cell13_meet : iter 37 16026201874 = iter 37 144235816865 := by
  decide +kernel
/-- Cell 14 at j = 1698: u = 11427 + 1698*32768 = 55651491, B = 32055258898, arrivals 116/116. -/
theorem cell14_arrivals :
    iter 116 32055258898 = 1 ∧ iter 116 288497330081 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32055258898 ↔ P 288497330081 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 79, value 2654. -/
theorem cell14_meet : iter 79 32055258898 = iter 79 288497330081 := by
  decide +kernel
/-- Cell 16 at j = 1698: u = 27811 + 1698*131072 = 222588067, B = 128210726674, arrivals 164/164. -/
theorem cell16_arrivals :
    iter 164 128210726674 = 1 ∧ iter 164 1153896540065 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 128210726674 ↔ P 1153896540065 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 33, value 642502145. -/
theorem cell16_meet : iter 33 128210726674 = iter 33 1153896540065 := by
  decide +kernel
/-- Cell 17 at j = 1698: u = 224419 + 1698*262144 = 445344931, B = 256518680338, arrivals 168/222. -/
theorem cell17_arrivals :
    iter 168 256518680338 = 1 ∧ iter 222 2308668123041 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 256518680338 ↔ P 2308668123041 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 221, value 2. -/
theorem cell17_meet : iter 221 256518680338 = iter 221 2308668123041 := by
  decide +kernel
/-- Cell 18 at j = 1698: u = 93347 + 1698*524288 = 890334371, B = 512832597778, arrivals 150/204. -/
theorem cell18_arrivals :
    iter 150 512832597778 = 1 ∧ iter 204 4615493380001 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 512832597778 ↔ P 4615493380001 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 203, value 2. -/
theorem cell18_meet : iter 203 512832597778 = iter 203 4615493380001 := by
  decide +kernel
/-- Cell 28 at j = 1698: u = 409824419 + 1698*452984832 = 769578069155, B = 443276967833362, arrivals 155/174. -/
theorem cell28_arrivals :
    iter 155 443276967833362 = 1 ∧ iter 174 3989492710500257 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 443276967833362 ↔ P 3989492710500257 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 443276967833362 ≠ iter k 3989492710500257 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 5 opposite-parity cells at j = 1698: [0, 9, 10, 11, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1956178 ≠ iter k 17605601 ∧
    iter k 1001910034 ≠ iter k 9017190305 ∧
    iter k 2003136274 ≠ iter k 18028226465 ∧
    iter k 4006768402 ≠ iter k 36060915617 ∧
    iter k 443276967833362 ≠ iter k 3989492710500257 :=
  ⟨cell0_never_meet k, cell9_never_meet k, cell10_never_meet k, cell11_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1698
