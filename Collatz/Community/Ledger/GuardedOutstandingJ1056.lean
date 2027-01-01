set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1056.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1056, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1056 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1056.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1056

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










/-- Cell 0 at j = 1056: u = 0 + 1056*2 = 2112, B = 1216594, arrivals 133/133. -/
theorem cell0_arrivals :
    iter 133 1216594 = 1 ∧ iter 133 10949345 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1216594 ↔ P 10949345 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 42, value 234380. -/
theorem cell0_meet : iter 42 1216594 = iter 42 10949345 := by
  decide +kernel
/-- Cell 1 at j = 1056: u = 1 + 1056*4 = 4225, B = 2433682, arrivals 80/115. -/
theorem cell1_arrivals :
    iter 80 2433682 = 1 ∧ iter 115 21903137 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2433682 ↔ P 21903137 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 2433682 ≠ iter k 21903137 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1056: u = 7 + 1056*8 = 8455, B = 4870162, arrivals 78/146. -/
theorem cell2_arrivals :
    iter 78 4870162 = 1 ∧ iter 146 43831457 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4870162 ↔ P 43831457 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 145, value 2. -/
theorem cell2_meet : iter 145 4870162 = iter 145 43831457 := by
  decide +kernel
/-- Cell 3 at j = 1056: u = 11 + 1056*16 = 16907, B = 9738514, arrivals 82/136. -/
theorem cell3_arrivals :
    iter 82 9738514 = 1 ∧ iter 136 87646625 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9738514 ↔ P 87646625 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 135, value 2. -/
theorem cell3_meet : iter 135 9738514 = iter 135 87646625 := by
  decide +kernel
/-- Cell 4 at j = 1056: u = 19 + 1056*32 = 33811, B = 19475218, arrivals 156/99. -/
theorem cell4_arrivals :
    iter 156 19475218 = 1 ∧ iter 99 175276961 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19475218 ↔ P 175276961 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 19475218 ≠ iter k 175276961 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1056: u = 3 + 1056*64 = 67587, B = 38930194, arrivals 65/65. -/
theorem cell5_arrivals :
    iter 65 38930194 = 1 ∧ iter 65 350371745 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38930194 ↔ P 350371745 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 21, value 9865334. -/
theorem cell5_meet : iter 21 38930194 = iter 21 350371745 := by
  decide +kernel
/-- Cell 6 at j = 1056: u = 99 + 1056*128 = 135267, B = 77913874, arrivals 177/85. -/
theorem cell6_arrivals :
    iter 177 77913874 = 1 ∧ iter 85 701224865 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 77913874 ↔ P 701224865 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 176, value 2. -/
theorem cell6_meet : iter 176 77913874 = iter 176 701224865 := by
  decide +kernel
/-- Cell 7 at j = 1056: u = 35 + 1056*256 = 270371, B = 155733778, arrivals 121/121. -/
theorem cell7_arrivals :
    iter 121 155733778 = 1 ∧ iter 121 1401604001 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 155733778 ↔ P 1401604001 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 15590963. -/
theorem cell7_meet : iter 16 155733778 = iter 16 1401604001 := by
  decide +kernel
/-- Cell 8 at j = 1056: u = 419 + 1056*512 = 541091, B = 311668498, arrivals 103/103. -/
theorem cell8_arrivals :
    iter 103 311668498 = 1 ∧ iter 103 2805016481 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 311668498 ↔ P 2805016481 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 23401532. -/
theorem cell8_meet : iter 18 311668498 = iter 18 2805016481 := by
  decide +kernel
/-- Cell 9 at j = 1056: u = 675 + 1056*1024 = 1082019, B = 623243026, arrivals 142/153. -/
theorem cell9_arrivals :
    iter 142 623243026 = 1 ∧ iter 153 5609187233 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 623243026 ↔ P 5609187233 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 623243026 ≠ iter k 5609187233 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1056: u = 163 + 1056*2048 = 2162851, B = 1245802258, arrivals 54/162. -/
theorem cell10_arrivals :
    iter 54 1245802258 = 1 ∧ iter 162 11212220321 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1245802258 ↔ P 11212220321 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 161, value 2. -/
theorem cell10_meet : iter 161 1245802258 = iter 161 11212220321 := by
  decide +kernel
/-- Cell 11 at j = 1056: u = 1187 + 1056*4096 = 4326563, B = 2492100370, arrivals 171/155. -/
theorem cell11_arrivals :
    iter 171 2492100370 = 1 ∧ iter 155 22428903329 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2492100370 ↔ P 22428903329 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 170, value 2. -/
theorem cell11_meet : iter 170 2492100370 = iter 170 22428903329 := by
  decide +kernel
/-- Cell 12 at j = 1056: u = 7331 + 1056*8192 = 8658083, B = 4987055890, arrivals 88/140. -/
theorem cell12_arrivals :
    iter 88 4987055890 = 1 ∧ iter 140 44883503009 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4987055890 ↔ P 44883503009 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 139, value 2. -/
theorem cell12_meet : iter 139 4987055890 = iter 139 44883503009 := by
  decide +kernel
/-- Cell 13 at j = 1056: u = 3235 + 1056*16384 = 17304739, B = 9967529746, arrivals 127/173. -/
theorem cell13_arrivals :
    iter 127 9967529746 = 1 ∧ iter 173 89707767713 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9967529746 ↔ P 89707767713 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 172, value 2. -/
theorem cell13_meet : iter 172 9967529746 = iter 172 89707767713 := by
  decide +kernel
/-- Cell 14 at j = 1056: u = 11427 + 1056*32768 = 34614435, B = 19937914642, arrivals 196/193. -/
theorem cell14_arrivals :
    iter 196 19937914642 = 1 ∧ iter 193 179441231777 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19937914642 ↔ P 179441231777 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 19937914642 ≠ iter k 179441231777 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1056: u = 27811 + 1056*131072 = 138439843, B = 79741349650, arrivals 187/130. -/
theorem cell16_arrivals :
    iter 187 79741349650 = 1 ∧ iter 130 717672146849 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 79741349650 ↔ P 717672146849 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 79741349650 ≠ iter k 717672146849 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1056: u = 224419 + 1056*262144 = 277048483, B = 159579926290, arrivals 112/145. -/
theorem cell17_arrivals :
    iter 112 159579926290 = 1 ∧ iter 145 1436219336609 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 159579926290 ↔ P 1436219336609 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 159579926290 ≠ iter k 1436219336609 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1056: u = 93347 + 1056*524288 = 553741475, B = 318955089682, arrivals 143/143. -/
theorem cell18_arrivals :
    iter 143 318955089682 = 1 ∧ iter 143 2870595807137 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 318955089682 ↔ P 2870595807137 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 51, value 120013784. -/
theorem cell18_meet : iter 51 318955089682 = iter 51 2870595807137 := by
  decide +kernel
/-- Cell 28 at j = 1056: u = 409824419 + 1056*452984832 = 478761807011, B = 275766800838418, arrivals 267/213. -/
theorem cell28_arrivals :
    iter 267 275766800838418 = 1 ∧ iter 213 2481901207545761 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 275766800838418 ↔ P 2481901207545761 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 266, value 2. -/
theorem cell28_meet : iter 266 275766800838418 = iter 266 2481901207545761 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 1056: [1, 4, 9, 14, 16, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2433682 ≠ iter k 21903137 ∧
    iter k 19475218 ≠ iter k 175276961 ∧
    iter k 623243026 ≠ iter k 5609187233 ∧
    iter k 19937914642 ≠ iter k 179441231777 ∧
    iter k 79741349650 ≠ iter k 717672146849 ∧
    iter k 159579926290 ≠ iter k 1436219336609 :=
  ⟨cell1_never_meet k, cell4_never_meet k, cell9_never_meet k, cell14_never_meet k, cell16_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ1056
