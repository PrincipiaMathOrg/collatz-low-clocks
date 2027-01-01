set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3662.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3662, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3662 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3662.  For the 3 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3662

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










/-- Cell 0 at j = 3662: u = 0 + 3662*2 = 7324, B = 4218706, arrivals 73/138. -/
theorem cell0_arrivals :
    iter 73 4218706 = 1 ∧ iter 138 37968353 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4218706 ↔ P 37968353 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4218706 ≠ iter k 37968353 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3662: u = 1 + 3662*4 = 14649, B = 8437906, arrivals 120/104. -/
theorem cell1_arrivals :
    iter 120 8437906 = 1 ∧ iter 104 75941153 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8437906 ↔ P 75941153 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 119, value 2. -/
theorem cell1_meet : iter 119 8437906 = iter 119 75941153 := by
  decide +kernel
/-- Cell 2 at j = 3662: u = 7 + 3662*8 = 29303, B = 16878610, arrivals 121/159. -/
theorem cell2_arrivals :
    iter 121 16878610 = 1 ∧ iter 159 151907489 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16878610 ↔ P 151907489 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 158, value 2. -/
theorem cell2_meet : iter 158 16878610 = iter 158 151907489 := by
  decide +kernel
/-- Cell 3 at j = 3662: u = 11 + 3662*16 = 58603, B = 33755410, arrivals 133/141. -/
theorem cell3_arrivals :
    iter 133 33755410 = 1 ∧ iter 141 303798689 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33755410 ↔ P 303798689 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 140, value 2. -/
theorem cell3_meet : iter 140 33755410 = iter 140 303798689 := by
  decide +kernel
/-- Cell 4 at j = 3662: u = 19 + 3662*32 = 117203, B = 67509010, arrivals 80/218. -/
theorem cell4_arrivals :
    iter 80 67509010 = 1 ∧ iter 218 607581089 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 67509010 ↔ P 607581089 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 217, value 2. -/
theorem cell4_meet : iter 217 67509010 = iter 217 607581089 := by
  decide +kernel
/-- Cell 5 at j = 3662: u = 3 + 3662*64 = 234371, B = 134997778, arrivals 173/181. -/
theorem cell5_arrivals :
    iter 173 134997778 = 1 ∧ iter 181 1214980001 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 134997778 ↔ P 1214980001 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 180, value 2. -/
theorem cell5_meet : iter 180 134997778 = iter 180 1214980001 := by
  decide +kernel
/-- Cell 6 at j = 3662: u = 99 + 3662*128 = 468835, B = 270049042, arrivals 82/128. -/
theorem cell6_arrivals :
    iter 82 270049042 = 1 ∧ iter 128 2430441377 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 270049042 ↔ P 2430441377 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 127, value 2. -/
theorem cell6_meet : iter 127 270049042 = iter 127 2430441377 := by
  decide +kernel
/-- Cell 7 at j = 3662: u = 35 + 3662*256 = 937507, B = 540004114, arrivals 221/221. -/
theorem cell7_arrivals :
    iter 221 540004114 = 1 ∧ iter 221 4860037025 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 540004114 ↔ P 4860037025 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 22, value 7602383. -/
theorem cell7_meet : iter 22 540004114 = iter 22 4860037025 := by
  decide +kernel
/-- Cell 8 at j = 3662: u = 419 + 3662*512 = 1875363, B = 1080209170, arrivals 184/184. -/
theorem cell8_arrivals :
    iter 184 1080209170 = 1 ∧ iter 184 9721882529 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1080209170 ↔ P 9721882529 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 121660751. -/
theorem cell8_meet : iter 19 1080209170 = iter 19 9721882529 := by
  decide +kernel
/-- Cell 9 at j = 3662: u = 675 + 3662*1024 = 3750563, B = 2160324370, arrivals 85/193. -/
theorem cell9_arrivals :
    iter 85 2160324370 = 1 ∧ iter 193 19442919329 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2160324370 ↔ P 19442919329 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 192, value 2. -/
theorem cell9_meet : iter 192 2160324370 = iter 192 19442919329 := by
  decide +kernel
/-- Cell 10 at j = 3662: u = 163 + 3662*2048 = 7499939, B = 4319964946, arrivals 167/197. -/
theorem cell10_arrivals :
    iter 167 4319964946 = 1 ∧ iter 197 38879684513 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4319964946 ↔ P 38879684513 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 196, value 2. -/
theorem cell10_meet : iter 196 4319964946 = iter 196 38879684513 := by
  decide +kernel
/-- Cell 11 at j = 3662: u = 1187 + 3662*4096 = 15000739, B = 8640425746, arrivals 225/225. -/
theorem cell11_arrivals :
    iter 225 8640425746 = 1 ∧ iter 225 77763831713 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8640425746 ↔ P 77763831713 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 29, value 25659110. -/
theorem cell11_meet : iter 29 8640425746 = iter 29 77763831713 := by
  decide +kernel
/-- Cell 12 at j = 3662: u = 7331 + 3662*8192 = 30006435, B = 17283706642, arrivals 131/131. -/
theorem cell12_arrivals :
    iter 131 17283706642 = 1 ∧ iter 131 155553359777 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17283706642 ↔ P 155553359777 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 63, value 385823. -/
theorem cell12_meet : iter 63 17283706642 = iter 63 155553359777 := by
  decide +kernel
/-- Cell 13 at j = 3662: u = 3235 + 3662*16384 = 60001443, B = 34560831250, arrivals 200/208. -/
theorem cell13_arrivals :
    iter 200 34560831250 = 1 ∧ iter 208 311047481249 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34560831250 ↔ P 311047481249 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 207, value 2. -/
theorem cell13_meet : iter 207 34560831250 = iter 207 311047481249 := by
  decide +kernel
/-- Cell 14 at j = 3662: u = 11427 + 3662*32768 = 120007843, B = 69124517650, arrivals 190/190. -/
theorem cell14_arrivals :
    iter 190 69124517650 = 1 ∧ iter 190 622120658849 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 69124517650 ↔ P 622120658849 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 90, value 6113. -/
theorem cell14_meet : iter 90 69124517650 = iter 90 622120658849 := by
  decide +kernel
/-- Cell 16 at j = 3662: u = 27811 + 3662*131072 = 480013475, B = 276487761682, arrivals 119/192. -/
theorem cell16_arrivals :
    iter 119 276487761682 = 1 ∧ iter 192 2488389855137 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 276487761682 ↔ P 2488389855137 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 276487761682 ≠ iter k 2488389855137 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3662: u = 224419 + 3662*262144 = 960195747, B = 553072750354, arrivals 155/174. -/
theorem cell17_arrivals :
    iter 155 553072750354 = 1 ∧ iter 174 4977654753185 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 553072750354 ↔ P 4977654753185 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 553072750354 ≠ iter k 4977654753185 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3662: u = 93347 + 3662*524288 = 1920036003, B = 1105940737810, arrivals 137/137. -/
theorem cell18_arrivals :
    iter 137 1105940737810 = 1 ∧ iter 137 9953466640289 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1105940737810 ↔ P 9953466640289 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 50, value 30824759. -/
theorem cell18_meet : iter 50 1105940737810 = iter 50 9953466640289 := by
  decide +kernel
/-- Cell 28 at j = 3662: u = 409824419 + 3662*452984832 = 1659240279203, B = 955722400821010, arrivals 226/226. -/
theorem cell28_arrivals :
    iter 226 955722400821010 = 1 ∧ iter 226 8601501607389089 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 955722400821010 ↔ P 8601501607389089 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 202, value 692. -/
theorem cell28_meet : iter 202 955722400821010 = iter 202 8601501607389089 := by
  decide +kernel
/-- The 3 opposite-parity cells at j = 3662: [0, 16, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4218706 ≠ iter k 37968353 ∧
    iter k 276487761682 ≠ iter k 2488389855137 ∧
    iter k 553072750354 ≠ iter k 4977654753185 :=
  ⟨cell0_never_meet k, cell16_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ3662
