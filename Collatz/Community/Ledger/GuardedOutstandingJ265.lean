set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 265.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 265, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 265 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 265.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ265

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










/-- Cell 0 at j = 265: u = 0 + 265*2 = 530, B = 305362, arrivals 66/74. -/
theorem cell0_arrivals :
    iter 66 305362 = 1 ∧ iter 74 2748257 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 305362 ↔ P 2748257 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 73, value 2. -/
theorem cell0_meet : iter 73 305362 = iter 73 2748257 := by
  decide +kernel
/-- Cell 1 at j = 265: u = 1 + 265*4 = 1061, B = 611218, arrivals 94/67. -/
theorem cell1_arrivals :
    iter 94 611218 = 1 ∧ iter 67 5500961 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 611218 ↔ P 5500961 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 611218 ≠ iter k 5500961 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 265: u = 7 + 265*8 = 2127, B = 1225234, arrivals 79/114. -/
theorem cell2_arrivals :
    iter 79 1225234 = 1 ∧ iter 114 11027105 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1225234 ↔ P 11027105 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 1225234 ≠ iter k 11027105 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 265: u = 11 + 265*16 = 4251, B = 2448658, arrivals 134/77. -/
theorem cell3_arrivals :
    iter 134 2448658 = 1 ∧ iter 77 22037921 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2448658 ↔ P 22037921 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 2448658 ≠ iter k 22037921 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 265: u = 19 + 265*32 = 8499, B = 4895506, arrivals 116/116. -/
theorem cell4_arrivals :
    iter 116 4895506 = 1 ∧ iter 116 44059553 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4895506 ↔ P 44059553 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 72, value 37811. -/
theorem cell4_meet : iter 72 4895506 = iter 72 44059553 := by
  decide +kernel
/-- Cell 5 at j = 265: u = 3 + 265*64 = 16963, B = 9770770, arrivals 117/117. -/
theorem cell5_arrivals :
    iter 117 9770770 = 1 ∧ iter 117 87936929 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9770770 ↔ P 87936929 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 20, value 1650680. -/
theorem cell5_meet : iter 20 9770770 = iter 20 87936929 := by
  decide +kernel
/-- Cell 6 at j = 265: u = 99 + 265*128 = 34019, B = 19595026, arrivals 80/80. -/
theorem cell6_arrivals :
    iter 80 19595026 = 1 ∧ iter 80 176355233 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19595026 ↔ P 176355233 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 41, value 279632. -/
theorem cell6_meet : iter 41 19595026 = iter 41 176355233 := by
  decide +kernel
/-- Cell 7 at j = 265: u = 35 + 265*256 = 67875, B = 39096082, arrivals 176/176. -/
theorem cell7_arrivals :
    iter 176 39096082 = 1 ∧ iter 176 351864737 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39096082 ↔ P 351864737 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 5871035. -/
theorem cell7_meet : iter 17 39096082 = iter 17 351864737 := by
  decide +kernel
/-- Cell 8 at j = 265: u = 419 + 265*512 = 136099, B = 78393106, arrivals 120/120. -/
theorem cell8_arrivals :
    iter 120 78393106 = 1 ∧ iter 120 705537953 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 78393106 ↔ P 705537953 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 4414592. -/
theorem cell8_meet : iter 20 78393106 = iter 20 705537953 := by
  decide +kernel
/-- Cell 9 at j = 265: u = 675 + 265*1024 = 272035, B = 156692242, arrivals 140/140. -/
theorem cell9_arrivals :
    iter 140 156692242 = 1 ∧ iter 140 1410230177 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 156692242 ↔ P 1410230177 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 21, value 4411946. -/
theorem cell9_meet : iter 21 156692242 = iter 21 1410230177 := by
  decide +kernel
/-- Cell 10 at j = 265: u = 163 + 265*2048 = 542883, B = 312700690, arrivals 122/141. -/
theorem cell10_arrivals :
    iter 122 312700690 = 1 ∧ iter 141 2814306209 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 312700690 ↔ P 2814306209 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 312700690 ≠ iter k 2814306209 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 265: u = 1187 + 265*4096 = 1086627, B = 625897234, arrivals 134/272. -/
theorem cell11_arrivals :
    iter 134 625897234 = 1 ∧ iter 272 5633075105 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 625897234 ↔ P 5633075105 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 271, value 2. -/
theorem cell11_meet : iter 271 625897234 = iter 271 5633075105 := by
  decide +kernel
/-- Cell 12 at j = 265: u = 7331 + 265*8192 = 2178211, B = 1254649618, arrivals 208/124. -/
theorem cell12_arrivals :
    iter 208 1254649618 = 1 ∧ iter 124 11291846561 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1254649618 ↔ P 11291846561 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 207, value 2. -/
theorem cell12_meet : iter 207 1254649618 = iter 207 11291846561 := by
  decide +kernel
/-- Cell 13 at j = 265: u = 3235 + 265*16384 = 4344995, B = 2502717202, arrivals 152/125. -/
theorem cell13_arrivals :
    iter 152 2502717202 = 1 ∧ iter 125 22524454817 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2502717202 ↔ P 22524454817 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 2502717202 ≠ iter k 22524454817 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 265: u = 11427 + 265*32768 = 8694947, B = 5008289554, arrivals 126/229. -/
theorem cell14_arrivals :
    iter 126 5008289554 = 1 ∧ iter 229 45074605985 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5008289554 ↔ P 45074605985 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 5008289554 ≠ iter k 45074605985 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 265: u = 27811 + 265*131072 = 34761891, B = 20022849298, arrivals 90/250. -/
theorem cell16_arrivals :
    iter 90 20022849298 = 1 ∧ iter 250 180205643681 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20022849298 ↔ P 180205643681 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 249, value 2. -/
theorem cell16_meet : iter 249 20022849298 = iter 249 180205643681 := by
  decide +kernel
/-- Cell 17 at j = 265: u = 224419 + 265*262144 = 69692579, B = 40142925586, arrivals 194/129. -/
theorem cell17_arrivals :
    iter 194 40142925586 = 1 ∧ iter 129 361286330273 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 40142925586 ↔ P 361286330273 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 40142925586 ≠ iter k 361286330273 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 265: u = 93347 + 265*524288 = 139029667, B = 80081088274, arrivals 130/214. -/
theorem cell18_arrivals :
    iter 130 80081088274 = 1 ∧ iter 214 720729794465 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 80081088274 ↔ P 720729794465 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 213, value 2. -/
theorem cell18_meet : iter 213 80081088274 = iter 213 720729794465 := by
  decide +kernel
/-- Cell 28 at j = 265: u = 409824419 + 265*452984832 = 120450804899, B = 69379663621906, arrivals 192/284. -/
theorem cell28_arrivals :
    iter 192 69379663621906 = 1 ∧ iter 284 624416972597153 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 69379663621906 ↔ P 624416972597153 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 283, value 2. -/
theorem cell28_meet : iter 283 69379663621906 = iter 283 624416972597153 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 265: [1, 2, 3, 10, 13, 14, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 611218 ≠ iter k 5500961 ∧
    iter k 1225234 ≠ iter k 11027105 ∧
    iter k 2448658 ≠ iter k 22037921 ∧
    iter k 312700690 ≠ iter k 2814306209 ∧
    iter k 2502717202 ≠ iter k 22524454817 ∧
    iter k 5008289554 ≠ iter k 45074605985 ∧
    iter k 40142925586 ≠ iter k 361286330273 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell10_never_meet k, cell13_never_meet k, cell14_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ265
