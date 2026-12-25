set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 890.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 890, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 890 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 890.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ890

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










/-- Cell 0 at j = 890: u = 0 + 890*2 = 1780, B = 1025362, arrivals 82/147. -/
theorem cell0_arrivals :
    iter 82 1025362 = 1 ∧ iter 147 9228257 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1025362 ↔ P 9228257 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1025362 ≠ iter k 9228257 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 890: u = 1 + 890*4 = 3561, B = 2051218, arrivals 64/129. -/
theorem cell1_arrivals :
    iter 64 2051218 = 1 ∧ iter 129 18460961 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2051218 ↔ P 18460961 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 2051218 ≠ iter k 18460961 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 890: u = 7 + 890*8 = 7127, B = 4105234, arrivals 65/111. -/
theorem cell2_arrivals :
    iter 65 4105234 = 1 ∧ iter 111 36947105 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4105234 ↔ P 36947105 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 110, value 2. -/
theorem cell2_meet : iter 110 4105234 = iter 110 36947105 := by
  decide +kernel
/-- Cell 3 at j = 890: u = 11 + 890*16 = 14251, B = 8208658, arrivals 93/123. -/
theorem cell3_arrivals :
    iter 93 8208658 = 1 ∧ iter 123 73877921 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8208658 ↔ P 73877921 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 122, value 2. -/
theorem cell3_meet : iter 122 8208658 = iter 122 73877921 := by
  decide +kernel
/-- Cell 4 at j = 890: u = 19 + 890*32 = 28499, B = 16415506, arrivals 78/124. -/
theorem cell4_arrivals :
    iter 78 16415506 = 1 ∧ iter 124 147739553 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16415506 ↔ P 147739553 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 123, value 2. -/
theorem cell4_meet : iter 123 16415506 = iter 123 147739553 := by
  decide +kernel
/-- Cell 5 at j = 890: u = 3 + 890*64 = 56963, B = 32810770, arrivals 152/152. -/
theorem cell5_arrivals :
    iter 152 32810770 = 1 ∧ iter 152 295296929 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32810770 ↔ P 295296929 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 30, value 1315397. -/
theorem cell5_meet : iter 30 32810770 = iter 30 295296929 := by
  decide +kernel
/-- Cell 6 at j = 890: u = 99 + 890*128 = 114019, B = 65675026, arrivals 218/118. -/
theorem cell6_arrivals :
    iter 218 65675026 = 1 ∧ iter 118 591075233 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 65675026 ↔ P 591075233 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 217, value 2. -/
theorem cell6_meet : iter 217 65675026 = iter 217 591075233 := by
  decide +kernel
/-- Cell 7 at j = 890: u = 35 + 890*256 = 227875, B = 131256082, arrivals 165/146. -/
theorem cell7_arrivals :
    iter 165 131256082 = 1 ∧ iter 146 1181304737 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 131256082 ↔ P 1181304737 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 131256082 ≠ iter k 1181304737 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 890: u = 419 + 890*512 = 456099, B = 262713106, arrivals 128/128. -/
theorem cell8_arrivals :
    iter 128 262713106 = 1 ∧ iter 128 2364417953 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 262713106 ↔ P 2364417953 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 22, value 99861518. -/
theorem cell8_meet : iter 22 262713106 = iter 22 2364417953 := by
  decide +kernel
/-- Cell 9 at j = 890: u = 675 + 890*1024 = 912035, B = 525332242, arrivals 164/164. -/
theorem cell9_arrivals :
    iter 164 525332242 = 1 ∧ iter 164 4727990177 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 525332242 ↔ P 4727990177 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 82, value 25996565. -/
theorem cell9_meet : iter 82 525332242 = iter 82 4727990177 := by
  decide +kernel
/-- Cell 10 at j = 890: u = 163 + 890*2048 = 1822883, B = 1049980690, arrivals 92/157. -/
theorem cell10_arrivals :
    iter 92 1049980690 = 1 ∧ iter 157 9449826209 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1049980690 ↔ P 9449826209 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1049980690 ≠ iter k 9449826209 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 890: u = 1187 + 890*4096 = 3646627, B = 2100457234, arrivals 139/120. -/
theorem cell11_arrivals :
    iter 139 2100457234 = 1 ∧ iter 120 18904115105 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2100457234 ↔ P 18904115105 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 2100457234 ≠ iter k 18904115105 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 890: u = 7331 + 890*8192 = 7298211, B = 4203769618, arrivals 135/124. -/
theorem cell12_arrivals :
    iter 135 4203769618 = 1 ∧ iter 124 37833926561 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4203769618 ↔ P 37833926561 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 4203769618 ≠ iter k 37833926561 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 890: u = 3235 + 890*16384 = 14584995, B = 8400957202, arrivals 141/141. -/
theorem cell13_arrivals :
    iter 141 8400957202 = 1 ∧ iter 141 75608614817 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8400957202 ↔ P 75608614817 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 66, value 290. -/
theorem cell13_meet : iter 66 8400957202 = iter 66 75608614817 := by
  decide +kernel
/-- Cell 14 at j = 890: u = 11427 + 890*32768 = 29174947, B = 16804769554, arrivals 153/137. -/
theorem cell14_arrivals :
    iter 153 16804769554 = 1 ∧ iter 137 151242925985 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16804769554 ↔ P 151242925985 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 152, value 2. -/
theorem cell14_meet : iter 152 16804769554 = iter 152 151242925985 := by
  decide +kernel
/-- Cell 16 at j = 890: u = 27811 + 890*131072 = 116681891, B = 67208769298, arrivals 136/144. -/
theorem cell16_arrivals :
    iter 136 67208769298 = 1 ∧ iter 144 604878923681 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 67208769298 ↔ P 604878923681 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 143, value 2. -/
theorem cell16_meet : iter 143 67208769298 = iter 143 604878923681 := by
  decide +kernel
/-- Cell 17 at j = 890: u = 224419 + 890*262144 = 233532579, B = 134514765586, arrivals 126/140. -/
theorem cell17_arrivals :
    iter 126 134514765586 = 1 ∧ iter 140 1210632890273 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 134514765586 ↔ P 1210632890273 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 139, value 2. -/
theorem cell17_meet : iter 139 134514765586 = iter 139 1210632890273 := by
  decide +kernel
/-- Cell 18 at j = 890: u = 93347 + 890*524288 = 466709667, B = 268824768274, arrivals 127/157. -/
theorem cell18_arrivals :
    iter 127 268824768274 = 1 ∧ iter 157 2419422914465 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 268824768274 ↔ P 2419422914465 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 156, value 2. -/
theorem cell18_meet : iter 156 268824768274 = iter 156 2419422914465 := by
  decide +kernel
/-- Cell 28 at j = 890: u = 409824419 + 890*452984832 = 403566324899, B = 232454203141906, arrivals 254/330. -/
theorem cell28_arrivals :
    iter 254 232454203141906 = 1 ∧ iter 330 2092087828277153 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 232454203141906 ↔ P 2092087828277153 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 329, value 2. -/
theorem cell28_meet : iter 329 232454203141906 = iter 329 2092087828277153 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 890: [0, 1, 7, 10, 11, 12]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1025362 ≠ iter k 9228257 ∧
    iter k 2051218 ≠ iter k 18460961 ∧
    iter k 131256082 ≠ iter k 1181304737 ∧
    iter k 1049980690 ≠ iter k 9449826209 ∧
    iter k 2100457234 ≠ iter k 18904115105 ∧
    iter k 4203769618 ≠ iter k 37833926561 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell7_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k⟩

end GuardedOutstandingJ890
