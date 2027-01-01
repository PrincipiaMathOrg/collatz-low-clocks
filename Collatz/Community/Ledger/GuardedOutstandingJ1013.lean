set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1013.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1013, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1013 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1013.  For the 2 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1013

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










/-- Cell 0 at j = 1013: u = 0 + 1013*2 = 2026, B = 1167058, arrivals 125/125. -/
theorem cell0_arrivals :
    iter 125 1167058 = 1 ∧ iter 125 10503521 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1167058 ↔ P 10503521 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 44, value 695. -/
theorem cell0_meet : iter 44 1167058 = iter 44 10503521 := by
  decide +kernel
/-- Cell 1 at j = 1013: u = 1 + 1013*4 = 4053, B = 2334610, arrivals 107/202. -/
theorem cell1_arrivals :
    iter 107 2334610 = 1 ∧ iter 202 21011489 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2334610 ↔ P 21011489 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 2334610 ≠ iter k 21011489 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1013: u = 7 + 1013*8 = 8111, B = 4672018, arrivals 127/127. -/
theorem cell2_arrivals :
    iter 127 4672018 = 1 ∧ iter 127 42048161 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4672018 ↔ P 42048161 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 46, value 695. -/
theorem cell2_meet : iter 46 4672018 = iter 46 42048161 := by
  decide +kernel
/-- Cell 3 at j = 1013: u = 11 + 1013*16 = 16219, B = 9342226, arrivals 82/82. -/
theorem cell3_arrivals :
    iter 82 9342226 = 1 ∧ iter 82 84080033 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9342226 ↔ P 84080033 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 33, value 1264052. -/
theorem cell3_meet : iter 33 9342226 = iter 33 84080033 := by
  decide +kernel
/-- Cell 4 at j = 1013: u = 19 + 1013*32 = 32435, B = 18682642, arrivals 129/105. -/
theorem cell4_arrivals :
    iter 129 18682642 = 1 ∧ iter 105 168143777 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18682642 ↔ P 168143777 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 128, value 2. -/
theorem cell4_meet : iter 128 18682642 = iter 128 168143777 := by
  decide +kernel
/-- Cell 5 at j = 1013: u = 3 + 1013*64 = 64835, B = 37345042, arrivals 176/106. -/
theorem cell5_arrivals :
    iter 176 37345042 = 1 ∧ iter 106 336105377 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37345042 ↔ P 336105377 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 175, value 2. -/
theorem cell5_meet : iter 175 37345042 = iter 175 336105377 := by
  decide +kernel
/-- Cell 6 at j = 1013: u = 99 + 1013*128 = 129763, B = 74743570, arrivals 107/85. -/
theorem cell6_arrivals :
    iter 107 74743570 = 1 ∧ iter 85 672692129 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 74743570 ↔ P 672692129 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 106, value 2. -/
theorem cell6_meet : iter 106 74743570 = iter 106 672692129 := by
  decide +kernel
/-- Cell 7 at j = 1013: u = 35 + 1013*256 = 259363, B = 149393170, arrivals 140/170. -/
theorem cell7_arrivals :
    iter 140 149393170 = 1 ∧ iter 170 1344538529 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 149393170 ↔ P 1344538529 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 169, value 2. -/
theorem cell7_meet : iter 169 149393170 = iter 169 1344538529 := by
  decide +kernel
/-- Cell 8 at j = 1013: u = 419 + 1013*512 = 519075, B = 298987282, arrivals 87/87. -/
theorem cell8_arrivals :
    iter 87 298987282 = 1 ∧ iter 87 2690885537 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 298987282 ↔ P 2690885537 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 23, value 18941654. -/
theorem cell8_meet : iter 23 298987282 = iter 23 2690885537 := by
  decide +kernel
/-- Cell 9 at j = 1013: u = 675 + 1013*1024 = 1037987, B = 597880594, arrivals 134/134. -/
theorem cell9_arrivals :
    iter 134 597880594 = 1 ∧ iter 134 5380925345 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 597880594 ↔ P 5380925345 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 25, value 28408016. -/
theorem cell9_meet : iter 25 597880594 = iter 25 5380925345 := by
  decide +kernel
/-- Cell 10 at j = 1013: u = 163 + 1013*2048 = 2074787, B = 1195077394, arrivals 181/127. -/
theorem cell10_arrivals :
    iter 181 1195077394 = 1 ∧ iter 127 10755696545 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1195077394 ↔ P 10755696545 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 180, value 2. -/
theorem cell10_meet : iter 180 1195077394 = iter 180 10755696545 := by
  decide +kernel
/-- Cell 11 at j = 1013: u = 1187 + 1013*4096 = 4150435, B = 2390650642, arrivals 182/212. -/
theorem cell11_arrivals :
    iter 182 2390650642 = 1 ∧ iter 212 21515855777 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2390650642 ↔ P 21515855777 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 211, value 2. -/
theorem cell11_meet : iter 211 2390650642 = iter 211 21515855777 := by
  decide +kernel
/-- Cell 12 at j = 1013: u = 7331 + 1013*8192 = 8305827, B = 4784156434, arrivals 137/286. -/
theorem cell12_arrivals :
    iter 137 4784156434 = 1 ∧ iter 286 43057407905 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4784156434 ↔ P 43057407905 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 4784156434 ≠ iter k 43057407905 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1013: u = 3235 + 1013*16384 = 16600227, B = 9561730834, arrivals 198/92. -/
theorem cell13_arrivals :
    iter 198 9561730834 = 1 ∧ iter 92 86055577505 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9561730834 ↔ P 86055577505 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 197, value 2. -/
theorem cell13_meet : iter 197 9561730834 = iter 197 86055577505 := by
  decide +kernel
/-- Cell 14 at j = 1013: u = 11427 + 1013*32768 = 33205411, B = 19126316818, arrivals 185/185. -/
theorem cell14_arrivals :
    iter 185 19126316818 = 1 ∧ iter 185 172136851361 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19126316818 ↔ P 172136851361 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 160, value 4232. -/
theorem cell14_meet : iter 160 19126316818 = iter 160 172136851361 := by
  decide +kernel
/-- Cell 16 at j = 1013: u = 27811 + 1013*131072 = 132803747, B = 76494958354, arrivals 117/187. -/
theorem cell16_arrivals :
    iter 117 76494958354 = 1 ∧ iter 187 688454625185 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 76494958354 ↔ P 688454625185 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 186, value 2. -/
theorem cell16_meet : iter 186 76494958354 = iter 186 688454625185 := by
  decide +kernel
/-- Cell 17 at j = 1013: u = 224419 + 1013*262144 = 265776291, B = 153087143698, arrivals 161/283. -/
theorem cell17_arrivals :
    iter 161 153087143698 = 1 ∧ iter 283 1377784293281 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 153087143698 ↔ P 1377784293281 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 282, value 2. -/
theorem cell17_meet : iter 282 153087143698 = iter 282 1377784293281 := by
  decide +kernel
/-- Cell 18 at j = 1013: u = 93347 + 1013*524288 = 531197091, B = 305969524498, arrivals 151/151. -/
theorem cell18_arrivals :
    iter 151 305969524498 = 1 ∧ iter 151 2753725720481 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 305969524498 ↔ P 2753725720481 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 99, value 12836. -/
theorem cell18_meet : iter 99 305969524498 = iter 99 2753725720481 := by
  decide +kernel
/-- Cell 28 at j = 1013: u = 409824419 + 1013*452984832 = 459283459235, B = 264547272519442, arrivals 140/140. -/
theorem cell28_arrivals :
    iter 140 264547272519442 = 1 ∧ iter 140 2380925452674977 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 264547272519442 ↔ P 2380925452674977 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 76, value 6487895. -/
theorem cell28_meet : iter 76 264547272519442 = iter 76 2380925452674977 := by
  decide +kernel
/-- The 2 opposite-parity cells at j = 1013: [1, 12]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2334610 ≠ iter k 21011489 ∧
    iter k 4784156434 ≠ iter k 43057407905 :=
  ⟨cell1_never_meet k, cell12_never_meet k⟩

end GuardedOutstandingJ1013
