set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3137.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3137, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3137 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3137.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3137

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










/-- Cell 0 at j = 3137: u = 0 + 3137*2 = 6274, B = 3613906, arrivals 133/95. -/
theorem cell0_arrivals :
    iter 133 3613906 = 1 ∧ iter 95 32525153 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3613906 ↔ P 32525153 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 132, value 2. -/
theorem cell0_meet : iter 132 3613906 = iter 132 32525153 := by
  decide +kernel
/-- Cell 1 at j = 3137: u = 1 + 3137*4 = 12549, B = 7228306, arrivals 64/153. -/
theorem cell1_arrivals :
    iter 64 7228306 = 1 ∧ iter 153 65054753 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7228306 ↔ P 65054753 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 7228306 ≠ iter k 65054753 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3137: u = 7 + 3137*8 = 25103, B = 14459410, arrivals 89/135. -/
theorem cell2_arrivals :
    iter 89 14459410 = 1 ∧ iter 135 130134689 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14459410 ↔ P 130134689 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 134, value 2. -/
theorem cell2_meet : iter 134 14459410 = iter 134 130134689 := by
  decide +kernel
/-- Cell 3 at j = 3137: u = 11 + 3137*16 = 50203, B = 28917010, arrivals 98/98. -/
theorem cell3_arrivals :
    iter 98 28917010 = 1 ∧ iter 98 260253089 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28917010 ↔ P 260253089 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 76, value 173. -/
theorem cell3_meet : iter 76 28917010 = iter 76 260253089 := by
  decide +kernel
/-- Cell 4 at j = 3137: u = 19 + 3137*32 = 100403, B = 57832210, arrivals 156/99. -/
theorem cell4_arrivals :
    iter 156 57832210 = 1 ∧ iter 99 520489889 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 57832210 ↔ P 520489889 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 57832210 ≠ iter k 520489889 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3137: u = 3 + 3137*64 = 200771, B = 115644178, arrivals 165/165. -/
theorem cell5_arrivals :
    iter 165 115644178 = 1 ∧ iter 165 1040797601 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 115644178 ↔ P 1040797601 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 27, value 37089758. -/
theorem cell5_meet : iter 27 115644178 = iter 27 1040797601 := by
  decide +kernel
/-- Cell 6 at j = 3137: u = 99 + 3137*128 = 401635, B = 231341842, arrivals 242/139. -/
theorem cell6_arrivals :
    iter 242 231341842 = 1 ∧ iter 139 2082076577 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 231341842 ↔ P 2082076577 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 231341842 ≠ iter k 2082076577 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3137: u = 35 + 3137*256 = 803107, B = 462589714, arrivals 140/140. -/
theorem cell7_arrivals :
    iter 140 462589714 = 1 ∧ iter 140 4163307425 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 462589714 ↔ P 4163307425 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 69466808. -/
theorem cell7_meet : iter 17 462589714 = iter 17 4163307425 := by
  decide +kernel
/-- Cell 8 at j = 3137: u = 419 + 3137*512 = 1606563, B = 925380370, arrivals 103/103. -/
theorem cell8_arrivals :
    iter 103 925380370 = 1 ∧ iter 103 8328423329 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 925380370 ↔ P 8328423329 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 23, value 175876049. -/
theorem cell8_meet : iter 23 925380370 = iter 23 8328423329 := by
  decide +kernel
/-- Cell 9 at j = 3137: u = 675 + 3137*1024 = 3212963, B = 1850666770, arrivals 172/104. -/
theorem cell9_arrivals :
    iter 172 1850666770 = 1 ∧ iter 104 16656000929 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1850666770 ↔ P 16656000929 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 171, value 2. -/
theorem cell9_meet : iter 171 1850666770 = iter 171 16656000929 := by
  decide +kernel
/-- Cell 10 at j = 3137: u = 163 + 3137*2048 = 6424739, B = 3700649746, arrivals 170/170. -/
theorem cell10_arrivals :
    iter 170 3700649746 = 1 ∧ iter 170 33305847713 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3700649746 ↔ P 33305847713 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 109, value 26858. -/
theorem cell10_meet : iter 109 3700649746 = iter 109 33305847713 := by
  decide +kernel
/-- Cell 11 at j = 3137: u = 1187 + 3137*4096 = 12850339, B = 7401795346, arrivals 144/144. -/
theorem cell11_arrivals :
    iter 144 7401795346 = 1 ∧ iter 144 66616158113 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7401795346 ↔ P 66616158113 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 43, value 26406749. -/
theorem cell11_meet : iter 43 7401795346 = iter 43 66616158113 := by
  decide +kernel
/-- Cell 12 at j = 3137: u = 7331 + 3137*8192 = 25705635, B = 14806445842, arrivals 99/145. -/
theorem cell12_arrivals :
    iter 99 14806445842 = 1 ∧ iter 145 133258012577 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14806445842 ↔ P 133258012577 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 144, value 2. -/
theorem cell12_meet : iter 144 14806445842 = iter 144 133258012577 := by
  decide +kernel
/-- Cell 13 at j = 3137: u = 3235 + 3137*16384 = 51399843, B = 29606309650, arrivals 108/108. -/
theorem cell13_arrivals :
    iter 108 29606309650 = 1 ∧ iter 108 266456786849 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29606309650 ↔ P 266456786849 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 58, value 2349848. -/
theorem cell13_meet : iter 58 29606309650 = iter 58 266456786849 := by
  decide +kernel
/-- Cell 14 at j = 3137: u = 11427 + 3137*32768 = 102804643, B = 59215474450, arrivals 166/174. -/
theorem cell14_arrivals :
    iter 166 59215474450 = 1 ∧ iter 174 532939270049 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 59215474450 ↔ P 532939270049 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 173, value 2. -/
theorem cell14_meet : iter 173 59215474450 = iter 173 532939270049 := by
  decide +kernel
/-- Cell 16 at j = 3137: u = 27811 + 3137*131072 = 411200675, B = 236851588882, arrivals 114/133. -/
theorem cell16_arrivals :
    iter 114 236851588882 = 1 ∧ iter 133 2131664299937 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 236851588882 ↔ P 2131664299937 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 236851588882 ≠ iter k 2131664299937 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3137: u = 224419 + 3137*262144 = 822570147, B = 473800404754, arrivals 150/207. -/
theorem cell17_arrivals :
    iter 150 473800404754 = 1 ∧ iter 207 4264203642785 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 473800404754 ↔ P 4264203642785 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 473800404754 ≠ iter k 4264203642785 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3137: u = 93347 + 3137*524288 = 1644784803, B = 947396046610, arrivals 254/254. -/
theorem cell18_arrivals :
    iter 254 947396046610 = 1 ∧ iter 254 8526564419489 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 947396046610 ↔ P 8526564419489 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 97, value 1430750. -/
theorem cell18_meet : iter 97 947396046610 = iter 97 8526564419489 := by
  decide +kernel
/-- Cell 28 at j = 3137: u = 409824419 + 3137*452984832 = 1421423242403, B = 818739787624210, arrivals 156/156. -/
theorem cell28_arrivals :
    iter 156 818739787624210 = 1 ∧ iter 156 7368658088617889 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 818739787624210 ↔ P 7368658088617889 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 48, value 10142177303. -/
theorem cell28_meet : iter 48 818739787624210 = iter 48 7368658088617889 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 3137: [1, 4, 6, 16, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 7228306 ≠ iter k 65054753 ∧
    iter k 57832210 ≠ iter k 520489889 ∧
    iter k 231341842 ≠ iter k 2082076577 ∧
    iter k 236851588882 ≠ iter k 2131664299937 ∧
    iter k 473800404754 ≠ iter k 4264203642785 :=
  ⟨cell1_never_meet k, cell4_never_meet k, cell6_never_meet k, cell16_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ3137
