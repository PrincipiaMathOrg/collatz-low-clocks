set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 837.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 837, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 837 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 837.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ837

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










/-- Cell 0 at j = 837: u = 0 + 837*2 = 1674, B = 964306, arrivals 50/139. -/
theorem cell0_arrivals :
    iter 50 964306 = 1 ∧ iter 139 8678753 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 964306 ↔ P 8678753 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 964306 ≠ iter k 8678753 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 837: u = 1 + 837*4 = 3349, B = 1929106, arrivals 86/140. -/
theorem cell1_arrivals :
    iter 86 1929106 = 1 ∧ iter 140 17361953 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1929106 ↔ P 17361953 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 139, value 2. -/
theorem cell1_meet : iter 139 1929106 = iter 139 17361953 := by
  decide +kernel
/-- Cell 2 at j = 837: u = 7 + 837*8 = 6703, B = 3861010, arrivals 84/152. -/
theorem cell2_arrivals :
    iter 84 3861010 = 1 ∧ iter 152 34749089 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3861010 ↔ P 34749089 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 151, value 2. -/
theorem cell2_meet : iter 151 3861010 = iter 151 34749089 := by
  decide +kernel
/-- Cell 3 at j = 837: u = 11 + 837*16 = 13403, B = 7720210, arrivals 85/153. -/
theorem cell3_arrivals :
    iter 85 7720210 = 1 ∧ iter 153 69481889 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7720210 ↔ P 69481889 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 152, value 2. -/
theorem cell3_meet : iter 152 7720210 = iter 152 69481889 := by
  decide +kernel
/-- Cell 4 at j = 837: u = 19 + 837*32 = 26803, B = 15438610, arrivals 124/154. -/
theorem cell4_arrivals :
    iter 124 15438610 = 1 ∧ iter 154 138947489 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15438610 ↔ P 138947489 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 153, value 2. -/
theorem cell4_meet : iter 153 15438610 = iter 153 138947489 := by
  decide +kernel
/-- Cell 5 at j = 837: u = 3 + 837*64 = 53571, B = 30856978, arrivals 144/144. -/
theorem cell5_arrivals :
    iter 144 30856978 = 1 ∧ iter 144 277712801 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30856978 ↔ P 277712801 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 78, value 47. -/
theorem cell5_meet : iter 78 30856978 = iter 78 277712801 := by
  decide +kernel
/-- Cell 6 at j = 837: u = 99 + 837*128 = 107235, B = 61767442, arrivals 88/137. -/
theorem cell6_arrivals :
    iter 88 61767442 = 1 ∧ iter 137 555906977 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 61767442 ↔ P 555906977 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 61767442 ≠ iter k 555906977 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 837: u = 35 + 837*256 = 214307, B = 123440914, arrivals 127/230. -/
theorem cell7_arrivals :
    iter 127 123440914 = 1 ∧ iter 230 1110968225 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 123440914 ↔ P 1110968225 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 123440914 ≠ iter k 1110968225 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 837: u = 419 + 837*512 = 428963, B = 247082770, arrivals 90/231. -/
theorem cell8_arrivals :
    iter 90 247082770 = 1 ∧ iter 231 2223744929 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 247082770 ↔ P 2223744929 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 247082770 ≠ iter k 2223744929 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 837: u = 675 + 837*1024 = 857763, B = 494071570, arrivals 140/140. -/
theorem cell9_arrivals :
    iter 140 494071570 = 1 ∧ iter 140 4446644129 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 494071570 ↔ P 4446644129 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 34, value 11141732. -/
theorem cell9_meet : iter 34 494071570 = iter 34 4446644129 := by
  decide +kernel
/-- Cell 10 at j = 837: u = 163 + 837*2048 = 1714339, B = 987459346, arrivals 149/214. -/
theorem cell10_arrivals :
    iter 149 987459346 = 1 ∧ iter 214 8887134113 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 987459346 ↔ P 8887134113 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 987459346 ≠ iter k 8887134113 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 837: u = 1187 + 837*4096 = 3429539, B = 1975414546, arrivals 188/131. -/
theorem cell11_arrivals :
    iter 188 1975414546 = 1 ∧ iter 131 17778730913 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1975414546 ↔ P 17778730913 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 1975414546 ≠ iter k 17778730913 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 837: u = 7331 + 837*8192 = 6864035, B = 3953684242, arrivals 162/216. -/
theorem cell12_arrivals :
    iter 162 3953684242 = 1 ∧ iter 216 35583158177 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3953684242 ↔ P 35583158177 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 215, value 2. -/
theorem cell12_meet : iter 215 3953684242 = iter 215 35583158177 := by
  decide +kernel
/-- Cell 13 at j = 837: u = 3235 + 837*16384 = 13716643, B = 7900786450, arrivals 152/160. -/
theorem cell13_arrivals :
    iter 152 7900786450 = 1 ∧ iter 160 71107078049 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7900786450 ↔ P 71107078049 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 159, value 2. -/
theorem cell13_meet : iter 159 7900786450 = iter 159 71107078049 := by
  decide +kernel
/-- Cell 14 at j = 837: u = 11427 + 837*32768 = 27438243, B = 15804428050, arrivals 153/153. -/
theorem cell14_arrivals :
    iter 153 15804428050 = 1 ∧ iter 153 142239852449 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15804428050 ↔ P 142239852449 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 57, value 836264. -/
theorem cell14_meet : iter 57 15804428050 = iter 57 142239852449 := by
  decide +kernel
/-- Cell 16 at j = 837: u = 27811 + 837*131072 = 109735075, B = 63207403282, arrivals 163/163. -/
theorem cell16_arrivals :
    iter 163 63207403282 = 1 ∧ iter 163 568866629537 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 63207403282 ↔ P 568866629537 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 112, value 2126. -/
theorem cell16_meet : iter 112 63207403282 = iter 112 568866629537 := by
  decide +kernel
/-- Cell 17 at j = 837: u = 224419 + 837*262144 = 219638947, B = 126512033554, arrivals 137/240. -/
theorem cell17_arrivals :
    iter 137 126512033554 = 1 ∧ iter 240 1138608301985 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 126512033554 ↔ P 1138608301985 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 126512033554 ≠ iter k 1138608301985 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 837: u = 93347 + 837*524288 = 438922403, B = 252819304210, arrivals 138/138. -/
theorem cell18_arrivals :
    iter 138 252819304210 = 1 ∧ iter 138 2275373737889 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 252819304210 ↔ P 2275373737889 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 67, value 28570853. -/
theorem cell18_meet : iter 67 252819304210 = iter 67 2275373737889 := by
  decide +kernel
/-- Cell 28 at j = 837: u = 409824419 + 837*452984832 = 379558128803, B = 218625482190610, arrivals 143/292. -/
theorem cell28_arrivals :
    iter 143 218625482190610 = 1 ∧ iter 292 1967629339715489 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 218625482190610 ↔ P 1967629339715489 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 218625482190610 ≠ iter k 1967629339715489 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 837: [0, 6, 7, 8, 10, 11, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 964306 ≠ iter k 8678753 ∧
    iter k 61767442 ≠ iter k 555906977 ∧
    iter k 123440914 ≠ iter k 1110968225 ∧
    iter k 247082770 ≠ iter k 2223744929 ∧
    iter k 987459346 ≠ iter k 8887134113 ∧
    iter k 1975414546 ≠ iter k 17778730913 ∧
    iter k 126512033554 ≠ iter k 1138608301985 ∧
    iter k 218625482190610 ≠ iter k 1967629339715489 :=
  ⟨cell0_never_meet k, cell6_never_meet k, cell7_never_meet k, cell8_never_meet k, cell10_never_meet k, cell11_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ837
