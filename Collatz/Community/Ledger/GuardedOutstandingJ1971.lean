set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1971.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1971, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1971 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1971.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1971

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










/-- Cell 0 at j = 1971: u = 0 + 1971*2 = 3942, B = 2270674, arrivals 145/145. -/
theorem cell0_arrivals :
    iter 145 2270674 = 1 ∧ iter 145 20436065 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2270674 ↔ P 20436065 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 37, value 172820. -/
theorem cell0_meet : iter 37 2270674 = iter 37 20436065 := by
  decide +kernel
/-- Cell 1 at j = 1971: u = 1 + 1971*4 = 7885, B = 4541842, arrivals 62/165. -/
theorem cell1_arrivals :
    iter 62 4541842 = 1 ∧ iter 165 40876577 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4541842 ↔ P 40876577 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 4541842 ≠ iter k 40876577 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1971: u = 7 + 1971*8 = 15775, B = 9086482, arrivals 90/142. -/
theorem cell2_arrivals :
    iter 90 9086482 = 1 ∧ iter 142 81778337 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9086482 ↔ P 81778337 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 141, value 2. -/
theorem cell2_meet : iter 141 9086482 = iter 141 81778337 := by
  decide +kernel
/-- Cell 3 at j = 1971: u = 11 + 1971*16 = 31547, B = 18171154, arrivals 129/129. -/
theorem cell3_arrivals :
    iter 129 18171154 = 1 ∧ iter 129 163540385 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18171154 ↔ P 163540385 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 40, value 1555868. -/
theorem cell3_meet : iter 40 18171154 = iter 40 163540385 := by
  decide +kernel
/-- Cell 4 at j = 1971: u = 19 + 1971*32 = 63091, B = 36340498, arrivals 168/144. -/
theorem cell4_arrivals :
    iter 168 36340498 = 1 ∧ iter 144 327064481 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36340498 ↔ P 327064481 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 167, value 2. -/
theorem cell4_meet : iter 167 36340498 = iter 167 327064481 := by
  decide +kernel
/-- Cell 5 at j = 1971: u = 3 + 1971*64 = 126147, B = 72660754, arrivals 150/145. -/
theorem cell5_arrivals :
    iter 150 72660754 = 1 ∧ iter 145 653946785 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 72660754 ↔ P 653946785 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 72660754 ≠ iter k 653946785 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1971: u = 99 + 1971*128 = 252387, B = 145374994, arrivals 170/151. -/
theorem cell6_arrivals :
    iter 170 145374994 = 1 ∧ iter 151 1308374945 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 145374994 ↔ P 1308374945 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 145374994 ≠ iter k 1308374945 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1971: u = 35 + 1971*256 = 504611, B = 290656018, arrivals 152/152. -/
theorem cell7_arrivals :
    iter 152 290656018 = 1 ∧ iter 152 2615904161 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 290656018 ↔ P 2615904161 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 19, value 98207174. -/
theorem cell7_meet : iter 19 290656018 = iter 19 2615904161 := by
  decide +kernel
/-- Cell 8 at j = 1971: u = 419 + 1971*512 = 1009571, B = 581512978, arrivals 88/134. -/
theorem cell8_arrivals :
    iter 88 581512978 = 1 ∧ iter 134 5233616801 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 581512978 ↔ P 5233616801 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 133, value 2. -/
theorem cell8_meet : iter 133 581512978 = iter 133 5233616801 := by
  decide +kernel
/-- Cell 9 at j = 1971: u = 675 + 1971*1024 = 2018979, B = 1162931986, arrivals 173/165. -/
theorem cell9_arrivals :
    iter 173 1162931986 = 1 ∧ iter 165 10466387873 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1162931986 ↔ P 10466387873 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 172, value 2. -/
theorem cell9_meet : iter 172 1162931986 = iter 172 10466387873 := by
  decide +kernel
/-- Cell 10 at j = 1971: u = 163 + 1971*2048 = 4036771, B = 2325180178, arrivals 128/101. -/
theorem cell10_arrivals :
    iter 128 2325180178 = 1 ∧ iter 101 20926621601 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2325180178 ↔ P 20926621601 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2325180178 ≠ iter k 20926621601 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1971: u = 1187 + 1971*4096 = 8074403, B = 4650856210, arrivals 151/183. -/
theorem cell11_arrivals :
    iter 151 4650856210 = 1 ∧ iter 183 41857705889 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4650856210 ↔ P 41857705889 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 182, value 2. -/
theorem cell11_meet : iter 182 4650856210 = iter 182 41857705889 := by
  decide +kernel
/-- Cell 12 at j = 1971: u = 7331 + 1971*8192 = 16153763, B = 9304567570, arrivals 168/168. -/
theorem cell12_arrivals :
    iter 168 9304567570 = 1 ∧ iter 168 83741108129 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9304567570 ↔ P 83741108129 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 114, value 18992. -/
theorem cell12_meet : iter 114 9304567570 = iter 114 83741108129 := by
  decide +kernel
/-- Cell 13 at j = 1971: u = 3235 + 1971*16384 = 32296099, B = 18602553106, arrivals 280/131. -/
theorem cell13_arrivals :
    iter 280 18602553106 = 1 ∧ iter 131 167422977953 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18602553106 ↔ P 167422977953 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 18602553106 ≠ iter k 167422977953 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1971: u = 11427 + 1971*32768 = 64597155, B = 37207961362, arrivals 140/281. -/
theorem cell14_arrivals :
    iter 140 37207961362 = 1 ∧ iter 281 334871652257 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37207961362 ↔ P 334871652257 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 37207961362 ≠ iter k 334871652257 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1971: u = 27811 + 1971*131072 = 258370723, B = 148821536530, arrivals 156/172. -/
theorem cell16_arrivals :
    iter 156 148821536530 = 1 ∧ iter 172 1339393828769 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 148821536530 ↔ P 1339393828769 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 171, value 2. -/
theorem cell16_meet : iter 171 148821536530 = iter 171 1339393828769 := by
  decide +kernel
/-- Cell 17 at j = 1971: u = 224419 + 1971*262144 = 516910243, B = 297740300050, arrivals 143/246. -/
theorem cell17_arrivals :
    iter 143 297740300050 = 1 ∧ iter 246 2679662700449 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 297740300050 ↔ P 2679662700449 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 297740300050 ≠ iter k 2679662700449 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1971: u = 93347 + 1971*524288 = 1033464995, B = 595275837202, arrivals 163/285. -/
theorem cell18_arrivals :
    iter 163 595275837202 = 1 ∧ iter 285 5357482534817 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 595275837202 ↔ P 5357482534817 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 284, value 2. -/
theorem cell18_meet : iter 284 595275837202 = iter 284 5357482534817 := by
  decide +kernel
/-- Cell 28 at j = 1971: u = 409824419 + 1971*452984832 = 893242928291, B = 514507926695698, arrivals 263/244. -/
theorem cell28_arrivals :
    iter 263 514507926695698 = 1 ∧ iter 244 4630571340261281 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 514507926695698 ↔ P 4630571340261281 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 514507926695698 ≠ iter k 4630571340261281 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 1971: [1, 5, 6, 10, 13, 14, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4541842 ≠ iter k 40876577 ∧
    iter k 72660754 ≠ iter k 653946785 ∧
    iter k 145374994 ≠ iter k 1308374945 ∧
    iter k 2325180178 ≠ iter k 20926621601 ∧
    iter k 18602553106 ≠ iter k 167422977953 ∧
    iter k 37207961362 ≠ iter k 334871652257 ∧
    iter k 297740300050 ≠ iter k 2679662700449 ∧
    iter k 514507926695698 ≠ iter k 4630571340261281 :=
  ⟨cell1_never_meet k, cell5_never_meet k, cell6_never_meet k, cell10_never_meet k, cell13_never_meet k, cell14_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1971
