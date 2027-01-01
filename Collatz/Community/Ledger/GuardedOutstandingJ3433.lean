set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3433.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3433, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3433 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3433.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3433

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










/-- Cell 0 at j = 3433: u = 0 + 3433*2 = 6866, B = 3954898, arrivals 114/114. -/
theorem cell0_arrivals :
    iter 114 3954898 = 1 ∧ iter 114 35594081 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3954898 ↔ P 35594081 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 42, value 253973. -/
theorem cell0_meet : iter 42 3954898 = iter 42 35594081 := by
  decide +kernel
/-- Cell 1 at j = 3433: u = 1 + 3433*4 = 13733, B = 7910290, arrivals 85/188. -/
theorem cell1_arrivals :
    iter 85 7910290 = 1 ∧ iter 188 71192609 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7910290 ↔ P 71192609 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 7910290 ≠ iter k 71192609 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3433: u = 7 + 3433*8 = 27471, B = 15823378, arrivals 170/100. -/
theorem cell2_arrivals :
    iter 170 15823378 = 1 ∧ iter 100 142410401 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15823378 ↔ P 142410401 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 169, value 2. -/
theorem cell2_meet : iter 169 15823378 = iter 169 142410401 := by
  decide +kernel
/-- Cell 3 at j = 3433: u = 11 + 3433*16 = 54939, B = 31644946, arrivals 144/144. -/
theorem cell3_arrivals :
    iter 144 31644946 = 1 ∧ iter 144 284804513 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31644946 ↔ P 284804513 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 24, value 3007190. -/
theorem cell3_meet : iter 24 31644946 = iter 24 284804513 := by
  decide +kernel
/-- Cell 4 at j = 3433: u = 19 + 3433*32 = 109875, B = 63288082, arrivals 99/199. -/
theorem cell4_arrivals :
    iter 99 63288082 = 1 ∧ iter 199 569592737 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 63288082 ↔ P 569592737 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 198, value 2. -/
theorem cell4_meet : iter 198 63288082 = iter 198 569592737 := by
  decide +kernel
/-- Cell 5 at j = 3433: u = 3 + 3433*64 = 219715, B = 126555922, arrivals 200/135. -/
theorem cell5_arrivals :
    iter 200 126555922 = 1 ∧ iter 135 1139003297 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 126555922 ↔ P 1139003297 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 126555922 ≠ iter k 1139003297 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3433: u = 99 + 3433*128 = 439523, B = 253165330, arrivals 104/104. -/
theorem cell6_arrivals :
    iter 104 253165330 = 1 ∧ iter 104 2278487969 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 253165330 ↔ P 2278487969 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 30, value 30448487. -/
theorem cell6_meet : iter 30 253165330 = iter 30 2278487969 := by
  decide +kernel
/-- Cell 7 at j = 3433: u = 35 + 3433*256 = 878883, B = 506236690, arrivals 175/175. -/
theorem cell7_arrivals :
    iter 175 506236690 = 1 ∧ iter 175 4556130209 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 506236690 ↔ P 4556130209 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 76021247. -/
theorem cell7_meet : iter 17 506236690 = iter 17 4556130209 := by
  decide +kernel
/-- Cell 8 at j = 3433: u = 419 + 3433*512 = 1758115, B = 1012674322, arrivals 92/92. -/
theorem cell8_arrivals :
    iter 92 1012674322 = 1 ∧ iter 92 9114068897 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1012674322 ↔ P 9114068897 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 57027251. -/
theorem cell8_meet : iter 20 1012674322 = iter 20 9114068897 := by
  decide +kernel
/-- Cell 9 at j = 3433: u = 675 + 3433*1024 = 3516067, B = 2025254674, arrivals 93/93. -/
theorem cell9_arrivals :
    iter 93 2025254674 = 1 ∧ iter 93 18227292065 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2025254674 ↔ P 18227292065 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 21, value 57024605. -/
theorem cell9_meet : iter 21 2025254674 = iter 21 18227292065 := by
  decide +kernel
/-- Cell 10 at j = 3433: u = 163 + 3433*2048 = 7030947, B = 4049825554, arrivals 197/216. -/
theorem cell10_arrivals :
    iter 197 4049825554 = 1 ∧ iter 216 36448429985 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4049825554 ↔ P 36448429985 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4049825554 ≠ iter k 36448429985 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3433: u = 1187 + 3433*4096 = 14062755, B = 8100146962, arrivals 76/179. -/
theorem cell11_arrivals :
    iter 76 8100146962 = 1 ∧ iter 179 72901322657 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8100146962 ↔ P 72901322657 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 8100146962 ≠ iter k 72901322657 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3433: u = 7331 + 3433*8192 = 28130467, B = 16203149074, arrivals 210/180. -/
theorem cell12_arrivals :
    iter 210 16203149074 = 1 ∧ iter 180 145828341665 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16203149074 ↔ P 145828341665 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 209, value 2. -/
theorem cell12_meet : iter 209 16203149074 = iter 209 145828341665 := by
  decide +kernel
/-- Cell 13 at j = 3433: u = 3235 + 3433*16384 = 56249507, B = 32399716114, arrivals 181/181. -/
theorem cell13_arrivals :
    iter 181 32399716114 = 1 ∧ iter 181 291597445025 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32399716114 ↔ P 291597445025 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 102, value 13763. -/
theorem cell13_meet : iter 102 32399716114 = iter 102 291597445025 := by
  decide +kernel
/-- Cell 14 at j = 3433: u = 11427 + 3433*32768 = 112503971, B = 64802287378, arrivals 239/239. -/
theorem cell14_arrivals :
    iter 239 64802287378 = 1 ∧ iter 239 583220586401 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 64802287378 ↔ P 583220586401 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 179, value 182. -/
theorem cell14_meet : iter 179 64802287378 = iter 179 583220586401 := by
  decide +kernel
/-- Cell 16 at j = 3433: u = 27811 + 3433*131072 = 449997987, B = 259198840594, arrivals 119/146. -/
theorem cell16_arrivals :
    iter 119 259198840594 = 1 ∧ iter 146 2332789565345 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 259198840594 ↔ P 2332789565345 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 259198840594 ≠ iter k 2332789565345 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3433: u = 224419 + 3433*262144 = 900164771, B = 518494908178, arrivals 158/185. -/
theorem cell17_arrivals :
    iter 158 518494908178 = 1 ∧ iter 185 4666454173601 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 518494908178 ↔ P 4666454173601 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 518494908178 ≠ iter k 4666454173601 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3433: u = 93347 + 3433*524288 = 1799974051, B = 1036785053458, arrivals 121/167. -/
theorem cell18_arrivals :
    iter 121 1036785053458 = 1 ∧ iter 167 9331065481121 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1036785053458 ↔ P 9331065481121 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 166, value 2. -/
theorem cell18_meet : iter 166 1036785053458 = iter 166 9331065481121 := by
  decide +kernel
/-- Cell 28 at j = 3433: u = 409824419 + 3433*452984832 = 1555506752675, B = 895971889540882, arrivals 183/183. -/
theorem cell28_arrivals :
    iter 183 895971889540882 = 1 ∧ iter 183 8063747005867937 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 895971889540882 ↔ P 8063747005867937 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 76, value 5339506736. -/
theorem cell28_meet : iter 76 895971889540882 = iter 76 8063747005867937 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 3433: [1, 5, 10, 11, 16, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 7910290 ≠ iter k 71192609 ∧
    iter k 126555922 ≠ iter k 1139003297 ∧
    iter k 4049825554 ≠ iter k 36448429985 ∧
    iter k 8100146962 ≠ iter k 72901322657 ∧
    iter k 259198840594 ≠ iter k 2332789565345 ∧
    iter k 518494908178 ≠ iter k 4666454173601 :=
  ⟨cell1_never_meet k, cell5_never_meet k, cell10_never_meet k, cell11_never_meet k, cell16_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ3433
