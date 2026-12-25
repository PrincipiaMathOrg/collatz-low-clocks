set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1653.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1653, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1653 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1653.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1653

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










/-- Cell 0 at j = 1653: u = 0 + 1653*2 = 3306, B = 1904338, arrivals 70/94. -/
theorem cell0_arrivals :
    iter 70 1904338 = 1 ∧ iter 94 17139041 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1904338 ↔ P 17139041 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 93, value 2. -/
theorem cell0_meet : iter 93 1904338 = iter 93 17139041 := by
  decide +kernel
/-- Cell 1 at j = 1653: u = 1 + 1653*4 = 6613, B = 3809170, arrivals 95/95. -/
theorem cell1_arrivals :
    iter 95 3809170 = 1 ∧ iter 95 34282529 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3809170 ↔ P 34282529 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 26, value 271487. -/
theorem cell1_meet : iter 26 3809170 = iter 26 34282529 := by
  decide +kernel
/-- Cell 2 at j = 1653: u = 7 + 1653*8 = 13231, B = 7621138, arrivals 180/134. -/
theorem cell2_arrivals :
    iter 180 7621138 = 1 ∧ iter 134 68590241 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7621138 ↔ P 68590241 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 179, value 2. -/
theorem cell2_meet : iter 179 7621138 = iter 179 68590241 := by
  decide +kernel
/-- Cell 3 at j = 1653: u = 11 + 1653*16 = 26459, B = 15240466, arrivals 105/105. -/
theorem cell3_arrivals :
    iter 105 15240466 = 1 ∧ iter 105 137164193 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15240466 ↔ P 137164193 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 81, value 692. -/
theorem cell3_meet : iter 81 15240466 = iter 81 137164193 := by
  decide +kernel
/-- Cell 4 at j = 1653: u = 19 + 1653*32 = 52915, B = 30479122, arrivals 90/266. -/
theorem cell4_arrivals :
    iter 90 30479122 = 1 ∧ iter 266 274312097 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30479122 ↔ P 274312097 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 265, value 2. -/
theorem cell4_meet : iter 265 30479122 = iter 265 274312097 := by
  decide +kernel
/-- Cell 5 at j = 1653: u = 3 + 1653*64 = 105795, B = 60938002, arrivals 175/202. -/
theorem cell5_arrivals :
    iter 175 60938002 = 1 ∧ iter 202 548442017 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 60938002 ↔ P 548442017 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 60938002 ≠ iter k 548442017 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1653: u = 99 + 1653*128 = 211683, B = 121929490, arrivals 160/138. -/
theorem cell6_arrivals :
    iter 160 121929490 = 1 ∧ iter 138 1097365409 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 121929490 ↔ P 1097365409 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 159, value 2. -/
theorem cell6_meet : iter 159 121929490 = iter 159 1097365409 := by
  decide +kernel
/-- Cell 7 at j = 1653: u = 35 + 1653*256 = 423203, B = 243765010, arrivals 204/101. -/
theorem cell7_arrivals :
    iter 204 243765010 = 1 ∧ iter 101 2193885089 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 243765010 ↔ P 2193885089 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 243765010 ≠ iter k 2193885089 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 1653: u = 419 + 1653*512 = 846755, B = 487730962, arrivals 148/140. -/
theorem cell8_arrivals :
    iter 148 487730962 = 1 ∧ iter 140 4389578657 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 487730962 ↔ P 4389578657 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 147, value 2. -/
theorem cell8_meet : iter 147 487730962 = iter 147 4389578657 := by
  decide +kernel
/-- Cell 9 at j = 1653: u = 675 + 1653*1024 = 1693347, B = 975367954, arrivals 149/149. -/
theorem cell9_arrivals :
    iter 149 975367954 = 1 ∧ iter 149 8778311585 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 975367954 ↔ P 8778311585 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 28, value 156411506. -/
theorem cell9_meet : iter 28 975367954 = iter 28 8778311585 := by
  decide +kernel
/-- Cell 10 at j = 1653: u = 163 + 1653*2048 = 3385507, B = 1950052114, arrivals 207/150. -/
theorem cell10_arrivals :
    iter 207 1950052114 = 1 ∧ iter 150 17550469025 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1950052114 ↔ P 17550469025 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1950052114 ≠ iter k 17550469025 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1653: u = 1187 + 1653*4096 = 6771875, B = 3900600082, arrivals 181/151. -/
theorem cell11_arrivals :
    iter 181 3900600082 = 1 ∧ iter 151 35105400737 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3900600082 ↔ P 35105400737 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 180, value 2. -/
theorem cell11_meet : iter 180 3900600082 = iter 180 35105400737 := by
  decide +kernel
/-- Cell 12 at j = 1653: u = 7331 + 1653*8192 = 13548707, B = 7804055314, arrivals 190/182. -/
theorem cell12_arrivals :
    iter 190 7804055314 = 1 ∧ iter 182 70236497825 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7804055314 ↔ P 70236497825 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 189, value 2. -/
theorem cell12_meet : iter 189 7804055314 = iter 189 70236497825 := by
  decide +kernel
/-- Cell 13 at j = 1653: u = 3235 + 1653*16384 = 27085987, B = 15601528594, arrivals 107/191. -/
theorem cell13_arrivals :
    iter 107 15601528594 = 1 ∧ iter 191 140413757345 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15601528594 ↔ P 140413757345 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 190, value 2. -/
theorem cell13_meet : iter 190 15601528594 = iter 190 140413757345 := by
  decide +kernel
/-- Cell 14 at j = 1653: u = 11427 + 1653*32768 = 54176931, B = 31205912338, arrivals 154/154. -/
theorem cell14_arrivals :
    iter 154 31205912338 = 1 ∧ iter 154 280853211041 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31205912338 ↔ P 280853211041 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 34, value 234573185. -/
theorem cell14_meet : iter 34 31205912338 = iter 34 280853211041 := by
  decide +kernel
/-- Cell 16 at j = 1653: u = 27811 + 1653*131072 = 216689827, B = 124813340434, arrivals 156/194. -/
theorem cell16_arrivals :
    iter 156 124813340434 = 1 ∧ iter 194 1123320063905 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 124813340434 ↔ P 1123320063905 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 193, value 2. -/
theorem cell16_meet : iter 193 124813340434 = iter 193 1123320063905 := by
  decide +kernel
/-- Cell 17 at j = 1653: u = 224419 + 1653*262144 = 433548451, B = 249723907858, arrivals 176/176. -/
theorem cell17_arrivals :
    iter 176 249723907858 = 1 ∧ iter 176 2247515170721 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 249723907858 ↔ P 2247515170721 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 88, value 264872. -/
theorem cell17_meet : iter 88 249723907858 = iter 88 2247515170721 := by
  decide +kernel
/-- Cell 18 at j = 1653: u = 93347 + 1653*524288 = 866741411, B = 499243052818, arrivals 112/215. -/
theorem cell18_arrivals :
    iter 112 499243052818 = 1 ∧ iter 215 4493187475361 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 499243052818 ↔ P 4493187475361 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 499243052818 ≠ iter k 4493187475361 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1653: u = 409824419 + 1653*452984832 = 749193751715, B = 431535600987922, arrivals 247/147. -/
theorem cell28_arrivals :
    iter 247 431535600987922 = 1 ∧ iter 147 3883820408891297 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 431535600987922 ↔ P 3883820408891297 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 246, value 2. -/
theorem cell28_meet : iter 246 431535600987922 = iter 246 3883820408891297 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 1653: [5, 7, 10, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 60938002 ≠ iter k 548442017 ∧
    iter k 243765010 ≠ iter k 2193885089 ∧
    iter k 1950052114 ≠ iter k 17550469025 ∧
    iter k 499243052818 ≠ iter k 4493187475361 :=
  ⟨cell5_never_meet k, cell7_never_meet k, cell10_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1653
