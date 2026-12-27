set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1664.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1664, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1664 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1664.  For the 11 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1664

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










/-- Cell 0 at j = 1664: u = 0 + 1664*2 = 3328, B = 1917010, arrivals 113/205. -/
theorem cell0_arrivals :
    iter 113 1917010 = 1 ∧ iter 205 17253089 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1917010 ↔ P 17253089 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 204, value 2. -/
theorem cell0_meet : iter 204 1917010 = iter 204 17253089 := by
  decide +kernel
/-- Cell 1 at j = 1664: u = 1 + 1664*4 = 6657, B = 3834514, arrivals 160/141. -/
theorem cell1_arrivals :
    iter 160 3834514 = 1 ∧ iter 141 34510625 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3834514 ↔ P 34510625 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 3834514 ≠ iter k 34510625 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1664: u = 7 + 1664*8 = 13319, B = 7671826, arrivals 161/180. -/
theorem cell2_arrivals :
    iter 161 7671826 = 1 ∧ iter 180 69046433 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7671826 ↔ P 69046433 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 7671826 ≠ iter k 69046433 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1664: u = 11 + 1664*16 = 26635, B = 15341842, arrivals 138/181. -/
theorem cell3_arrivals :
    iter 138 15341842 = 1 ∧ iter 181 138076577 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15341842 ↔ P 138076577 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 15341842 ≠ iter k 138076577 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1664: u = 19 + 1664*32 = 53267, B = 30681874, arrivals 163/117. -/
theorem cell4_arrivals :
    iter 163 30681874 = 1 ∧ iter 117 276136865 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30681874 ↔ P 276136865 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 162, value 2. -/
theorem cell4_meet : iter 162 30681874 = iter 162 276136865 := by
  decide +kernel
/-- Cell 5 at j = 1664: u = 3 + 1664*64 = 106499, B = 61343506, arrivals 210/145. -/
theorem cell5_arrivals :
    iter 210 61343506 = 1 ∧ iter 145 552091553 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 61343506 ↔ P 552091553 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 61343506 ≠ iter k 552091553 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1664: u = 99 + 1664*128 = 213091, B = 122740498, arrivals 146/89. -/
theorem cell6_arrivals :
    iter 146 122740498 = 1 ∧ iter 89 1104664481 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 122740498 ↔ P 1104664481 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 122740498 ≠ iter k 1104664481 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1664: u = 35 + 1664*256 = 426019, B = 245387026, arrivals 147/147. -/
theorem cell7_arrivals :
    iter 147 245387026 = 1 ∧ iter 147 2208483233 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 245387026 ↔ P 2208483233 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 24566411. -/
theorem cell7_meet : iter 16 245387026 = iter 16 2208483233 := by
  decide +kernel
/-- Cell 8 at j = 1664: u = 419 + 1664*512 = 852387, B = 490974994, arrivals 167/167. -/
theorem cell8_arrivals :
    iter 167 490974994 = 1 ∧ iter 167 4418774945 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 490974994 ↔ P 4418774945 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 36864704. -/
theorem cell8_meet : iter 18 490974994 = iter 18 4418774945 := by
  decide +kernel
/-- Cell 9 at j = 1664: u = 675 + 1664*1024 = 1704611, B = 981856018, arrivals 149/187. -/
theorem cell9_arrivals :
    iter 149 981856018 = 1 ∧ iter 187 8836704161 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 981856018 ↔ P 8836704161 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 186, value 2. -/
theorem cell9_meet : iter 186 981856018 = iter 186 8836704161 := by
  decide +kernel
/-- Cell 10 at j = 1664: u = 163 + 1664*2048 = 3408035, B = 1963028242, arrivals 85/215. -/
theorem cell10_arrivals :
    iter 85 1963028242 = 1 ∧ iter 215 17667254177 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1963028242 ↔ P 17667254177 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 214, value 2. -/
theorem cell10_meet : iter 214 1963028242 = iter 214 17667254177 := by
  decide +kernel
/-- Cell 11 at j = 1664: u = 1187 + 1664*4096 = 6816931, B = 3926552338, arrivals 170/151. -/
theorem cell11_arrivals :
    iter 170 3926552338 = 1 ∧ iter 151 35338971041 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3926552338 ↔ P 35338971041 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 3926552338 ≠ iter k 35338971041 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1664: u = 7331 + 1664*8192 = 13638819, B = 7855959826, arrivals 190/125. -/
theorem cell12_arrivals :
    iter 190 7855959826 = 1 ∧ iter 125 70703638433 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7855959826 ↔ P 70703638433 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 7855959826 ≠ iter k 70703638433 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1664: u = 3235 + 1664*16384 = 27266211, B = 15705337618, arrivals 180/210. -/
theorem cell13_arrivals :
    iter 180 15705337618 = 1 ∧ iter 210 141348038561 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15705337618 ↔ P 141348038561 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 209, value 2. -/
theorem cell13_meet : iter 209 15705337618 = iter 209 141348038561 := by
  decide +kernel
/-- Cell 14 at j = 1664: u = 11427 + 1664*32768 = 54537379, B = 31413530386, arrivals 211/211. -/
theorem cell14_arrivals :
    iter 211 31413530386 = 1 ∧ iter 211 282721773473 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31413530386 ↔ P 282721773473 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 74, value 2246492. -/
theorem cell14_meet : iter 74 31413530386 = iter 74 282721773473 := by
  decide +kernel
/-- Cell 16 at j = 1664: u = 27811 + 1664*131072 = 218131619, B = 125643812626, arrivals 156/259. -/
theorem cell16_arrivals :
    iter 156 125643812626 = 1 ∧ iter 259 1130794313633 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 125643812626 ↔ P 1130794313633 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 125643812626 ≠ iter k 1130794313633 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1664: u = 224419 + 1664*262144 = 436432035, B = 251384852242, arrivals 176/195. -/
theorem cell17_arrivals :
    iter 176 251384852242 = 1 ∧ iter 195 2262463670177 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 251384852242 ↔ P 2262463670177 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 251384852242 ≠ iter k 2262463670177 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1664: u = 93347 + 1664*524288 = 872508579, B = 502564941586, arrivals 139/158. -/
theorem cell18_arrivals :
    iter 139 502564941586 = 1 ∧ iter 158 4523084474273 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 502564941586 ↔ P 4523084474273 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 502564941586 ≠ iter k 4523084474273 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1664: u = 409824419 + 1664*452984832 = 754176584867, B = 434405712883474, arrivals 158/201. -/
theorem cell28_arrivals :
    iter 158 434405712883474 = 1 ∧ iter 201 3909651415951265 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 434405712883474 ↔ P 3909651415951265 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 434405712883474 ≠ iter k 3909651415951265 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 11 opposite-parity cells at j = 1664: [1, 2, 3, 5, 6, 11, 12, 16, 17, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3834514 ≠ iter k 34510625 ∧
    iter k 7671826 ≠ iter k 69046433 ∧
    iter k 15341842 ≠ iter k 138076577 ∧
    iter k 61343506 ≠ iter k 552091553 ∧
    iter k 122740498 ≠ iter k 1104664481 ∧
    iter k 3926552338 ≠ iter k 35338971041 ∧
    iter k 7855959826 ≠ iter k 70703638433 ∧
    iter k 125643812626 ≠ iter k 1130794313633 ∧
    iter k 251384852242 ≠ iter k 2262463670177 ∧
    iter k 502564941586 ≠ iter k 4523084474273 ∧
    iter k 434405712883474 ≠ iter k 3909651415951265 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell5_never_meet k, cell6_never_meet k, cell11_never_meet k, cell12_never_meet k, cell16_never_meet k, cell17_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1664
