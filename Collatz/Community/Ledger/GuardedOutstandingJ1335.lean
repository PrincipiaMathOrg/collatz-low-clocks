set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1335.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1335, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1335 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1335.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1335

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










/-- Cell 0 at j = 1335: u = 0 + 1335*2 = 2670, B = 1538002, arrivals 146/81. -/
theorem cell0_arrivals :
    iter 146 1538002 = 1 ∧ iter 81 13842017 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1538002 ↔ P 13842017 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1538002 ≠ iter k 13842017 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1335: u = 1 + 1335*4 = 5341, B = 3076498, arrivals 55/128. -/
theorem cell1_arrivals :
    iter 55 3076498 = 1 ∧ iter 128 27688481 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3076498 ↔ P 27688481 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 3076498 ≠ iter k 27688481 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1335: u = 7 + 1335*8 = 10687, B = 6155794, arrivals 83/75. -/
theorem cell2_arrivals :
    iter 83 6155794 = 1 ∧ iter 75 55402145 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6155794 ↔ P 55402145 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 82, value 2. -/
theorem cell2_meet : iter 82 6155794 = iter 82 55402145 := by
  decide +kernel
/-- Cell 3 at j = 1335: u = 11 + 1335*16 = 21371, B = 12309778, arrivals 141/141. -/
theorem cell3_arrivals :
    iter 141 12309778 = 1 ∧ iter 141 110788001 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12309778 ↔ P 110788001 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 33, value 555194. -/
theorem cell3_meet : iter 33 12309778 = iter 33 110788001 := by
  decide +kernel
/-- Cell 4 at j = 1335: u = 19 + 1335*32 = 42739, B = 24617746, arrivals 123/142. -/
theorem cell4_arrivals :
    iter 123 24617746 = 1 ∧ iter 142 221559713 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24617746 ↔ P 221559713 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 24617746 ≠ iter k 221559713 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1335: u = 3 + 1335*64 = 85443, B = 49215250, arrivals 151/151. -/
theorem cell5_arrivals :
    iter 151 49215250 = 1 ∧ iter 151 442937249 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 49215250 ↔ P 442937249 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 85, value 47. -/
theorem cell5_meet : iter 85 49215250 = iter 85 442937249 := by
  decide +kernel
/-- Cell 6 at j = 1335: u = 99 + 1335*128 = 170979, B = 98483986, arrivals 87/144. -/
theorem cell6_arrivals :
    iter 87 98483986 = 1 ∧ iter 144 886355873 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 98483986 ↔ P 886355873 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 98483986 ≠ iter k 886355873 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1335: u = 35 + 1335*256 = 341795, B = 196874002, arrivals 218/153. -/
theorem cell7_arrivals :
    iter 218 196874002 = 1 ∧ iter 153 1771866017 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 196874002 ↔ P 1771866017 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 196874002 ≠ iter k 1771866017 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 1335: u = 419 + 1335*512 = 683939, B = 393948946, arrivals 127/127. -/
theorem cell8_arrivals :
    iter 127 393948946 = 1 ∧ iter 127 3545540513 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 393948946 ↔ P 3545540513 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 41, value 208217. -/
theorem cell8_meet : iter 41 393948946 = iter 41 3545540513 := by
  decide +kernel
/-- Cell 9 at j = 1335: u = 675 + 1335*1024 = 1367715, B = 787803922, arrivals 147/147. -/
theorem cell9_arrivals :
    iter 147 787803922 = 1 ∧ iter 147 7090235297 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 787803922 ↔ P 7090235297 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 24, value 8318252. -/
theorem cell9_meet : iter 24 787803922 = iter 24 7090235297 := by
  decide +kernel
/-- Cell 10 at j = 1335: u = 163 + 1335*2048 = 2734243, B = 1574924050, arrivals 148/132. -/
theorem cell10_arrivals :
    iter 148 1574924050 = 1 ∧ iter 132 14174316449 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1574924050 ↔ P 14174316449 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 147, value 2. -/
theorem cell10_meet : iter 147 1574924050 = iter 147 14174316449 := by
  decide +kernel
/-- Cell 11 at j = 1335: u = 1187 + 1335*4096 = 5469347, B = 3150343954, arrivals 203/138. -/
theorem cell11_arrivals :
    iter 203 3150343954 = 1 ∧ iter 138 28353095585 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3150343954 ↔ P 28353095585 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 3150343954 ≠ iter k 28353095585 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1335: u = 7331 + 1335*8192 = 10943651, B = 6303543058, arrivals 223/166. -/
theorem cell12_arrivals :
    iter 223 6303543058 = 1 ∧ iter 166 56731887521 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6303543058 ↔ P 56731887521 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 6303543058 ≠ iter k 56731887521 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1335: u = 3235 + 1335*16384 = 21875875, B = 12600504082, arrivals 94/151. -/
theorem cell13_arrivals :
    iter 94 12600504082 = 1 ∧ iter 151 113404536737 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12600504082 ↔ P 113404536737 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 12600504082 ≠ iter k 113404536737 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1335: u = 11427 + 1335*32768 = 43756707, B = 25203863314, arrivals 152/152. -/
theorem cell14_arrivals :
    iter 152 25203863314 = 1 ∧ iter 152 226834769825 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25203863314 ↔ P 226834769825 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 123, value 911. -/
theorem cell14_meet : iter 123 25203863314 = iter 123 226834769825 := by
  decide +kernel
/-- Cell 16 at j = 1335: u = 27811 + 1335*131072 = 175008931, B = 100805144338, arrivals 154/154. -/
theorem cell16_arrivals :
    iter 154 100805144338 = 1 ∧ iter 154 907246299041 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 100805144338 ↔ P 907246299041 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 32, value 112258802. -/
theorem cell16_meet : iter 32 100805144338 = iter 32 907246299041 := by
  decide +kernel
/-- Cell 17 at j = 1335: u = 224419 + 1335*262144 = 350186659, B = 201707515666, arrivals 155/171. -/
theorem cell17_arrivals :
    iter 155 201707515666 = 1 ∧ iter 171 1815367640993 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 201707515666 ↔ P 1815367640993 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 170, value 2. -/
theorem cell17_meet : iter 170 201707515666 = iter 170 1815367640993 := by
  decide +kernel
/-- Cell 18 at j = 1335: u = 93347 + 1335*524288 = 700017827, B = 403210268434, arrivals 156/172. -/
theorem cell18_arrivals :
    iter 156 403210268434 = 1 ∧ iter 172 3628892415905 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 403210268434 ↔ P 3628892415905 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 171, value 2. -/
theorem cell18_meet : iter 171 403210268434 = iter 171 3628892415905 := by
  decide +kernel
/-- Cell 28 at j = 1335: u = 409824419 + 1335*452984832 = 605144575139, B = 348563275280146, arrivals 261/261. -/
theorem cell28_arrivals :
    iter 261 348563275280146 = 1 ∧ iter 261 3137069477521313 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 348563275280146 ↔ P 3137069477521313 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 46, value 5757125105. -/
theorem cell28_meet : iter 46 348563275280146 = iter 46 3137069477521313 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 1335: [0, 1, 4, 6, 7, 11, 12, 13]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1538002 ≠ iter k 13842017 ∧
    iter k 3076498 ≠ iter k 27688481 ∧
    iter k 24617746 ≠ iter k 221559713 ∧
    iter k 98483986 ≠ iter k 886355873 ∧
    iter k 196874002 ≠ iter k 1771866017 ∧
    iter k 3150343954 ≠ iter k 28353095585 ∧
    iter k 6303543058 ≠ iter k 56731887521 ∧
    iter k 12600504082 ≠ iter k 113404536737 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell4_never_meet k, cell6_never_meet k, cell7_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k⟩

end GuardedOutstandingJ1335
