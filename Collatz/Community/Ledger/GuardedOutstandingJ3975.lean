set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3975.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3975, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3975 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3975.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3975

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










/-- Cell 0 at j = 3975: u = 0 + 3975*2 = 7950, B = 4579282, arrivals 81/89. -/
theorem cell0_arrivals :
    iter 81 4579282 = 1 ∧ iter 89 41213537 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4579282 ↔ P 41213537 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 88, value 2. -/
theorem cell0_meet : iter 88 4579282 = iter 88 41213537 := by
  decide +kernel
/-- Cell 1 at j = 3975: u = 1 + 3975*4 = 15901, B = 9159058, arrivals 82/90. -/
theorem cell1_arrivals :
    iter 82 9159058 = 1 ∧ iter 90 82431521 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9159058 ↔ P 82431521 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 89, value 2. -/
theorem cell1_meet : iter 89 9159058 = iter 89 82431521 := by
  decide +kernel
/-- Cell 2 at j = 3975: u = 7 + 3975*8 = 31807, B = 18320914, arrivals 129/91. -/
theorem cell2_arrivals :
    iter 129 18320914 = 1 ∧ iter 91 164888225 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18320914 ↔ P 164888225 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 128, value 2. -/
theorem cell2_meet : iter 128 18320914 = iter 128 164888225 := by
  decide +kernel
/-- Cell 3 at j = 3975: u = 11 + 3975*16 = 63611, B = 36640018, arrivals 130/168. -/
theorem cell3_arrivals :
    iter 130 36640018 = 1 ∧ iter 168 329760161 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36640018 ↔ P 329760161 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 167, value 2. -/
theorem cell3_meet : iter 167 36640018 = iter 167 329760161 := by
  decide +kernel
/-- Cell 4 at j = 3975: u = 19 + 3975*32 = 127219, B = 73278226, arrivals 169/131. -/
theorem cell4_arrivals :
    iter 169 73278226 = 1 ∧ iter 131 659504033 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 73278226 ↔ P 659504033 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 168, value 2. -/
theorem cell4_meet : iter 168 73278226 = iter 168 659504033 := by
  decide +kernel
/-- Cell 5 at j = 3975: u = 3 + 3975*64 = 254403, B = 146536210, arrivals 132/170. -/
theorem cell5_arrivals :
    iter 132 146536210 = 1 ∧ iter 170 1318825889 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 146536210 ↔ P 1318825889 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 169, value 2. -/
theorem cell5_meet : iter 169 146536210 = iter 169 1318825889 := by
  decide +kernel
/-- Cell 6 at j = 3975: u = 99 + 3975*128 = 508899, B = 293125906, arrivals 114/68. -/
theorem cell6_arrivals :
    iter 114 293125906 = 1 ∧ iter 68 2638133153 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 293125906 ↔ P 2638133153 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 113, value 2. -/
theorem cell6_meet : iter 113 293125906 = iter 113 2638133153 := by
  decide +kernel
/-- Cell 7 at j = 3975: u = 35 + 3975*256 = 1017635, B = 586157842, arrivals 96/172. -/
theorem cell7_arrivals :
    iter 96 586157842 = 1 ∧ iter 172 5275420577 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 586157842 ↔ P 5275420577 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 171, value 2. -/
theorem cell7_meet : iter 171 586157842 = iter 171 5275420577 := by
  decide +kernel
/-- Cell 8 at j = 3975: u = 419 + 3975*512 = 2035619, B = 1172516626, arrivals 135/135. -/
theorem cell8_arrivals :
    iter 135 1172516626 = 1 ∧ iter 135 10552649633 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1172516626 ↔ P 10552649633 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 54, value 496334. -/
theorem cell8_meet : iter 54 1172516626 = iter 54 10552649633 := by
  decide +kernel
/-- Cell 9 at j = 3975: u = 675 + 3975*1024 = 4071075, B = 2344939282, arrivals 90/98. -/
theorem cell9_arrivals :
    iter 90 2344939282 = 1 ∧ iter 98 21104453537 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2344939282 ↔ P 21104453537 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 97, value 2. -/
theorem cell9_meet : iter 97 2344939282 = iter 97 21104453537 := by
  decide +kernel
/-- Cell 10 at j = 3975: u = 163 + 3975*2048 = 8140963, B = 4689194770, arrivals 175/164. -/
theorem cell10_arrivals :
    iter 175 4689194770 = 1 ∧ iter 164 42202752929 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4689194770 ↔ P 42202752929 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4689194770 ≠ iter k 42202752929 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3975: u = 1187 + 3975*4096 = 16282787, B = 9378885394, arrivals 149/138. -/
theorem cell11_arrivals :
    iter 149 9378885394 = 1 ∧ iter 138 84409968545 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9378885394 ↔ P 84409968545 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 9378885394 ≠ iter k 84409968545 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3975: u = 7331 + 3975*8192 = 32570531, B = 18760625938, arrivals 139/166. -/
theorem cell12_arrivals :
    iter 139 18760625938 = 1 ∧ iter 166 168845633441 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18760625938 ↔ P 168845633441 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 18760625938 ≠ iter k 168845633441 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3975: u = 3235 + 3975*16384 = 65129635, B = 37514669842, arrivals 159/170. -/
theorem cell13_arrivals :
    iter 159 37514669842 = 1 ∧ iter 170 337632028577 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37514669842 ↔ P 337632028577 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 37514669842 ≠ iter k 337632028577 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3975: u = 11427 + 3975*32768 = 130264227, B = 75032194834, arrivals 141/187. -/
theorem cell14_arrivals :
    iter 141 75032194834 = 1 ∧ iter 187 675289753505 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 75032194834 ↔ P 675289753505 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 186, value 2. -/
theorem cell14_meet : iter 186 75032194834 = iter 186 675289753505 := by
  decide +kernel
/-- Cell 16 at j = 3975: u = 27811 + 3975*131072 = 521039011, B = 300118470418, arrivals 170/170. -/
theorem cell16_arrivals :
    iter 170 300118470418 = 1 ∧ iter 170 2701066233761 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 300118470418 ↔ P 2701066233761 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 31, value 668436914. -/
theorem cell16_meet : iter 31 300118470418 = iter 31 2701066233761 := by
  decide +kernel
/-- Cell 17 at j = 3975: u = 224419 + 3975*262144 = 1042246819, B = 600334167826, arrivals 144/174. -/
theorem cell17_arrivals :
    iter 144 600334167826 = 1 ∧ iter 174 5403007510433 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 600334167826 ↔ P 5403007510433 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 173, value 2. -/
theorem cell17_meet : iter 173 600334167826 = iter 173 5403007510433 := by
  decide +kernel
/-- Cell 18 at j = 3975: u = 93347 + 3975*524288 = 2084138147, B = 1200463572754, arrivals 183/191. -/
theorem cell18_arrivals :
    iter 183 1200463572754 = 1 ∧ iter 191 10804172154785 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1200463572754 ↔ P 10804172154785 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 190, value 2. -/
theorem cell18_meet : iter 190 1200463572754 = iter 190 10804172154785 := by
  decide +kernel
/-- Cell 28 at j = 3975: u = 409824419 + 3975*452984832 = 1801024531619, B = 1037390130212626, arrivals 150/180. -/
theorem cell28_arrivals :
    iter 150 1037390130212626 = 1 ∧ iter 180 9336511171913633 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1037390130212626 ↔ P 9336511171913633 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 179, value 2. -/
theorem cell28_meet : iter 179 1037390130212626 = iter 179 9336511171913633 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 3975: [10, 11, 12, 13]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4689194770 ≠ iter k 42202752929 ∧
    iter k 9378885394 ≠ iter k 84409968545 ∧
    iter k 18760625938 ≠ iter k 168845633441 ∧
    iter k 37514669842 ≠ iter k 337632028577 :=
  ⟨cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k⟩

end GuardedOutstandingJ3975
