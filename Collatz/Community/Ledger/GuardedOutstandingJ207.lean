set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 207.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 207, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 207 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 207.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ207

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










/-- Cell 0 at j = 207: u = 0 + 207*2 = 414, B = 238546, arrivals 110/110. -/
theorem cell0_arrivals :
    iter 110 238546 = 1 ∧ iter 110 2146913 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 238546 ↔ P 2146913 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 33, value 1196. -/
theorem cell0_meet : iter 33 238546 = iter 33 2146913 := by
  decide +kernel
/-- Cell 1 at j = 207: u = 1 + 207*4 = 829, B = 477586, arrivals 54/157. -/
theorem cell1_arrivals :
    iter 54 477586 = 1 ∧ iter 157 4298273 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 477586 ↔ P 4298273 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 477586 ≠ iter k 4298273 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 207: u = 7 + 207*8 = 1663, B = 957970, arrivals 82/139. -/
theorem cell2_arrivals :
    iter 82 957970 = 1 ∧ iter 139 8621729 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 957970 ↔ P 8621729 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 957970 ≠ iter k 8621729 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 207: u = 11 + 207*16 = 3323, B = 1914130, arrivals 113/121. -/
theorem cell3_arrivals :
    iter 113 1914130 = 1 ∧ iter 121 17227169 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1914130 ↔ P 17227169 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 120, value 2. -/
theorem cell3_meet : iter 120 1914130 = iter 120 17227169 := by
  decide +kernel
/-- Cell 4 at j = 207: u = 19 + 207*32 = 6643, B = 3826450, arrivals 84/160. -/
theorem cell4_arrivals :
    iter 84 3826450 = 1 ∧ iter 160 34438049 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3826450 ↔ P 34438049 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 159, value 2. -/
theorem cell4_meet : iter 159 3826450 = iter 159 34438049 := by
  decide +kernel
/-- Cell 5 at j = 207: u = 3 + 207*64 = 13251, B = 7632658, arrivals 107/153. -/
theorem cell5_arrivals :
    iter 107 7632658 = 1 ∧ iter 153 68693921 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7632658 ↔ P 68693921 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 152, value 2. -/
theorem cell5_meet : iter 152 7632658 = iter 152 68693921 := by
  decide +kernel
/-- Cell 6 at j = 207: u = 99 + 207*128 = 26595, B = 15318802, arrivals 138/59. -/
theorem cell6_arrivals :
    iter 138 15318802 = 1 ∧ iter 59 137869217 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15318802 ↔ P 137869217 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 15318802 ≠ iter k 137869217 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 207: u = 35 + 207*256 = 53027, B = 30543634, arrivals 109/109. -/
theorem cell7_arrivals :
    iter 109 30543634 = 1 ∧ iter 109 274892705 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30543634 ↔ P 274892705 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 6880079. -/
theorem cell7_meet : iter 18 30543634 = iter 18 274892705 := by
  decide +kernel
/-- Cell 8 at j = 207: u = 419 + 207*512 = 106403, B = 61288210, arrivals 145/164. -/
theorem cell8_arrivals :
    iter 145 61288210 = 1 ∧ iter 164 551593889 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 61288210 ↔ P 551593889 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 61288210 ≠ iter k 551593889 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 207: u = 675 + 207*1024 = 212643, B = 122482450, arrivals 165/165. -/
theorem cell9_arrivals :
    iter 165 122482450 = 1 ∧ iter 165 1102342049 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 122482450 ↔ P 1102342049 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 42, value 291314. -/
theorem cell9_meet : iter 42 122482450 = iter 42 1102342049 := by
  decide +kernel
/-- Cell 10 at j = 207: u = 163 + 207*2048 = 424099, B = 244281106, arrivals 166/166. -/
theorem cell10_arrivals :
    iter 166 244281106 = 1 ∧ iter 166 2198529953 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 244281106 ↔ P 2198529953 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 160, value 20. -/
theorem cell10_meet : iter 160 244281106 = iter 160 2198529953 := by
  decide +kernel
/-- Cell 11 at j = 207: u = 1187 + 207*4096 = 849059, B = 489058066, arrivals 148/232. -/
theorem cell11_arrivals :
    iter 148 489058066 = 1 ∧ iter 232 4401522593 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 489058066 ↔ P 4401522593 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 231, value 2. -/
theorem cell11_meet : iter 231 489058066 = iter 231 4401522593 := by
  decide +kernel
/-- Cell 12 at j = 207: u = 7331 + 207*8192 = 1703075, B = 980971282, arrivals 168/149. -/
theorem cell12_arrivals :
    iter 168 980971282 = 1 ∧ iter 149 8828741537 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 980971282 ↔ P 8828741537 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 980971282 ≠ iter k 8828741537 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 207: u = 3235 + 207*16384 = 3394723, B = 1955360530, arrivals 112/169. -/
theorem cell13_arrivals :
    iter 112 1955360530 = 1 ∧ iter 169 17598244769 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1955360530 ↔ P 17598244769 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 1955360530 ≠ iter k 17598244769 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 207: u = 11427 + 207*32768 = 6794403, B = 3913576210, arrivals 170/151. -/
theorem cell14_arrivals :
    iter 170 3913576210 = 1 ∧ iter 151 35222185889 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3913576210 ↔ P 35222185889 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 3913576210 ≠ iter k 35222185889 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 207: u = 27811 + 207*131072 = 27159715, B = 15643995922, arrivals 126/172. -/
theorem cell16_arrivals :
    iter 126 15643995922 = 1 ∧ iter 172 140795963297 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15643995922 ↔ P 140795963297 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 171, value 2. -/
theorem cell16_meet : iter 171 15643995922 = iter 171 140795963297 := by
  decide +kernel
/-- Cell 17 at j = 207: u = 224419 + 207*262144 = 54488227, B = 31385218834, arrivals 165/127. -/
theorem cell17_arrivals :
    iter 165 31385218834 = 1 ∧ iter 127 282466969505 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31385218834 ↔ P 282466969505 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 164, value 2. -/
theorem cell17_meet : iter 164 31385218834 = iter 164 282466969505 := by
  decide +kernel
/-- Cell 18 at j = 207: u = 93347 + 207*524288 = 108620963, B = 62565674770, arrivals 323/296. -/
theorem cell18_arrivals :
    iter 323 62565674770 = 1 ∧ iter 296 563091072929 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 62565674770 ↔ P 563091072929 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 62565674770 ≠ iter k 563091072929 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 207: u = 409824419 + 207*452984832 = 94177684643, B = 54246346354450, arrivals 239/239. -/
theorem cell28_arrivals :
    iter 239 54246346354450 = 1 ∧ iter 239 488217117190049 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 54246346354450 ↔ P 488217117190049 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 57, value 25833135782. -/
theorem cell28_meet : iter 57 54246346354450 = iter 57 488217117190049 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 207: [1, 2, 6, 8, 12, 13, 14, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 477586 ≠ iter k 4298273 ∧
    iter k 957970 ≠ iter k 8621729 ∧
    iter k 15318802 ≠ iter k 137869217 ∧
    iter k 61288210 ≠ iter k 551593889 ∧
    iter k 980971282 ≠ iter k 8828741537 ∧
    iter k 1955360530 ≠ iter k 17598244769 ∧
    iter k 3913576210 ≠ iter k 35222185889 ∧
    iter k 62565674770 ≠ iter k 563091072929 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell6_never_meet k, cell8_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ207
