set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2397.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2397, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2397 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2397.  For the 11 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2397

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










/-- Cell 0 at j = 2397: u = 0 + 2397*2 = 4794, B = 2761426, arrivals 93/196. -/
theorem cell0_arrivals :
    iter 93 2761426 = 1 ∧ iter 196 24852833 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2761426 ↔ P 24852833 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2761426 ≠ iter k 24852833 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2397: u = 1 + 2397*4 = 9589, B = 5523346, arrivals 140/197. -/
theorem cell1_arrivals :
    iter 140 5523346 = 1 ∧ iter 197 49710113 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5523346 ↔ P 49710113 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 5523346 ≠ iter k 49710113 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2397: u = 7 + 2397*8 = 19183, B = 11049490, arrivals 133/109. -/
theorem cell2_arrivals :
    iter 133 11049490 = 1 ∧ iter 109 99445409 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11049490 ↔ P 99445409 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 132, value 2. -/
theorem cell2_meet : iter 132 11049490 = iter 132 99445409 := by
  decide +kernel
/-- Cell 3 at j = 2397: u = 11 + 2397*16 = 38363, B = 22097170, arrivals 237/218. -/
theorem cell3_arrivals :
    iter 237 22097170 = 1 ∧ iter 218 198874529 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22097170 ↔ P 198874529 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 22097170 ≠ iter k 198874529 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2397: u = 19 + 2397*32 = 76723, B = 44192530, arrivals 200/181. -/
theorem cell4_arrivals :
    iter 200 44192530 = 1 ∧ iter 181 397732769 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 44192530 ↔ P 397732769 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 44192530 ≠ iter k 397732769 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2397: u = 3 + 2397*64 = 153411, B = 88364818, arrivals 128/201. -/
theorem cell5_arrivals :
    iter 128 88364818 = 1 ∧ iter 201 795283361 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 88364818 ↔ P 795283361 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 88364818 ≠ iter k 795283361 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2397: u = 99 + 2397*128 = 306915, B = 176783122, arrivals 99/99. -/
theorem cell6_arrivals :
    iter 99 176783122 = 1 ∧ iter 99 1591048097 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 176783122 ↔ P 1591048097 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 26, value 12599651. -/
theorem cell6_meet : iter 26 176783122 = iter 26 1591048097 := by
  decide +kernel
/-- Cell 7 at j = 2397: u = 35 + 2397*256 = 613667, B = 353472274, arrivals 73/176. -/
theorem cell7_arrivals :
    iter 73 353472274 = 1 ∧ iter 176 3181250465 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 353472274 ↔ P 3181250465 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 353472274 ≠ iter k 3181250465 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 2397: u = 419 + 2397*512 = 1227683, B = 707145490, arrivals 177/185. -/
theorem cell8_arrivals :
    iter 177 707145490 = 1 ∧ iter 185 6364309409 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 707145490 ↔ P 6364309409 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 184, value 2. -/
theorem cell8_meet : iter 184 707145490 = iter 184 6364309409 := by
  decide +kernel
/-- Cell 9 at j = 2397: u = 675 + 2397*1024 = 2455203, B = 1414197010, arrivals 159/178. -/
theorem cell9_arrivals :
    iter 159 1414197010 = 1 ∧ iter 178 12727773089 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1414197010 ↔ P 12727773089 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1414197010 ≠ iter k 12727773089 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2397: u = 163 + 2397*2048 = 4909219, B = 2827710226, arrivals 187/206. -/
theorem cell10_arrivals :
    iter 187 2827710226 = 1 ∧ iter 206 25449392033 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2827710226 ↔ P 25449392033 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2827710226 ≠ iter k 25449392033 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2397: u = 1187 + 2397*4096 = 9819299, B = 5655916306, arrivals 207/134. -/
theorem cell11_arrivals :
    iter 207 5655916306 = 1 ∧ iter 134 50903246753 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5655916306 ↔ P 50903246753 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 5655916306 ≠ iter k 50903246753 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2397: u = 7331 + 2397*8192 = 19643555, B = 11314687762, arrivals 105/181. -/
theorem cell12_arrivals :
    iter 105 11314687762 = 1 ∧ iter 181 101832189857 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11314687762 ↔ P 101832189857 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 180, value 2. -/
theorem cell12_meet : iter 180 11314687762 = iter 180 101832189857 := by
  decide +kernel
/-- Cell 13 at j = 2397: u = 3235 + 2397*16384 = 39275683, B = 22622793490, arrivals 228/228. -/
theorem cell13_arrivals :
    iter 228 22622793490 = 1 ∧ iter 228 203605141409 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22622793490 ↔ P 203605141409 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 75, value 65522324. -/
theorem cell13_meet : iter 75 22622793490 = iter 75 203605141409 := by
  decide +kernel
/-- Cell 14 at j = 2397: u = 11427 + 2397*32768 = 78556323, B = 45248442130, arrivals 210/137. -/
theorem cell14_arrivals :
    iter 210 45248442130 = 1 ∧ iter 137 407235979169 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 45248442130 ↔ P 407235979169 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 45248442130 ≠ iter k 407235979169 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2397: u = 27811 + 2397*131072 = 314207395, B = 180983459602, arrivals 155/212. -/
theorem cell16_arrivals :
    iter 155 180983459602 = 1 ∧ iter 212 1628851136417 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 180983459602 ↔ P 1628851136417 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 180983459602 ≠ iter k 1628851136417 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2397: u = 224419 + 2397*262144 = 628583587, B = 362064146194, arrivals 121/251. -/
theorem cell17_arrivals :
    iter 121 362064146194 = 1 ∧ iter 251 3258577315745 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 362064146194 ↔ P 3258577315745 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 250, value 2. -/
theorem cell17_meet : iter 250 362064146194 = iter 250 3258577315745 := by
  decide +kernel
/-- Cell 18 at j = 2397: u = 93347 + 2397*524288 = 1256811683, B = 723923529490, arrivals 141/309. -/
theorem cell18_arrivals :
    iter 141 723923529490 = 1 ∧ iter 309 6515311765409 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 723923529490 ↔ P 6515311765409 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 308, value 2. -/
theorem cell18_meet : iter 308 723923529490 = iter 308 6515311765409 := by
  decide +kernel
/-- Cell 28 at j = 2397: u = 409824419 + 2397*452984832 = 1086214466723, B = 625659532832530, arrivals 192/192. -/
theorem cell28_arrivals :
    iter 192 625659532832530 = 1 ∧ iter 192 5630935795492769 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 625659532832530 ↔ P 5630935795492769 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 44, value 13778465141. -/
theorem cell28_meet : iter 44 625659532832530 = iter 44 5630935795492769 := by
  decide +kernel
/-- The 11 opposite-parity cells at j = 2397: [0, 1, 3, 4, 5, 7, 9, 10, 11, 14, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2761426 ≠ iter k 24852833 ∧
    iter k 5523346 ≠ iter k 49710113 ∧
    iter k 22097170 ≠ iter k 198874529 ∧
    iter k 44192530 ≠ iter k 397732769 ∧
    iter k 88364818 ≠ iter k 795283361 ∧
    iter k 353472274 ≠ iter k 3181250465 ∧
    iter k 1414197010 ≠ iter k 12727773089 ∧
    iter k 2827710226 ≠ iter k 25449392033 ∧
    iter k 5655916306 ≠ iter k 50903246753 ∧
    iter k 45248442130 ≠ iter k 407235979169 ∧
    iter k 180983459602 ≠ iter k 1628851136417 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell7_never_meet k, cell9_never_meet k, cell10_never_meet k, cell11_never_meet k, cell14_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ2397
