set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2589.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2589, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2589 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2589.  For the 12 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2589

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










/-- Cell 0 at j = 2589: u = 0 + 2589*2 = 5178, B = 2982610, arrivals 109/82. -/
theorem cell0_arrivals :
    iter 109 2982610 = 1 ∧ iter 82 26843489 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2982610 ↔ P 26843489 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2982610 ≠ iter k 26843489 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2589: u = 1 + 2589*4 = 10357, B = 5965714, arrivals 48/102. -/
theorem cell1_arrivals :
    iter 48 5965714 = 1 ∧ iter 102 53691425 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5965714 ↔ P 53691425 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 101, value 2. -/
theorem cell1_meet : iter 101 5965714 = iter 101 53691425 := by
  decide +kernel
/-- Cell 2 at j = 2589: u = 7 + 2589*8 = 20719, B = 11934226, arrivals 149/233. -/
theorem cell2_arrivals :
    iter 149 11934226 = 1 ∧ iter 233 107408033 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11934226 ↔ P 107408033 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 232, value 2. -/
theorem cell2_meet : iter 232 11934226 = iter 232 107408033 := by
  decide +kernel
/-- Cell 3 at j = 2589: u = 11 + 2589*16 = 41435, B = 23866642, arrivals 112/169. -/
theorem cell3_arrivals :
    iter 112 23866642 = 1 ∧ iter 169 214799777 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23866642 ↔ P 214799777 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 23866642 ≠ iter k 214799777 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2589: u = 19 + 2589*32 = 82867, B = 47731474, arrivals 189/86. -/
theorem cell4_arrivals :
    iter 189 47731474 = 1 ∧ iter 86 429583265 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 47731474 ↔ P 429583265 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 47731474 ≠ iter k 429583265 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2589: u = 3 + 2589*64 = 165699, B = 95442706, arrivals 152/171. -/
theorem cell5_arrivals :
    iter 152 95442706 = 1 ∧ iter 171 858984353 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 95442706 ↔ P 858984353 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 95442706 ≠ iter k 858984353 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2589: u = 99 + 2589*128 = 331491, B = 190938898, arrivals 229/172. -/
theorem cell6_arrivals :
    iter 229 190938898 = 1 ∧ iter 172 1718450081 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 190938898 ↔ P 1718450081 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 190938898 ≠ iter k 1718450081 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2589: u = 35 + 2589*256 = 662819, B = 381783826, arrivals 165/108. -/
theorem cell7_arrivals :
    iter 165 381783826 = 1 ∧ iter 108 3436054433 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 381783826 ↔ P 3436054433 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 381783826 ≠ iter k 3436054433 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 2589: u = 419 + 2589*512 = 1325987, B = 763768594, arrivals 155/117. -/
theorem cell8_arrivals :
    iter 155 763768594 = 1 ∧ iter 117 6873917345 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 763768594 ↔ P 6873917345 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 154, value 2. -/
theorem cell8_meet : iter 154 763768594 = iter 154 6873917345 := by
  decide +kernel
/-- Cell 9 at j = 2589: u = 675 + 2589*1024 = 2651811, B = 1527443218, arrivals 194/194. -/
theorem cell9_arrivals :
    iter 194 1527443218 = 1 ∧ iter 194 13746988961 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1527443218 ↔ P 13746988961 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 103, value 974. -/
theorem cell9_meet : iter 103 1527443218 = iter 103 13746988961 := by
  decide +kernel
/-- Cell 10 at j = 2589: u = 163 + 2589*2048 = 5302435, B = 3054202642, arrivals 195/92. -/
theorem cell10_arrivals :
    iter 195 3054202642 = 1 ∧ iter 92 27487823777 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3054202642 ↔ P 27487823777 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3054202642 ≠ iter k 27487823777 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2589: u = 1187 + 2589*4096 = 10605731, B = 6108901138, arrivals 261/196. -/
theorem cell11_arrivals :
    iter 261 6108901138 = 1 ∧ iter 196 54980110241 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6108901138 ↔ P 54980110241 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 6108901138 ≠ iter k 54980110241 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2589: u = 7331 + 2589*8192 = 21216419, B = 12220657426, arrivals 121/94. -/
theorem cell12_arrivals :
    iter 121 12220657426 = 1 ∧ iter 94 109985916833 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12220657426 ↔ P 109985916833 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 12220657426 ≠ iter k 109985916833 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2589: u = 3235 + 2589*16384 = 42421411, B = 24434732818, arrivals 179/198. -/
theorem cell13_arrivals :
    iter 179 24434732818 = 1 ∧ iter 198 219912595361 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24434732818 ↔ P 219912595361 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 24434732818 ≠ iter k 219912595361 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2589: u = 11427 + 2589*32768 = 84847779, B = 48872320786, arrivals 264/199. -/
theorem cell14_arrivals :
    iter 264 48872320786 = 1 ∧ iter 199 439850887073 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 48872320786 ↔ P 439850887073 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 48872320786 ≠ iter k 439850887073 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2589: u = 27811 + 2589*131072 = 339373219, B = 195478974226, arrivals 98/125. -/
theorem cell16_arrivals :
    iter 98 195478974226 = 1 ∧ iter 125 1759310768033 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 195478974226 ↔ P 1759310768033 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 195478974226 ≠ iter k 1759310768033 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2589: u = 224419 + 2589*262144 = 678915235, B = 391055175442, arrivals 202/248. -/
theorem cell17_arrivals :
    iter 202 391055175442 = 1 ∧ iter 248 3519496578977 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 391055175442 ↔ P 3519496578977 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 247, value 2. -/
theorem cell17_meet : iter 247 391055175442 = iter 247 3519496578977 := by
  decide +kernel
/-- Cell 18 at j = 2589: u = 93347 + 2589*524288 = 1357474979, B = 781905587986, arrivals 165/195. -/
theorem cell18_arrivals :
    iter 165 781905587986 = 1 ∧ iter 195 7037150291873 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 781905587986 ↔ P 7037150291873 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 194, value 2. -/
theorem cell18_meet : iter 194 781905587986 = iter 194 7037150291873 := by
  decide +kernel
/-- Cell 28 at j = 2589: u = 409824419 + 2589*452984832 = 1173187554467, B = 675756031373074, arrivals 246/246. -/
theorem cell28_arrivals :
    iter 246 675756031373074 = 1 ∧ iter 246 6081804282357665 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 675756031373074 ↔ P 6081804282357665 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 141, value 22475. -/
theorem cell28_meet : iter 141 675756031373074 = iter 141 6081804282357665 := by
  decide +kernel
/-- The 12 opposite-parity cells at j = 2589: [0, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2982610 ≠ iter k 26843489 ∧
    iter k 23866642 ≠ iter k 214799777 ∧
    iter k 47731474 ≠ iter k 429583265 ∧
    iter k 95442706 ≠ iter k 858984353 ∧
    iter k 190938898 ≠ iter k 1718450081 ∧
    iter k 381783826 ≠ iter k 3436054433 ∧
    iter k 3054202642 ≠ iter k 27487823777 ∧
    iter k 6108901138 ≠ iter k 54980110241 ∧
    iter k 12220657426 ≠ iter k 109985916833 ∧
    iter k 24434732818 ≠ iter k 219912595361 ∧
    iter k 48872320786 ≠ iter k 439850887073 ∧
    iter k 195478974226 ≠ iter k 1759310768033 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell6_never_meet k, cell7_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ2589
