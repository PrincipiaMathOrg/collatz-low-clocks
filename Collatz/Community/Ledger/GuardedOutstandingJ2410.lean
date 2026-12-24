set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2410.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2410, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2410 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2410.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2410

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










/-- Cell 0 at j = 2410: u = 0 + 2410*2 = 4820, B = 2776402, arrivals 123/123. -/
theorem cell0_arrivals :
    iter 123 2776402 = 1 ∧ iter 123 24987617 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2776402 ↔ P 24987617 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 33, value 375662. -/
theorem cell0_meet : iter 33 2776402 = iter 33 24987617 := by
  decide +kernel
/-- Cell 1 at j = 2410: u = 1 + 2410*4 = 9641, B = 5553298, arrivals 94/75. -/
theorem cell1_arrivals :
    iter 94 5553298 = 1 ∧ iter 75 49979681 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5553298 ↔ P 49979681 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 5553298 ≠ iter k 49979681 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2410: u = 7 + 2410*8 = 19287, B = 11109394, arrivals 125/198. -/
theorem cell2_arrivals :
    iter 125 11109394 = 1 ∧ iter 198 99984545 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11109394 ↔ P 99984545 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 11109394 ≠ iter k 99984545 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2410: u = 11 + 2410*16 = 38571, B = 22216978, arrivals 96/142. -/
theorem cell3_arrivals :
    iter 96 22216978 = 1 ∧ iter 142 199952801 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22216978 ↔ P 199952801 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 141, value 2. -/
theorem cell3_meet : iter 141 22216978 = iter 141 199952801 := by
  decide +kernel
/-- Cell 4 at j = 2410: u = 19 + 2410*32 = 77139, B = 44432146, arrivals 43/143. -/
theorem cell4_arrivals :
    iter 43 44432146 = 1 ∧ iter 143 399889313 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 44432146 ↔ P 399889313 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 142, value 2. -/
theorem cell4_meet : iter 142 44432146 = iter 142 399889313 := by
  decide +kernel
/-- Cell 5 at j = 2410: u = 3 + 2410*64 = 154243, B = 88844050, arrivals 136/112. -/
theorem cell5_arrivals :
    iter 136 88844050 = 1 ∧ iter 112 799596449 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 88844050 ↔ P 799596449 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 135, value 2. -/
theorem cell5_meet : iter 135 88844050 = iter 135 799596449 := by
  decide +kernel
/-- Cell 6 at j = 2410: u = 99 + 2410*128 = 308579, B = 177741586, arrivals 99/99. -/
theorem cell6_arrivals :
    iter 99 177741586 = 1 ∧ iter 99 1599674273 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 177741586 ↔ P 1599674273 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 23, value 33781232. -/
theorem cell6_meet : iter 23 177741586 = iter 23 1599674273 := by
  decide +kernel
/-- Cell 7 at j = 2410: u = 35 + 2410*256 = 616995, B = 355389202, arrivals 146/119. -/
theorem cell7_arrivals :
    iter 146 355389202 = 1 ∧ iter 119 3198502817 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 355389202 ↔ P 3198502817 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 355389202 ≠ iter k 3198502817 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 2410: u = 419 + 2410*512 = 1234339, B = 710979346, arrivals 101/101. -/
theorem cell8_arrivals :
    iter 101 710979346 = 1 ∧ iter 101 6398814113 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 710979346 ↔ P 6398814113 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 21, value 180169859. -/
theorem cell8_meet : iter 21 710979346 = iter 21 6398814113 := by
  decide +kernel
/-- Cell 9 at j = 2410: u = 675 + 2410*1024 = 2468515, B = 1421864722, arrivals 121/243. -/
theorem cell9_arrivals :
    iter 121 1421864722 = 1 ∧ iter 243 12796782497 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1421864722 ↔ P 12796782497 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 242, value 2. -/
theorem cell9_meet : iter 242 1421864722 = iter 242 12796782497 := by
  decide +kernel
/-- Cell 10 at j = 2410: u = 163 + 2410*2048 = 4935843, B = 2843045650, arrivals 141/168. -/
theorem cell10_arrivals :
    iter 141 2843045650 = 1 ∧ iter 168 25587410849 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2843045650 ↔ P 25587410849 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2843045650 ≠ iter k 25587410849 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2410: u = 1187 + 2410*4096 = 9872547, B = 5686587154, arrivals 207/134. -/
theorem cell11_arrivals :
    iter 207 5686587154 = 1 ∧ iter 134 51179284385 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5686587154 ↔ P 51179284385 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 5686587154 ≠ iter k 51179284385 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2410: u = 7331 + 2410*8192 = 19750051, B = 11376029458, arrivals 135/151. -/
theorem cell12_arrivals :
    iter 135 11376029458 = 1 ∧ iter 151 102384265121 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11376029458 ↔ P 102384265121 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 150, value 2. -/
theorem cell12_meet : iter 150 11376029458 = iter 150 102384265121 := by
  decide +kernel
/-- Cell 13 at j = 2410: u = 3235 + 2410*16384 = 39488675, B = 22745476882, arrivals 136/228. -/
theorem cell13_arrivals :
    iter 136 22745476882 = 1 ∧ iter 228 204709291937 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22745476882 ↔ P 204709291937 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 227, value 2. -/
theorem cell13_meet : iter 227 22745476882 = iter 227 204709291937 := by
  decide +kernel
/-- Cell 14 at j = 2410: u = 11427 + 2410*32768 = 78982307, B = 45493808914, arrivals 229/218. -/
theorem cell14_arrivals :
    iter 229 45493808914 = 1 ∧ iter 218 409444280225 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 45493808914 ↔ P 409444280225 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 45493808914 ≠ iter k 409444280225 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2410: u = 27811 + 2410*131072 = 315911331, B = 181964926738, arrivals 139/139. -/
theorem cell16_arrivals :
    iter 139 181964926738 = 1 ∧ iter 139 1637684340641 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 181964926738 ↔ P 1637684340641 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 74, value 53552. -/
theorem cell16_meet : iter 74 181964926738 = iter 74 1637684340641 := by
  decide +kernel
/-- Cell 17 at j = 2410: u = 224419 + 2410*262144 = 631991459, B = 364027080466, arrivals 124/124. -/
theorem cell17_arrivals :
    iter 124 364027080466 = 1 ∧ iter 124 3276243724193 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 364027080466 ↔ P 3276243724193 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 72, value 428525. -/
theorem cell17_meet : iter 72 364027080466 = iter 72 3276243724193 := by
  decide +kernel
/-- Cell 18 at j = 2410: u = 93347 + 2410*524288 = 1263627427, B = 727849398034, arrivals 317/233. -/
theorem cell18_arrivals :
    iter 317 727849398034 = 1 ∧ iter 233 6550644582305 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 727849398034 ↔ P 6550644582305 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 316, value 2. -/
theorem cell18_meet : iter 316 727849398034 = iter 316 6550644582305 := by
  decide +kernel
/-- Cell 28 at j = 2410: u = 409824419 + 2410*452984832 = 1092103269539, B = 629051483254546, arrivals 238/238. -/
theorem cell28_arrivals :
    iter 238 629051483254546 = 1 ∧ iter 238 5661463349290913 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 629051483254546 ↔ P 5661463349290913 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 157, value 6284. -/
theorem cell28_meet : iter 157 629051483254546 = iter 157 5661463349290913 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 2410: [1, 2, 7, 10, 11, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 5553298 ≠ iter k 49979681 ∧
    iter k 11109394 ≠ iter k 99984545 ∧
    iter k 355389202 ≠ iter k 3198502817 ∧
    iter k 2843045650 ≠ iter k 25587410849 ∧
    iter k 5686587154 ≠ iter k 51179284385 ∧
    iter k 45493808914 ≠ iter k 409444280225 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell7_never_meet k, cell10_never_meet k, cell11_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ2410
