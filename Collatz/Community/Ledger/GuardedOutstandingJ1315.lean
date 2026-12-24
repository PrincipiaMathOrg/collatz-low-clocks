set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1315.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1315, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1315 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1315.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1315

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










/-- Cell 0 at j = 1315: u = 0 + 1315*2 = 2630, B = 1514962, arrivals 62/89. -/
theorem cell0_arrivals :
    iter 62 1514962 = 1 ∧ iter 89 13634657 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1514962 ↔ P 13634657 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1514962 ≠ iter k 13634657 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1315: u = 1 + 1315*4 = 5261, B = 3030418, arrivals 147/120. -/
theorem cell1_arrivals :
    iter 147 3030418 = 1 ∧ iter 120 27273761 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3030418 ↔ P 27273761 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 3030418 ≠ iter k 27273761 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1315: u = 7 + 1315*8 = 10527, B = 6063634, arrivals 83/148. -/
theorem cell2_arrivals :
    iter 83 6063634 = 1 ∧ iter 148 54572705 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6063634 ↔ P 54572705 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 6063634 ≠ iter k 54572705 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1315: u = 11 + 1315*16 = 21051, B = 12125458, arrivals 168/168. -/
theorem cell3_arrivals :
    iter 168 12125458 = 1 ∧ iter 168 109129121 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12125458 ↔ P 109129121 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 35, value 3691433. -/
theorem cell3_meet : iter 35 12125458 = iter 35 109129121 := by
  decide +kernel
/-- Cell 4 at j = 1315: u = 19 + 1315*32 = 42099, B = 24249106, arrivals 142/93. -/
theorem cell4_arrivals :
    iter 142 24249106 = 1 ∧ iter 93 218241953 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24249106 ↔ P 218241953 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 24249106 ≠ iter k 218241953 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1315: u = 3 + 1315*64 = 84163, B = 48477970, arrivals 170/170. -/
theorem cell5_arrivals :
    iter 170 48477970 = 1 ∧ iter 170 436301729 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 48477970 ↔ P 436301729 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 93, value 1172. -/
theorem cell5_meet : iter 93 48477970 = iter 93 436301729 := by
  decide +kernel
/-- Cell 6 at j = 1315: u = 99 + 1315*128 = 168419, B = 97009426, arrivals 95/163. -/
theorem cell6_arrivals :
    iter 95 97009426 = 1 ∧ iter 163 873084833 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 97009426 ↔ P 873084833 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 162, value 2. -/
theorem cell6_meet : iter 162 97009426 = iter 162 873084833 := by
  decide +kernel
/-- Cell 7 at j = 1315: u = 35 + 1315*256 = 336675, B = 193924882, arrivals 96/96. -/
theorem cell7_arrivals :
    iter 96 193924882 = 1 ∧ iter 96 1745323937 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 193924882 ↔ P 1745323937 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 73, value 344. -/
theorem cell7_meet : iter 73 193924882 = iter 73 1745323937 := by
  decide +kernel
/-- Cell 8 at j = 1315: u = 419 + 1315*512 = 673699, B = 388050706, arrivals 192/149. -/
theorem cell8_arrivals :
    iter 192 388050706 = 1 ∧ iter 149 3492456353 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 388050706 ↔ P 3492456353 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 388050706 ≠ iter k 3492456353 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1315: u = 675 + 1315*1024 = 1347235, B = 776007442, arrivals 193/212. -/
theorem cell9_arrivals :
    iter 193 776007442 = 1 ∧ iter 212 6984066977 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 776007442 ↔ P 6984066977 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 776007442 ≠ iter k 6984066977 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1315: u = 163 + 1315*2048 = 2693283, B = 1551331090, arrivals 156/202. -/
theorem cell10_arrivals :
    iter 156 1551331090 = 1 ∧ iter 202 13961979809 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1551331090 ↔ P 13961979809 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 201, value 2. -/
theorem cell10_meet : iter 201 1551331090 = iter 201 13961979809 := by
  decide +kernel
/-- Cell 11 at j = 1315: u = 1187 + 1315*4096 = 5387427, B = 3103158034, arrivals 195/222. -/
theorem cell11_arrivals :
    iter 195 3103158034 = 1 ∧ iter 222 27928422305 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3103158034 ↔ P 27928422305 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 3103158034 ≠ iter k 27928422305 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1315: u = 7331 + 1315*8192 = 10779811, B = 6209171218, arrivals 158/196. -/
theorem cell12_arrivals :
    iter 158 6209171218 = 1 ∧ iter 196 55882540961 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6209171218 ↔ P 55882540961 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 195, value 2. -/
theorem cell12_meet : iter 195 6209171218 = iter 195 55882540961 := by
  decide +kernel
/-- Cell 13 at j = 1315: u = 3235 + 1315*16384 = 21548195, B = 12411760402, arrivals 154/154. -/
theorem cell13_arrivals :
    iter 154 12411760402 = 1 ∧ iter 154 111705843617 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12411760402 ↔ P 111705843617 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 56, value 106392872. -/
theorem cell13_meet : iter 56 12411760402 = iter 56 111705843617 := by
  decide +kernel
/-- Cell 14 at j = 1315: u = 11427 + 1315*32768 = 43101347, B = 24826375954, arrivals 179/179. -/
theorem cell14_arrivals :
    iter 179 24826375954 = 1 ∧ iter 179 223437383585 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24826375954 ↔ P 223437383585 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 113, value 47. -/
theorem cell14_meet : iter 113 24826375954 = iter 113 223437383585 := by
  decide +kernel
/-- Cell 16 at j = 1315: u = 27811 + 1315*131072 = 172387491, B = 99295194898, arrivals 189/189. -/
theorem cell16_arrivals :
    iter 189 99295194898 = 1 ∧ iter 189 893656754081 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 99295194898 ↔ P 893656754081 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 29, value 294872771. -/
theorem cell16_meet : iter 29 99295194898 = iter 29 893656754081 := by
  decide +kernel
/-- Cell 17 at j = 1315: u = 224419 + 1315*262144 = 344943779, B = 198687616786, arrivals 158/258. -/
theorem cell17_arrivals :
    iter 158 198687616786 = 1 ∧ iter 258 1788188551073 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 198687616786 ↔ P 1788188551073 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 257, value 2. -/
theorem cell17_meet : iter 257 198687616786 = iter 257 1788188551073 := by
  decide +kernel
/-- Cell 18 at j = 1315: u = 93347 + 1315*524288 = 689532067, B = 397170470674, arrivals 202/202. -/
theorem cell18_arrivals :
    iter 202 397170470674 = 1 ∧ iter 202 3574534236065 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 397170470674 ↔ P 3574534236065 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 81, value 8219. -/
theorem cell18_meet : iter 81 397170470674 = iter 81 3574534236065 := by
  decide +kernel
/-- Cell 28 at j = 1315: u = 409824419 + 1315*452984832 = 596084878499, B = 343344890015506, arrivals 196/196. -/
theorem cell28_arrivals :
    iter 196 343344890015506 = 1 ∧ iter 196 3090104010139553 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 343344890015506 ↔ P 3090104010139553 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 66, value 25867370297. -/
theorem cell28_meet : iter 66 343344890015506 = iter 66 3090104010139553 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 1315: [0, 1, 2, 4, 8, 9, 11]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1514962 ≠ iter k 13634657 ∧
    iter k 3030418 ≠ iter k 27273761 ∧
    iter k 6063634 ≠ iter k 54572705 ∧
    iter k 24249106 ≠ iter k 218241953 ∧
    iter k 388050706 ≠ iter k 3492456353 ∧
    iter k 776007442 ≠ iter k 6984066977 ∧
    iter k 3103158034 ≠ iter k 27928422305 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell4_never_meet k, cell8_never_meet k, cell9_never_meet k, cell11_never_meet k⟩

end GuardedOutstandingJ1315
