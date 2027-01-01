set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 4190.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 4190, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 4190 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 4190.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ4190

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










/-- Cell 0 at j = 4190: u = 0 + 4190*2 = 8380, B = 4826962, arrivals 154/154. -/
theorem cell0_arrivals :
    iter 154 4826962 = 1 ∧ iter 154 43442657 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4826962 ↔ P 43442657 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 58, value 3449. -/
theorem cell0_meet : iter 58 4826962 = iter 58 43442657 := by
  decide +kernel
/-- Cell 1 at j = 4190: u = 1 + 4190*4 = 16761, B = 9654418, arrivals 155/155. -/
theorem cell1_arrivals :
    iter 155 9654418 = 1 ∧ iter 155 86889761 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9654418 ↔ P 86889761 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 67, value 9821. -/
theorem cell1_meet : iter 67 9654418 = iter 67 86889761 := by
  decide +kernel
/-- Cell 2 at j = 4190: u = 7 + 4190*8 = 33527, B = 19311634, arrivals 99/213. -/
theorem cell2_arrivals :
    iter 99 19311634 = 1 ∧ iter 213 173804705 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19311634 ↔ P 173804705 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 212, value 2. -/
theorem cell2_meet : iter 212 19311634 = iter 212 173804705 := by
  decide +kernel
/-- Cell 3 at j = 4190: u = 11 + 4190*16 = 67051, B = 38621458, arrivals 119/157. -/
theorem cell3_arrivals :
    iter 119 38621458 = 1 ∧ iter 157 347593121 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38621458 ↔ P 347593121 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 156, value 2. -/
theorem cell3_meet : iter 156 38621458 = iter 156 347593121 := by
  decide +kernel
/-- Cell 4 at j = 4190: u = 19 + 4190*32 = 134099, B = 77241106, arrivals 85/142. -/
theorem cell4_arrivals :
    iter 85 77241106 = 1 ∧ iter 142 695169953 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 77241106 ↔ P 695169953 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 77241106 ≠ iter k 695169953 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 4190: u = 3 + 4190*64 = 268163, B = 154461970, arrivals 102/102. -/
theorem cell5_arrivals :
    iter 102 154461970 = 1 ∧ iter 102 1390157729 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 154461970 ↔ P 1390157729 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 33, value 774056. -/
theorem cell5_meet : iter 33 154461970 = iter 33 1390157729 := by
  decide +kernel
/-- Cell 6 at j = 4190: u = 99 + 4190*128 = 536419, B = 308977426, arrivals 133/225. -/
theorem cell6_arrivals :
    iter 133 308977426 = 1 ∧ iter 225 2780796833 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 308977426 ↔ P 2780796833 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 224, value 2. -/
theorem cell6_meet : iter 224 308977426 = iter 224 2780796833 := by
  decide +kernel
/-- Cell 7 at j = 4190: u = 35 + 4190*256 = 1072675, B = 617860882, arrivals 142/161. -/
theorem cell7_arrivals :
    iter 142 617860882 = 1 ∧ iter 161 5560747937 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 617860882 ↔ P 5560747937 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 617860882 ≠ iter k 5560747937 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 4190: u = 419 + 4190*512 = 2145699, B = 1235922706, arrivals 162/162. -/
theorem cell8_arrivals :
    iter 162 1235922706 = 1 ∧ iter 162 11123304353 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1235922706 ↔ P 11123304353 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 139198304. -/
theorem cell8_meet : iter 19 1235922706 = iter 19 11123304353 := by
  decide +kernel
/-- Cell 9 at j = 4190: u = 675 + 4190*1024 = 4291235, B = 2471751442, arrivals 163/247. -/
theorem cell9_arrivals :
    iter 163 2471751442 = 1 ∧ iter 247 22245762977 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2471751442 ↔ P 22245762977 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 246, value 2. -/
theorem cell9_meet : iter 246 2471751442 = iter 246 22245762977 := by
  decide +kernel
/-- Cell 10 at j = 4190: u = 163 + 4190*2048 = 8581283, B = 4942819090, arrivals 145/126. -/
theorem cell10_arrivals :
    iter 145 4942819090 = 1 ∧ iter 126 44485371809 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4942819090 ↔ P 44485371809 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4942819090 ≠ iter k 44485371809 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 4190: u = 1187 + 4190*4096 = 17163427, B = 9886134034, arrivals 165/165. -/
theorem cell11_arrivals :
    iter 165 9886134034 = 1 ∧ iter 165 88975206305 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9886134034 ↔ P 88975206305 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 26, value 78289166. -/
theorem cell11_meet : iter 26 9886134034 = iter 26 88975206305 := by
  decide +kernel
/-- Cell 12 at j = 4190: u = 7331 + 4190*8192 = 34331811, B = 19775123218, arrivals 150/158. -/
theorem cell12_arrivals :
    iter 150 19775123218 = 1 ∧ iter 158 177976108961 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19775123218 ↔ P 177976108961 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 157, value 2. -/
theorem cell12_meet : iter 157 19775123218 = iter 157 177976108961 := by
  decide +kernel
/-- Cell 13 at j = 4190: u = 3235 + 4190*16384 = 68652195, B = 39543664402, arrivals 289/129. -/
theorem cell13_arrivals :
    iter 289 39543664402 = 1 ∧ iter 129 355892979617 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39543664402 ↔ P 355892979617 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 288, value 2. -/
theorem cell13_meet : iter 288 39543664402 = iter 288 355892979617 := by
  decide +kernel
/-- Cell 14 at j = 4190: u = 11427 + 4190*32768 = 137309347, B = 79090183954, arrivals 149/225. -/
theorem cell14_arrivals :
    iter 149 79090183954 = 1 ∧ iter 225 711811655585 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 79090183954 ↔ P 711811655585 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 224, value 2. -/
theorem cell14_meet : iter 224 79090183954 = iter 224 711811655585 := by
  decide +kernel
/-- Cell 16 at j = 4190: u = 27811 + 4190*131072 = 549219491, B = 316350426898, arrivals 170/246. -/
theorem cell16_arrivals :
    iter 170 316350426898 = 1 ∧ iter 246 2847153842081 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 316350426898 ↔ P 2847153842081 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 245, value 2. -/
theorem cell16_meet : iter 245 316350426898 = iter 245 2847153842081 := by
  decide +kernel
/-- Cell 17 at j = 4190: u = 224419 + 4190*262144 = 1098607779, B = 632798080786, arrivals 152/155. -/
theorem cell17_arrivals :
    iter 152 632798080786 = 1 ∧ iter 155 5695182727073 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 632798080786 ↔ P 5695182727073 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 632798080786 ≠ iter k 5695182727073 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 4190: u = 93347 + 4190*524288 = 2196860067, B = 1265391398674, arrivals 153/267. -/
theorem cell18_arrivals :
    iter 153 1265391398674 = 1 ∧ iter 267 11388522588065 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1265391398674 ↔ P 11388522588065 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 266, value 2. -/
theorem cell18_meet : iter 266 1265391398674 = iter 266 11388522588065 := by
  decide +kernel
/-- Cell 28 at j = 4190: u = 409824419 + 4190*452984832 = 1898416270499, B = 1093487771807506, arrivals 345/261. -/
theorem cell28_arrivals :
    iter 345 1093487771807506 = 1 ∧ iter 261 9841389946267553 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1093487771807506 ↔ P 9841389946267553 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 344, value 2. -/
theorem cell28_meet : iter 344 1093487771807506 = iter 344 9841389946267553 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 4190: [4, 7, 10, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 77241106 ≠ iter k 695169953 ∧
    iter k 617860882 ≠ iter k 5560747937 ∧
    iter k 4942819090 ≠ iter k 44485371809 ∧
    iter k 632798080786 ≠ iter k 5695182727073 :=
  ⟨cell4_never_meet k, cell7_never_meet k, cell10_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ4190
