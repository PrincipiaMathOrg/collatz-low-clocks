set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1401.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1401, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1401 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1401.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1401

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










/-- Cell 0 at j = 1401: u = 0 + 1401*2 = 2802, B = 1614034, arrivals 51/78. -/
theorem cell0_arrivals :
    iter 51 1614034 = 1 ∧ iter 78 14526305 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1614034 ↔ P 14526305 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1614034 ≠ iter k 14526305 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1401: u = 1 + 1401*4 = 5605, B = 3228562, arrivals 79/55. -/
theorem cell1_arrivals :
    iter 79 3228562 = 1 ∧ iter 55 29057057 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3228562 ↔ P 29057057 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 78, value 2. -/
theorem cell1_meet : iter 78 3228562 = iter 78 29057057 := by
  decide +kernel
/-- Cell 2 at j = 1401: u = 7 + 1401*8 = 11215, B = 6459922, arrivals 110/156. -/
theorem cell2_arrivals :
    iter 110 6459922 = 1 ∧ iter 156 58139297 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6459922 ↔ P 58139297 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 155, value 2. -/
theorem cell2_meet : iter 155 6459922 = iter 155 58139297 := by
  decide +kernel
/-- Cell 3 at j = 1401: u = 11 + 1401*16 = 22427, B = 12918034, arrivals 176/157. -/
theorem cell3_arrivals :
    iter 176 12918034 = 1 ∧ iter 157 116262305 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12918034 ↔ P 116262305 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 12918034 ≠ iter k 116262305 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1401: u = 19 + 1401*32 = 44851, B = 25834258, arrivals 204/158. -/
theorem cell4_arrivals :
    iter 204 25834258 = 1 ∧ iter 158 232508321 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25834258 ↔ P 232508321 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 203, value 2. -/
theorem cell4_meet : iter 203 25834258 = iter 203 232508321 := by
  decide +kernel
/-- Cell 5 at j = 1401: u = 3 + 1401*64 = 89667, B = 51648274, arrivals 170/83. -/
theorem cell5_arrivals :
    iter 170 51648274 = 1 ∧ iter 83 464834465 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 51648274 ↔ P 464834465 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 51648274 ≠ iter k 464834465 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1401: u = 99 + 1401*128 = 179427, B = 103350034, arrivals 141/141. -/
theorem cell6_arrivals :
    iter 141 103350034 = 1 ∧ iter 141 930150305 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 103350034 ↔ P 930150305 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 19, value 11640008. -/
theorem cell6_meet : iter 19 103350034 = iter 19 930150305 := by
  decide +kernel
/-- Cell 7 at j = 1401: u = 35 + 1401*256 = 358691, B = 206606098, arrivals 134/134. -/
theorem cell7_arrivals :
    iter 134 206606098 = 1 ∧ iter 134 1859454881 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 206606098 ↔ P 1859454881 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 31025909. -/
theorem cell7_meet : iter 17 206606098 = iter 17 1859454881 := by
  decide +kernel
/-- Cell 8 at j = 1401: u = 419 + 1401*512 = 717731, B = 413413138, arrivals 135/135. -/
theorem cell8_arrivals :
    iter 135 413413138 = 1 ∧ iter 135 3720718241 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 413413138 ↔ P 3720718241 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 61, value 332228. -/
theorem cell8_meet : iter 61 413413138 = iter 61 3720718241 := by
  decide +kernel
/-- Cell 9 at j = 1401: u = 675 + 1401*1024 = 1435299, B = 826732306, arrivals 201/201. -/
theorem cell9_arrivals :
    iter 201 826732306 = 1 ∧ iter 201 7440590753 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 826732306 ↔ P 7440590753 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 56, value 87491. -/
theorem cell9_meet : iter 56 826732306 = iter 56 7440590753 := by
  decide +kernel
/-- Cell 10 at j = 1401: u = 163 + 1401*2048 = 2869411, B = 1652780818, arrivals 156/156. -/
theorem cell10_arrivals :
    iter 156 1652780818 = 1 ∧ iter 156 14875027361 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1652780818 ↔ P 14875027361 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 48, value 1658387. -/
theorem cell10_meet : iter 48 1652780818 = iter 48 14875027361 := by
  decide +kernel
/-- Cell 11 at j = 1401: u = 1187 + 1401*4096 = 5739683, B = 3306057490, arrivals 157/157. -/
theorem cell11_arrivals :
    iter 157 3306057490 = 1 ∧ iter 157 29754517409 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3306057490 ↔ P 29754517409 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 25, value 52361921. -/
theorem cell11_meet : iter 25 3306057490 = iter 25 29754517409 := by
  decide +kernel
/-- Cell 12 at j = 1401: u = 7331 + 1401*8192 = 11484323, B = 6614970130, arrivals 174/204. -/
theorem cell12_arrivals :
    iter 174 6614970130 = 1 ∧ iter 204 59534731169 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6614970130 ↔ P 59534731169 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 203, value 2. -/
theorem cell12_meet : iter 203 6614970130 = iter 203 59534731169 := by
  decide +kernel
/-- Cell 13 at j = 1401: u = 3235 + 1401*16384 = 22957219, B = 13223358226, arrivals 232/289. -/
theorem cell13_arrivals :
    iter 232 13223358226 = 1 ∧ iter 289 119010224033 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13223358226 ↔ P 119010224033 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 13223358226 ≠ iter k 119010224033 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1401: u = 11427 + 1401*32768 = 45919395, B = 26449571602, arrivals 149/233. -/
theorem cell14_arrivals :
    iter 149 26449571602 = 1 ∧ iter 233 238046144417 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26449571602 ↔ P 238046144417 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 232, value 2. -/
theorem cell14_meet : iter 232 26449571602 = iter 232 238046144417 := by
  decide +kernel
/-- Cell 16 at j = 1401: u = 27811 + 1401*131072 = 183659683, B = 105787977490, arrivals 132/132. -/
theorem cell16_arrivals :
    iter 132 105787977490 = 1 ∧ iter 132 952091797409 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 105787977490 ↔ P 952091797409 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 31, value 78538529. -/
theorem cell16_meet : iter 31 105787977490 = iter 31 952091797409 := by
  decide +kernel
/-- Cell 17 at j = 1401: u = 224419 + 1401*262144 = 367488163, B = 211673181970, arrivals 163/255. -/
theorem cell17_arrivals :
    iter 163 211673181970 = 1 ∧ iter 255 1905058637729 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 211673181970 ↔ P 1905058637729 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 254, value 2. -/
theorem cell17_meet : iter 254 211673181970 = iter 254 1905058637729 := by
  decide +kernel
/-- Cell 18 at j = 1401: u = 93347 + 1401*524288 = 734620835, B = 423141601042, arrivals 134/264. -/
theorem cell18_arrivals :
    iter 134 423141601042 = 1 ∧ iter 264 3808274409377 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 423141601042 ↔ P 3808274409377 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 263, value 2. -/
theorem cell18_meet : iter 263 423141601042 = iter 263 3808274409377 := by
  decide +kernel
/-- Cell 28 at j = 1401: u = 409824419 + 1401*452984832 = 635041574051, B = 365783946653458, arrivals 261/269. -/
theorem cell28_arrivals :
    iter 261 365783946653458 = 1 ∧ iter 269 3292055519881121 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 365783946653458 ↔ P 3292055519881121 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 268, value 2. -/
theorem cell28_meet : iter 268 365783946653458 = iter 268 3292055519881121 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 1401: [0, 3, 5, 13]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1614034 ≠ iter k 14526305 ∧
    iter k 12918034 ≠ iter k 116262305 ∧
    iter k 51648274 ≠ iter k 464834465 ∧
    iter k 13223358226 ≠ iter k 119010224033 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell5_never_meet k, cell13_never_meet k⟩

end GuardedOutstandingJ1401
