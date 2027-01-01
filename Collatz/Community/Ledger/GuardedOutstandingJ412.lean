set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 412.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 412, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 412 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 412.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ412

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










/-- Cell 0 at j = 412: u = 0 + 412*2 = 824, B = 474706, arrivals 54/157. -/
theorem cell0_arrivals :
    iter 54 474706 = 1 ∧ iter 157 4272353 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 474706 ↔ P 4272353 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 474706 ≠ iter k 4272353 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 412: u = 1 + 412*4 = 1649, B = 949906, arrivals 85/158. -/
theorem cell1_arrivals :
    iter 85 949906 = 1 ∧ iter 158 8549153 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 949906 ↔ P 8549153 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 949906 ≠ iter k 8549153 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 412: u = 7 + 412*8 = 3303, B = 1902610, arrivals 102/140. -/
theorem cell2_arrivals :
    iter 102 1902610 = 1 ∧ iter 140 17123489 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1902610 ↔ P 17123489 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 139, value 2. -/
theorem cell2_meet : iter 139 1902610 = iter 139 17123489 := by
  decide +kernel
/-- Cell 3 at j = 412: u = 11 + 412*16 = 6603, B = 3803410, arrivals 179/122. -/
theorem cell3_arrivals :
    iter 179 3803410 = 1 ∧ iter 122 34230689 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3803410 ↔ P 34230689 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 3803410 ≠ iter k 34230689 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 412: u = 19 + 412*32 = 13203, B = 7605010, arrivals 61/169. -/
theorem cell4_arrivals :
    iter 61 7605010 = 1 ∧ iter 169 68445089 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7605010 ↔ P 68445089 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 168, value 2. -/
theorem cell4_meet : iter 168 7605010 = iter 168 68445089 := by
  decide +kernel
/-- Cell 5 at j = 412: u = 3 + 412*64 = 26371, B = 15189778, arrivals 162/78. -/
theorem cell5_arrivals :
    iter 162 15189778 = 1 ∧ iter 78 136708001 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15189778 ↔ P 136708001 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 161, value 2. -/
theorem cell5_meet : iter 161 15189778 = iter 161 136708001 := by
  decide +kernel
/-- Cell 6 at j = 412: u = 99 + 412*128 = 52835, B = 30433042, arrivals 60/190. -/
theorem cell6_arrivals :
    iter 60 30433042 = 1 ∧ iter 190 273897377 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30433042 ↔ P 273897377 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 189, value 2. -/
theorem cell6_meet : iter 189 30433042 = iter 189 273897377 := by
  decide +kernel
/-- Cell 7 at j = 412: u = 35 + 412*256 = 105507, B = 60772114, arrivals 75/75. -/
theorem cell7_arrivals :
    iter 75 60772114 = 1 ∧ iter 75 546949025 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 60772114 ↔ P 546949025 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 6084074. -/
theorem cell7_meet : iter 16 60772114 = iter 16 546949025 := by
  decide +kernel
/-- Cell 8 at j = 412: u = 419 + 412*512 = 211363, B = 121745170, arrivals 173/81. -/
theorem cell8_arrivals :
    iter 173 121745170 = 1 ∧ iter 81 1095706529 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 121745170 ↔ P 1095706529 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 172, value 2. -/
theorem cell8_meet : iter 172 121745170 = iter 172 1095706529 := by
  decide +kernel
/-- Cell 9 at j = 412: u = 675 + 412*1024 = 422563, B = 243396370, arrivals 166/166. -/
theorem cell9_arrivals :
    iter 166 243396370 = 1 ∧ iter 166 2190567329 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 243396370 ↔ P 2190567329 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 160, value 20. -/
theorem cell9_meet : iter 160 243396370 = iter 160 2190567329 := by
  decide +kernel
/-- Cell 10 at j = 412: u = 163 + 412*2048 = 843939, B = 486108946, arrivals 83/78. -/
theorem cell10_arrivals :
    iter 83 486108946 = 1 ∧ iter 78 4374980513 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 486108946 ↔ P 4374980513 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 486108946 ≠ iter k 4374980513 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 412: u = 1187 + 412*4096 = 1688739, B = 972713746, arrivals 149/149. -/
theorem cell11_arrivals :
    iter 149 972713746 = 1 ∧ iter 149 8754423713 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 972713746 ↔ P 8754423713 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 28, value 5777255. -/
theorem cell11_meet : iter 28 972713746 = iter 28 8754423713 := by
  decide +kernel
/-- Cell 12 at j = 412: u = 7331 + 412*8192 = 3382435, B = 1948282642, arrivals 112/177. -/
theorem cell12_arrivals :
    iter 112 1948282642 = 1 ∧ iter 177 17534543777 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1948282642 ↔ P 17534543777 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 1948282642 ≠ iter k 17534543777 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 412: u = 3235 + 412*16384 = 6753443, B = 3889983250, arrivals 197/135. -/
theorem cell13_arrivals :
    iter 197 3889983250 = 1 ∧ iter 135 35009849249 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3889983250 ↔ P 35009849249 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 196, value 2. -/
theorem cell13_meet : iter 196 3889983250 = iter 196 35009849249 := by
  decide +kernel
/-- Cell 14 at j = 412: u = 11427 + 412*32768 = 13511843, B = 7782821650, arrivals 136/136. -/
theorem cell14_arrivals :
    iter 136 7782821650 = 1 ∧ iter 136 70045394849 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7782821650 ↔ P 70045394849 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 42, value 18510734. -/
theorem cell14_meet : iter 42 7782821650 = iter 42 70045394849 := by
  decide +kernel
/-- Cell 16 at j = 412: u = 27811 + 412*131072 = 54029475, B = 31120977682, arrivals 108/138. -/
theorem cell16_arrivals :
    iter 108 31120977682 = 1 ∧ iter 138 280088799137 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31120977682 ↔ P 280088799137 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 137, value 2. -/
theorem cell16_meet : iter 137 31120977682 = iter 137 280088799137 := by
  decide +kernel
/-- Cell 17 at j = 412: u = 224419 + 412*262144 = 108227747, B = 62339182354, arrivals 90/258. -/
theorem cell17_arrivals :
    iter 90 62339182354 = 1 ∧ iter 258 561052641185 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 62339182354 ↔ P 561052641185 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 257, value 2. -/
theorem cell17_meet : iter 257 62339182354 = iter 257 561052641185 := by
  decide +kernel
/-- Cell 18 at j = 412: u = 93347 + 412*524288 = 216100003, B = 124473601810, arrivals 156/140. -/
theorem cell18_arrivals :
    iter 156 124473601810 = 1 ∧ iter 140 1120262416289 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 124473601810 ↔ P 1120262416289 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 155, value 2. -/
theorem cell18_meet : iter 155 124473601810 = iter 155 1120262416289 := by
  decide +kernel
/-- Cell 28 at j = 412: u = 409824419 + 412*452984832 = 187039575203, B = 107734795317010, arrivals 291/207. -/
theorem cell28_arrivals :
    iter 291 107734795317010 = 1 ∧ iter 207 969613157853089 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 107734795317010 ↔ P 969613157853089 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 290, value 2. -/
theorem cell28_meet : iter 290 107734795317010 = iter 290 969613157853089 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 412: [0, 1, 3, 10, 12]. -/
theorem never_meet_cells (k : Nat) :
    iter k 474706 ≠ iter k 4272353 ∧
    iter k 949906 ≠ iter k 8549153 ∧
    iter k 3803410 ≠ iter k 34230689 ∧
    iter k 486108946 ≠ iter k 4374980513 ∧
    iter k 1948282642 ≠ iter k 17534543777 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell3_never_meet k, cell10_never_meet k, cell12_never_meet k⟩

end GuardedOutstandingJ412
