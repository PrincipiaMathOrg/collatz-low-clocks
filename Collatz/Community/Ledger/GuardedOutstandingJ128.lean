set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 128.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 128, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 128 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 128.  For the 11 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ128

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










/-- Cell 0 at j = 128: u = 0 + 128*2 = 256, B = 147538, arrivals 141/141. -/
theorem cell0_arrivals :
    iter 141 147538 = 1 ∧ iter 141 1327841 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 147538 ↔ P 1327841 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 34, value 9983. -/
theorem cell0_meet : iter 34 147538 = iter 34 1327841 := by
  decide +kernel
/-- Cell 1 at j = 128: u = 1 + 128*4 = 513, B = 295570, arrivals 58/169. -/
theorem cell1_arrivals :
    iter 58 295570 = 1 ∧ iter 169 2660129 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 295570 ↔ P 2660129 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 295570 ≠ iter k 2660129 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 128: u = 7 + 128*8 = 1031, B = 593938, arrivals 48/113. -/
theorem cell2_arrivals :
    iter 48 593938 = 1 ∧ iter 113 5345441 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 593938 ↔ P 5345441 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 593938 ≠ iter k 5345441 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 128: u = 11 + 128*16 = 2059, B = 1186066, arrivals 114/171. -/
theorem cell3_arrivals :
    iter 114 1186066 = 1 ∧ iter 171 10674593 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1186066 ↔ P 10674593 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 1186066 ≠ iter k 10674593 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 128: u = 19 + 128*32 = 4115, B = 2370322, arrivals 83/99. -/
theorem cell4_arrivals :
    iter 83 2370322 = 1 ∧ iter 99 21332897 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2370322 ↔ P 21332897 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 98, value 2. -/
theorem cell4_meet : iter 98 2370322 = iter 98 21332897 := by
  decide +kernel
/-- Cell 5 at j = 128: u = 3 + 128*64 = 8195, B = 4720402, arrivals 89/192. -/
theorem cell5_arrivals :
    iter 89 4720402 = 1 ∧ iter 192 42483617 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4720402 ↔ P 42483617 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 4720402 ≠ iter k 42483617 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 128: u = 99 + 128*128 = 16483, B = 9494290, arrivals 139/174. -/
theorem cell6_arrivals :
    iter 139 9494290 = 1 ∧ iter 174 85448609 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9494290 ↔ P 85448609 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 9494290 ≠ iter k 85448609 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 128: u = 35 + 128*256 = 32803, B = 18894610, arrivals 102/102. -/
theorem cell7_arrivals :
    iter 102 18894610 = 1 ∧ iter 102 170051489 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18894610 ↔ P 170051489 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 1891595. -/
theorem cell7_meet : iter 16 18894610 = iter 16 170051489 := by
  decide +kernel
/-- Cell 8 at j = 128: u = 419 + 128*512 = 65955, B = 37990162, arrivals 73/73. -/
theorem cell8_arrivals :
    iter 73 37990162 = 1 ∧ iter 73 341911457 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37990162 ↔ P 341911457 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 2852480. -/
theorem cell8_meet : iter 18 37990162 = iter 18 341911457 := by
  decide +kernel
/-- Cell 9 at j = 128: u = 675 + 128*1024 = 131747, B = 75886354, arrivals 88/104. -/
theorem cell9_arrivals :
    iter 88 75886354 = 1 ∧ iter 104 682977185 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 75886354 ↔ P 682977185 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 103, value 2. -/
theorem cell9_meet : iter 103 75886354 = iter 103 682977185 := by
  decide +kernel
/-- Cell 10 at j = 128: u = 163 + 128*2048 = 262307, B = 151088914, arrivals 94/197. -/
theorem cell10_arrivals :
    iter 94 151088914 = 1 ∧ iter 197 1359800225 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 151088914 ↔ P 1359800225 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 151088914 ≠ iter k 1359800225 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 128: u = 1187 + 128*4096 = 525475, B = 302673682, arrivals 90/152. -/
theorem cell11_arrivals :
    iter 90 302673682 = 1 ∧ iter 152 2724063137 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 302673682 ↔ P 2724063137 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 151, value 2. -/
theorem cell11_meet : iter 151 302673682 = iter 151 2724063137 := by
  decide +kernel
/-- Cell 12 at j = 128: u = 7331 + 128*8192 = 1055907, B = 608202514, arrivals 77/188. -/
theorem cell12_arrivals :
    iter 77 608202514 = 1 ∧ iter 188 5473822625 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 608202514 ↔ P 5473822625 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 608202514 ≠ iter k 5473822625 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 128: u = 3235 + 128*16384 = 2100387, B = 1209822994, arrivals 200/311. -/
theorem cell13_arrivals :
    iter 200 1209822994 = 1 ∧ iter 311 10888406945 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1209822994 ↔ P 10888406945 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 1209822994 ≠ iter k 10888406945 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 128: u = 11427 + 128*32768 = 4205731, B = 2422501138, arrivals 109/182. -/
theorem cell14_arrivals :
    iter 109 2422501138 = 1 ∧ iter 182 21802510241 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2422501138 ↔ P 21802510241 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 2422501138 ≠ iter k 21802510241 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 128: u = 27811 + 128*131072 = 16805027, B = 9679695634, arrivals 184/241. -/
theorem cell16_arrivals :
    iter 184 9679695634 = 1 ∧ iter 241 87117260705 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9679695634 ↔ P 87117260705 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 9679695634 ≠ iter k 87117260705 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 128: u = 224419 + 128*262144 = 33778851, B = 19456618258, arrivals 128/158. -/
theorem cell17_arrivals :
    iter 128 19456618258 = 1 ∧ iter 158 175109564321 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19456618258 ↔ P 175109564321 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 157, value 2. -/
theorem cell17_meet : iter 157 19456618258 = iter 157 175109564321 := by
  decide +kernel
/-- Cell 18 at j = 128: u = 93347 + 128*524288 = 67202211, B = 38708473618, arrivals 159/129. -/
theorem cell18_arrivals :
    iter 159 38708473618 = 1 ∧ iter 129 348376262561 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38708473618 ↔ P 348376262561 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 158, value 2. -/
theorem cell18_meet : iter 158 38708473618 = iter 158 348376262561 := by
  decide +kernel
/-- Cell 28 at j = 128: u = 409824419 + 128*452984832 = 58391882915, B = 33633724559122, arrivals 191/172. -/
theorem cell28_arrivals :
    iter 191 33633724559122 = 1 ∧ iter 172 302703521032097 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33633724559122 ↔ P 302703521032097 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 33633724559122 ≠ iter k 302703521032097 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 11 opposite-parity cells at j = 128: [1, 2, 3, 5, 6, 10, 12, 13, 14, 16, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 295570 ≠ iter k 2660129 ∧
    iter k 593938 ≠ iter k 5345441 ∧
    iter k 1186066 ≠ iter k 10674593 ∧
    iter k 4720402 ≠ iter k 42483617 ∧
    iter k 9494290 ≠ iter k 85448609 ∧
    iter k 151088914 ≠ iter k 1359800225 ∧
    iter k 608202514 ≠ iter k 5473822625 ∧
    iter k 1209822994 ≠ iter k 10888406945 ∧
    iter k 2422501138 ≠ iter k 21802510241 ∧
    iter k 9679695634 ≠ iter k 87117260705 ∧
    iter k 33633724559122 ≠ iter k 302703521032097 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell5_never_meet k, cell6_never_meet k, cell10_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k, cell16_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ128
