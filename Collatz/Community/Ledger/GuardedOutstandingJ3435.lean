set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3435.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3435, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3435 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3435.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3435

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










/-- Cell 0 at j = 3435: u = 0 + 3435*2 = 6870, B = 3957202, arrivals 68/130. -/
theorem cell0_arrivals :
    iter 68 3957202 = 1 ∧ iter 130 35614817 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3957202 ↔ P 35614817 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 129, value 2. -/
theorem cell0_meet : iter 129 3957202 = iter 129 35614817 := by
  decide +kernel
/-- Cell 1 at j = 3435: u = 1 + 3435*4 = 13741, B = 7914898, arrivals 123/99. -/
theorem cell1_arrivals :
    iter 123 7914898 = 1 ∧ iter 99 71234081 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7914898 ↔ P 71234081 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 122, value 2. -/
theorem cell1_meet : iter 122 7914898 = iter 122 71234081 := by
  decide +kernel
/-- Cell 2 at j = 3435: u = 7 + 3435*8 = 27487, B = 15832594, arrivals 70/143. -/
theorem cell2_arrivals :
    iter 70 15832594 = 1 ∧ iter 143 142493345 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15832594 ↔ P 142493345 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 15832594 ≠ iter k 142493345 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3435: u = 11 + 3435*16 = 54971, B = 31663378, arrivals 144/144. -/
theorem cell3_arrivals :
    iter 144 31663378 = 1 ∧ iter 144 284970401 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31663378 ↔ P 284970401 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 30, value 1269398. -/
theorem cell3_meet : iter 30 31663378 = iter 30 284970401 := by
  decide +kernel
/-- Cell 4 at j = 3435: u = 19 + 3435*32 = 109939, B = 63324946, arrivals 118/183. -/
theorem cell4_arrivals :
    iter 118 63324946 = 1 ∧ iter 183 569924513 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 63324946 ↔ P 569924513 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 63324946 ≠ iter k 569924513 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3435: u = 3 + 3435*64 = 219843, B = 126629650, arrivals 89/119. -/
theorem cell5_arrivals :
    iter 89 126629650 = 1 ∧ iter 119 1139666849 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 126629650 ↔ P 1139666849 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 118, value 2. -/
theorem cell5_meet : iter 118 126629650 = iter 118 1139666849 := by
  decide +kernel
/-- Cell 6 at j = 3435: u = 99 + 3435*128 = 439779, B = 253312786, arrivals 147/193. -/
theorem cell6_arrivals :
    iter 147 253312786 = 1 ∧ iter 193 2279815073 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 253312786 ↔ P 2279815073 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 192, value 2. -/
theorem cell6_meet : iter 192 253312786 = iter 192 2279815073 := by
  decide +kernel
/-- Cell 7 at j = 3435: u = 35 + 3435*256 = 879395, B = 506531602, arrivals 202/202. -/
theorem cell7_arrivals :
    iter 202 506531602 = 1 ∧ iter 202 4558784417 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 506531602 ↔ P 4558784417 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 20, value 256721177. -/
theorem cell7_meet : iter 20 506531602 = iter 20 4558784417 := by
  decide +kernel
/-- Cell 8 at j = 3435: u = 419 + 3435*512 = 1759139, B = 1013264146, arrivals 106/76. -/
theorem cell8_arrivals :
    iter 106 1013264146 = 1 ∧ iter 76 9119377313 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1013264146 ↔ P 9119377313 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 105, value 2. -/
theorem cell8_meet : iter 105 1013264146 = iter 105 9119377313 := by
  decide +kernel
/-- Cell 9 at j = 3435: u = 675 + 3435*1024 = 3518115, B = 2026434322, arrivals 139/93. -/
theorem cell9_arrivals :
    iter 139 2026434322 = 1 ∧ iter 93 18237908897 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2026434322 ↔ P 18237908897 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 138, value 2. -/
theorem cell9_meet : iter 138 2026434322 = iter 138 18237908897 := by
  decide +kernel
/-- Cell 10 at j = 3435: u = 163 + 3435*2048 = 7035043, B = 4052184850, arrivals 78/78. -/
theorem cell10_arrivals :
    iter 78 4052184850 = 1 ∧ iter 78 36469663649 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4052184850 ↔ P 36469663649 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 44, value 267716. -/
theorem cell10_meet : iter 44 4052184850 = iter 44 36469663649 := by
  decide +kernel
/-- Cell 11 at j = 3435: u = 1187 + 3435*4096 = 14070947, B = 8104865554, arrivals 141/179. -/
theorem cell11_arrivals :
    iter 141 8104865554 = 1 ∧ iter 179 72943789985 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8104865554 ↔ P 72943789985 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 178, value 2. -/
theorem cell11_meet : iter 178 8104865554 = iter 178 72943789985 := by
  decide +kernel
/-- Cell 12 at j = 3435: u = 7331 + 3435*8192 = 28146851, B = 16212586258, arrivals 283/134. -/
theorem cell12_arrivals :
    iter 283 16212586258 = 1 ∧ iter 134 145913276321 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16212586258 ↔ P 145913276321 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 16212586258 ≠ iter k 145913276321 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3435: u = 3235 + 3435*16384 = 56282275, B = 32418590482, arrivals 111/181. -/
theorem cell13_arrivals :
    iter 111 32418590482 = 1 ∧ iter 181 291767314337 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32418590482 ↔ P 291767314337 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 180, value 2. -/
theorem cell13_meet : iter 180 32418590482 = iter 180 291767314337 := by
  decide +kernel
/-- Cell 14 at j = 3435: u = 11427 + 3435*32768 = 112569507, B = 64840036114, arrivals 144/144. -/
theorem cell14_arrivals :
    iter 144 64840036114 = 1 ∧ iter 144 583560325025 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 64840036114 ↔ P 583560325025 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 61, value 156320138. -/
theorem cell14_meet : iter 61 64840036114 = iter 61 583560325025 := by
  decide +kernel
/-- Cell 16 at j = 3435: u = 27811 + 3435*131072 = 450260131, B = 259349835538, arrivals 146/146. -/
theorem cell16_arrivals :
    iter 146 259349835538 = 1 ∧ iter 146 2334148519841 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 259349835538 ↔ P 2334148519841 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 122, value 692. -/
theorem cell16_meet : iter 122 259349835538 = iter 122 2334148519841 := by
  decide +kernel
/-- Cell 17 at j = 3435: u = 224419 + 3435*262144 = 900689059, B = 518796898066, arrivals 147/234. -/
theorem cell17_arrivals :
    iter 147 518796898066 = 1 ∧ iter 234 4669172082593 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 518796898066 ↔ P 4669172082593 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 518796898066 ≠ iter k 4669172082593 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3435: u = 93347 + 3435*524288 = 1801022627, B = 1037389033234, arrivals 159/148. -/
theorem cell18_arrivals :
    iter 159 1037389033234 = 1 ∧ iter 148 9336501299105 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1037389033234 ↔ P 9336501299105 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1037389033234 ≠ iter k 9336501299105 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3435: u = 409824419 + 3435*452984832 = 1556412722339, B = 896493728067346, arrivals 221/153. -/
theorem cell28_arrivals :
    iter 221 896493728067346 = 1 ∧ iter 153 8068443552606113 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 896493728067346 ↔ P 8068443552606113 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 220, value 2. -/
theorem cell28_meet : iter 220 896493728067346 = iter 220 8068443552606113 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 3435: [2, 4, 12, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 15832594 ≠ iter k 142493345 ∧
    iter k 63324946 ≠ iter k 569924513 ∧
    iter k 16212586258 ≠ iter k 145913276321 ∧
    iter k 518796898066 ≠ iter k 4669172082593 ∧
    iter k 1037389033234 ≠ iter k 9336501299105 :=
  ⟨cell2_never_meet k, cell4_never_meet k, cell12_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3435
