set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1583.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1583, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1583 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1583.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1583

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










/-- Cell 0 at j = 1583: u = 0 + 1583*2 = 3166, B = 1823698, arrivals 124/113. -/
theorem cell0_arrivals :
    iter 124 1823698 = 1 ∧ iter 113 16413281 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1823698 ↔ P 16413281 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1823698 ≠ iter k 16413281 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1583: u = 1 + 1583*4 = 6333, B = 3647890, arrivals 44/87. -/
theorem cell1_arrivals :
    iter 44 3647890 = 1 ∧ iter 87 32831009 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3647890 ↔ P 32831009 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 3647890 ≠ iter k 32831009 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1583: u = 7 + 1583*8 = 12671, B = 7298578, arrivals 153/129. -/
theorem cell2_arrivals :
    iter 153 7298578 = 1 ∧ iter 129 65687201 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7298578 ↔ P 65687201 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 152, value 2. -/
theorem cell2_meet : iter 152 7298578 = iter 152 65687201 := by
  decide +kernel
/-- Cell 3 at j = 1583: u = 11 + 1583*16 = 25339, B = 14595346, arrivals 154/135. -/
theorem cell3_arrivals :
    iter 154 14595346 = 1 ∧ iter 135 131358113 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14595346 ↔ P 131358113 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 14595346 ≠ iter k 131358113 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1583: u = 19 + 1583*32 = 50675, B = 29188882, arrivals 79/220. -/
theorem cell4_arrivals :
    iter 79 29188882 = 1 ∧ iter 220 262699937 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29188882 ↔ P 262699937 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 29188882 ≠ iter k 262699937 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1583: u = 3 + 1583*64 = 101315, B = 58357522, arrivals 148/148. -/
theorem cell5_arrivals :
    iter 148 58357522 = 1 ∧ iter 148 525217697 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 58357522 ↔ P 525217697 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 119, value 911. -/
theorem cell5_meet : iter 119 58357522 = iter 119 525217697 := by
  decide +kernel
/-- Cell 6 at j = 1583: u = 99 + 1583*128 = 202723, B = 116768530, arrivals 157/133. -/
theorem cell6_arrivals :
    iter 157 116768530 = 1 ∧ iter 133 1050916769 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 116768530 ↔ P 1050916769 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 156, value 2. -/
theorem cell6_meet : iter 156 116768530 = iter 156 1050916769 := by
  decide +kernel
/-- Cell 7 at j = 1583: u = 35 + 1583*256 = 405283, B = 233443090, arrivals 150/150. -/
theorem cell7_arrivals :
    iter 150 233443090 = 1 ∧ iter 150 2100987809 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 233443090 ↔ P 2100987809 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 52584005. -/
theorem cell7_meet : iter 18 233443090 = iter 18 2100987809 := by
  decide +kernel
/-- Cell 8 at j = 1583: u = 419 + 1583*512 = 810915, B = 467087122, arrivals 224/102. -/
theorem cell8_arrivals :
    iter 224 467087122 = 1 ∧ iter 102 4203784097 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 467087122 ↔ P 4203784097 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 223, value 2. -/
theorem cell8_meet : iter 223 467087122 = iter 223 4203784097 := by
  decide +kernel
/-- Cell 9 at j = 1583: u = 675 + 1583*1024 = 1621667, B = 934080274, arrivals 152/168. -/
theorem cell9_arrivals :
    iter 152 934080274 = 1 ∧ iter 168 8406722465 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 934080274 ↔ P 8406722465 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 167, value 2. -/
theorem cell9_meet : iter 167 934080274 = iter 167 8406722465 := by
  decide +kernel
/-- Cell 10 at j = 1583: u = 163 + 1583*2048 = 3242147, B = 1867476754, arrivals 134/123. -/
theorem cell10_arrivals :
    iter 134 1867476754 = 1 ∧ iter 123 16807290785 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1867476754 ↔ P 16807290785 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1867476754 ≠ iter k 16807290785 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1583: u = 1187 + 1583*4096 = 6485155, B = 3735449362, arrivals 254/254. -/
theorem cell11_arrivals :
    iter 254 3735449362 = 1 ∧ iter 254 33619044257 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3735449362 ↔ P 33619044257 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 75, value 3606326. -/
theorem cell11_meet : iter 75 3735449362 = iter 75 33619044257 := by
  decide +kernel
/-- Cell 12 at j = 1583: u = 7331 + 1583*8192 = 12975267, B = 7473753874, arrivals 139/125. -/
theorem cell12_arrivals :
    iter 139 7473753874 = 1 ∧ iter 125 67263784865 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7473753874 ↔ P 67263784865 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 138, value 2. -/
theorem cell12_meet : iter 138 7473753874 = iter 138 67263784865 := by
  decide +kernel
/-- Cell 13 at j = 1583: u = 3235 + 1583*16384 = 25939107, B = 14940925714, arrivals 137/137. -/
theorem cell13_arrivals :
    iter 137 14940925714 = 1 ∧ iter 137 134468331425 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14940925714 ↔ P 134468331425 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 57, value 87842. -/
theorem cell13_meet : iter 57 14940925714 = iter 57 134468331425 := by
  decide +kernel
/-- Cell 14 at j = 1583: u = 11427 + 1583*32768 = 51883171, B = 29884706578, arrivals 176/157. -/
theorem cell14_arrivals :
    iter 176 29884706578 = 1 ∧ iter 157 268962359201 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29884706578 ↔ P 268962359201 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 29884706578 ≠ iter k 268962359201 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1583: u = 27811 + 1583*131072 = 207514787, B = 119528517394, arrivals 129/159. -/
theorem cell16_arrivals :
    iter 129 119528517394 = 1 ∧ iter 159 1075756656545 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 119528517394 ↔ P 1075756656545 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 158, value 2. -/
theorem cell16_meet : iter 158 119528517394 = iter 158 1075756656545 := by
  decide +kernel
/-- Cell 17 at j = 1583: u = 224419 + 1583*262144 = 415198371, B = 239154261778, arrivals 233/233. -/
theorem cell17_arrivals :
    iter 233 239154261778 = 1 ∧ iter 233 2152388356001 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 239154261778 ↔ P 2152388356001 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 167, value 47. -/
theorem cell17_meet : iter 167 239154261778 = iter 167 2152388356001 := by
  decide +kernel
/-- Cell 18 at j = 1583: u = 93347 + 1583*524288 = 830041251, B = 478103760658, arrivals 261/131. -/
theorem cell18_arrivals :
    iter 261 478103760658 = 1 ∧ iter 131 4302933845921 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 478103760658 ↔ P 4302933845921 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 260, value 2. -/
theorem cell18_meet : iter 260 478103760658 = iter 260 4302933845921 := by
  decide +kernel
/-- Cell 28 at j = 1583: u = 409824419 + 1583*452984832 = 717484813475, B = 413271252561682, arrivals 220/239. -/
theorem cell28_arrivals :
    iter 220 413271252561682 = 1 ∧ iter 239 3719441273055137 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 413271252561682 ↔ P 3719441273055137 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 413271252561682 ≠ iter k 3719441273055137 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 1583: [0, 1, 3, 4, 10, 14, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1823698 ≠ iter k 16413281 ∧
    iter k 3647890 ≠ iter k 32831009 ∧
    iter k 14595346 ≠ iter k 131358113 ∧
    iter k 29188882 ≠ iter k 262699937 ∧
    iter k 1867476754 ≠ iter k 16807290785 ∧
    iter k 29884706578 ≠ iter k 268962359201 ∧
    iter k 413271252561682 ≠ iter k 3719441273055137 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell3_never_meet k, cell4_never_meet k, cell10_never_meet k, cell14_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1583
