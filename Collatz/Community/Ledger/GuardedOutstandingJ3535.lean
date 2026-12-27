set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3535.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3535, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3535 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3535.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3535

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










/-- Cell 0 at j = 3535: u = 0 + 3535*2 = 7070, B = 4072402, arrivals 111/149. -/
theorem cell0_arrivals :
    iter 111 4072402 = 1 ∧ iter 149 36651617 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4072402 ↔ P 36651617 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 148, value 2. -/
theorem cell0_meet : iter 148 4072402 = iter 148 36651617 := by
  decide +kernel
/-- Cell 1 at j = 3535: u = 1 + 3535*4 = 14141, B = 8145298, arrivals 93/207. -/
theorem cell1_arrivals :
    iter 93 8145298 = 1 ∧ iter 207 73307681 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8145298 ↔ P 73307681 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 206, value 2. -/
theorem cell1_meet : iter 206 8145298 = iter 206 73307681 := by
  decide +kernel
/-- Cell 2 at j = 3535: u = 7 + 3535*8 = 28287, B = 16293394, arrivals 94/170. -/
theorem cell2_arrivals :
    iter 94 16293394 = 1 ∧ iter 170 146640545 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16293394 ↔ P 146640545 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 169, value 2. -/
theorem cell2_meet : iter 169 16293394 = iter 169 146640545 := by
  decide +kernel
/-- Cell 3 at j = 3535: u = 11 + 3535*16 = 56571, B = 32584978, arrivals 133/152. -/
theorem cell3_arrivals :
    iter 133 32584978 = 1 ∧ iter 152 293264801 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32584978 ↔ P 293264801 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 32584978 ≠ iter k 293264801 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3535: u = 19 + 3535*32 = 113139, B = 65168146, arrivals 96/115. -/
theorem cell4_arrivals :
    iter 96 65168146 = 1 ∧ iter 115 586513313 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 65168146 ↔ P 586513313 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 65168146 ≠ iter k 586513313 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3535: u = 3 + 3535*64 = 226243, B = 130316050, arrivals 181/211. -/
theorem cell5_arrivals :
    iter 181 130316050 = 1 ∧ iter 211 1172844449 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 130316050 ↔ P 1172844449 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 210, value 2. -/
theorem cell5_meet : iter 210 130316050 = iter 210 1172844449 := by
  decide +kernel
/-- Cell 6 at j = 3535: u = 99 + 3535*128 = 452579, B = 260685586, arrivals 117/155. -/
theorem cell6_arrivals :
    iter 117 260685586 = 1 ∧ iter 155 2346170273 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 260685586 ↔ P 2346170273 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 154, value 2. -/
theorem cell6_meet : iter 154 260685586 = iter 154 2346170273 := by
  decide +kernel
/-- Cell 7 at j = 3535: u = 35 + 3535*256 = 904995, B = 521277202, arrivals 137/137. -/
theorem cell7_arrivals :
    iter 137 521277202 = 1 ∧ iter 137 4691494817 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 521277202 ↔ P 4691494817 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 117419807. -/
theorem cell7_meet : iter 18 521277202 = iter 18 4691494817 := by
  decide +kernel
/-- Cell 8 at j = 3535: u = 419 + 3535*512 = 1810339, B = 1042755346, arrivals 157/157. -/
theorem cell8_arrivals :
    iter 157 1042755346 = 1 ∧ iter 157 9384798113 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1042755346 ↔ P 9384798113 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 80, value 389. -/
theorem cell8_meet : iter 80 1042755346 = iter 80 9384798113 := by
  decide +kernel
/-- Cell 9 at j = 3535: u = 675 + 3535*1024 = 3620515, B = 2085416722, arrivals 177/158. -/
theorem cell9_arrivals :
    iter 177 2085416722 = 1 ∧ iter 158 18768750497 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2085416722 ↔ P 18768750497 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2085416722 ≠ iter k 18768750497 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3535: u = 163 + 3535*2048 = 7239843, B = 4170149650, arrivals 121/121. -/
theorem cell10_arrivals :
    iter 121 4170149650 = 1 ∧ iter 121 37531346849 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4170149650 ↔ P 37531346849 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 68, value 26183. -/
theorem cell10_meet : iter 68 4170149650 = iter 68 37531346849 := by
  decide +kernel
/-- Cell 11 at j = 3535: u = 1187 + 3535*4096 = 14480547, B = 8340795154, arrivals 141/160. -/
theorem cell11_arrivals :
    iter 141 8340795154 = 1 ∧ iter 160 75067156385 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8340795154 ↔ P 75067156385 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 8340795154 ≠ iter k 75067156385 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3535: u = 7331 + 3535*8192 = 28966051, B = 16684445458, arrivals 134/264. -/
theorem cell12_arrivals :
    iter 134 16684445458 = 1 ∧ iter 264 150160009121 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16684445458 ↔ P 150160009121 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 263, value 2. -/
theorem cell12_meet : iter 263 16684445458 = iter 263 150160009121 := by
  decide +kernel
/-- Cell 13 at j = 3535: u = 3235 + 3535*16384 = 57920675, B = 33362308882, arrivals 105/173. -/
theorem cell13_arrivals :
    iter 105 33362308882 = 1 ∧ iter 173 300260779937 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33362308882 ↔ P 300260779937 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 172, value 2. -/
theorem cell13_meet : iter 172 33362308882 = iter 172 300260779937 := by
  decide +kernel
/-- Cell 14 at j = 3535: u = 11427 + 3535*32768 = 115846307, B = 66727472914, arrivals 144/255. -/
theorem cell14_arrivals :
    iter 144 66727472914 = 1 ∧ iter 255 600547256225 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 66727472914 ↔ P 600547256225 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 66727472914 ≠ iter k 600547256225 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3535: u = 27811 + 3535*131072 = 463367331, B = 266899582738, arrivals 203/146. -/
theorem cell16_arrivals :
    iter 203 266899582738 = 1 ∧ iter 146 2402096244641 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 266899582738 ↔ P 2402096244641 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 266899582738 ≠ iter k 2402096244641 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3535: u = 224419 + 3535*262144 = 926903459, B = 533896392466, arrivals 147/150. -/
theorem cell17_arrivals :
    iter 147 533896392466 = 1 ∧ iter 150 4805067532193 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 533896392466 ↔ P 4805067532193 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 533896392466 ≠ iter k 4805067532193 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3535: u = 93347 + 3535*524288 = 1853451427, B = 1067588022034, arrivals 205/167. -/
theorem cell18_arrivals :
    iter 205 1067588022034 = 1 ∧ iter 167 9608292198305 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1067588022034 ↔ P 9608292198305 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 204, value 2. -/
theorem cell18_meet : iter 204 1067588022034 = iter 204 9608292198305 := by
  decide +kernel
/-- Cell 28 at j = 3535: u = 409824419 + 3535*452984832 = 1601711205539, B = 922585654390546, arrivals 156/167. -/
theorem cell28_arrivals :
    iter 156 922585654390546 = 1 ∧ iter 167 8303270889514913 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 922585654390546 ↔ P 8303270889514913 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 922585654390546 ≠ iter k 8303270889514913 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 3535: [3, 4, 9, 11, 14, 16, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 32584978 ≠ iter k 293264801 ∧
    iter k 65168146 ≠ iter k 586513313 ∧
    iter k 2085416722 ≠ iter k 18768750497 ∧
    iter k 8340795154 ≠ iter k 75067156385 ∧
    iter k 66727472914 ≠ iter k 600547256225 ∧
    iter k 266899582738 ≠ iter k 2402096244641 ∧
    iter k 533896392466 ≠ iter k 4805067532193 ∧
    iter k 922585654390546 ≠ iter k 8303270889514913 :=
  ⟨cell3_never_meet k, cell4_never_meet k, cell9_never_meet k, cell11_never_meet k, cell14_never_meet k, cell16_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3535
