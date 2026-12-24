set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1301.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1301, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1301 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1301.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1301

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










/-- Cell 0 at j = 1301: u = 0 + 1301*2 = 2602, B = 1498834, arrivals 92/76. -/
theorem cell0_arrivals :
    iter 92 1498834 = 1 ∧ iter 76 13489505 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1498834 ↔ P 13489505 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 91, value 2. -/
theorem cell0_meet : iter 91 1498834 = iter 91 13489505 := by
  decide +kernel
/-- Cell 1 at j = 1301: u = 1 + 1301*4 = 5205, B = 2998162, arrivals 77/139. -/
theorem cell1_arrivals :
    iter 77 2998162 = 1 ∧ iter 139 26983457 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2998162 ↔ P 26983457 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 138, value 2. -/
theorem cell1_meet : iter 138 2998162 = iter 138 26983457 := by
  decide +kernel
/-- Cell 2 at j = 1301: u = 7 + 1301*8 = 10415, B = 5999122, arrivals 121/167. -/
theorem cell2_arrivals :
    iter 121 5999122 = 1 ∧ iter 167 53992097 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5999122 ↔ P 53992097 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 166, value 2. -/
theorem cell2_meet : iter 166 5999122 = iter 166 53992097 := by
  decide +kernel
/-- Cell 3 at j = 1301: u = 11 + 1301*16 = 20827, B = 11996434, arrivals 168/122. -/
theorem cell3_arrivals :
    iter 168 11996434 = 1 ∧ iter 122 107967905 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11996434 ↔ P 107967905 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 167, value 2. -/
theorem cell3_meet : iter 167 11996434 = iter 167 107967905 := by
  decide +kernel
/-- Cell 4 at j = 1301: u = 19 + 1301*32 = 41651, B = 23991058, arrivals 80/96. -/
theorem cell4_arrivals :
    iter 80 23991058 = 1 ∧ iter 96 215919521 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23991058 ↔ P 215919521 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 95, value 2. -/
theorem cell4_meet : iter 95 23991058 = iter 95 215919521 := by
  decide +kernel
/-- Cell 5 at j = 1301: u = 3 + 1301*64 = 83267, B = 47961874, arrivals 116/113. -/
theorem cell5_arrivals :
    iter 116 47961874 = 1 ∧ iter 113 431656865 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 47961874 ↔ P 431656865 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 47961874 ≠ iter k 431656865 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1301: u = 99 + 1301*128 = 166627, B = 95977234, arrivals 166/133. -/
theorem cell6_arrivals :
    iter 166 95977234 = 1 ∧ iter 133 863795105 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 95977234 ↔ P 863795105 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 95977234 ≠ iter k 863795105 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1301: u = 35 + 1301*256 = 333091, B = 191860498, arrivals 221/83. -/
theorem cell7_arrivals :
    iter 221 191860498 = 1 ∧ iter 83 1726744481 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 191860498 ↔ P 1726744481 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 220, value 2. -/
theorem cell7_meet : iter 220 191860498 = iter 220 1726744481 := by
  decide +kernel
/-- Cell 8 at j = 1301: u = 419 + 1301*512 = 666531, B = 383921938, arrivals 173/173. -/
theorem cell8_arrivals :
    iter 173 383921938 = 1 ∧ iter 173 3455297441 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 383921938 ↔ P 3455297441 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 22, value 16214996. -/
theorem cell8_meet : iter 22 383921938 = iter 22 3455297441 := by
  decide +kernel
/-- Cell 9 at j = 1301: u = 675 + 1301*1024 = 1332899, B = 767749906, arrivals 231/174. -/
theorem cell9_arrivals :
    iter 231 767749906 = 1 ∧ iter 174 6909749153 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 767749906 ↔ P 6909749153 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 767749906 ≠ iter k 6909749153 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1301: u = 163 + 1301*2048 = 2664611, B = 1534816018, arrivals 156/194. -/
theorem cell10_arrivals :
    iter 156 1534816018 = 1 ∧ iter 194 13813344161 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1534816018 ↔ P 13813344161 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 193, value 2. -/
theorem cell10_meet : iter 193 1534816018 = iter 193 13813344161 := by
  decide +kernel
/-- Cell 11 at j = 1301: u = 1187 + 1301*4096 = 5330083, B = 3070127890, arrivals 138/92. -/
theorem cell11_arrivals :
    iter 138 3070127890 = 1 ∧ iter 92 27631151009 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3070127890 ↔ P 27631151009 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 137, value 2. -/
theorem cell11_meet : iter 137 3070127890 = iter 137 27631151009 := by
  decide +kernel
/-- Cell 12 at j = 1301: u = 7331 + 1301*8192 = 10665123, B = 6143110930, arrivals 158/177. -/
theorem cell12_arrivals :
    iter 158 6143110930 = 1 ∧ iter 177 55287998369 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6143110930 ↔ P 55287998369 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 6143110930 ≠ iter k 55287998369 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1301: u = 3235 + 1301*16384 = 21318819, B = 12279639826, arrivals 159/159. -/
theorem cell13_arrivals :
    iter 159 12279639826 = 1 ∧ iter 159 110516758433 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12279639826 ↔ P 110516758433 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 89, value 527492. -/
theorem cell13_meet : iter 89 12279639826 = iter 89 110516758433 := by
  decide +kernel
/-- Cell 14 at j = 1301: u = 11427 + 1301*32768 = 42642595, B = 24562134802, arrivals 198/263. -/
theorem cell14_arrivals :
    iter 198 24562134802 = 1 ∧ iter 263 221059213217 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24562134802 ↔ P 221059213217 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 24562134802 ≠ iter k 221059213217 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1301: u = 27811 + 1301*131072 = 170552483, B = 98238230290, arrivals 162/176. -/
theorem cell16_arrivals :
    iter 162 98238230290 = 1 ∧ iter 176 884144072609 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 98238230290 ↔ P 884144072609 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 175, value 2. -/
theorem cell16_meet : iter 175 98238230290 = iter 175 884144072609 := by
  decide +kernel
/-- Cell 17 at j = 1301: u = 224419 + 1301*262144 = 341273763, B = 196573687570, arrivals 163/128. -/
theorem cell17_arrivals :
    iter 163 196573687570 = 1 ∧ iter 128 1769163188129 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 196573687570 ↔ P 1769163188129 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 196573687570 ≠ iter k 1769163188129 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1301: u = 93347 + 1301*524288 = 682192035, B = 392942612242, arrivals 156/221. -/
theorem cell18_arrivals :
    iter 156 392942612242 = 1 ∧ iter 221 3536483510177 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 392942612242 ↔ P 3536483510177 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 392942612242 ≠ iter k 3536483510177 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1301: u = 409824419 + 1301*452984832 = 589743090851, B = 339692020330258, arrivals 134/134. -/
theorem cell28_arrivals :
    iter 134 339692020330258 = 1 ∧ iter 134 3057228182972321 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 339692020330258 ↔ P 3057228182972321 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 52, value 262996922. -/
theorem cell28_meet : iter 52 339692020330258 = iter 52 3057228182972321 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 1301: [5, 6, 9, 12, 14, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 47961874 ≠ iter k 431656865 ∧
    iter k 95977234 ≠ iter k 863795105 ∧
    iter k 767749906 ≠ iter k 6909749153 ∧
    iter k 6143110930 ≠ iter k 55287998369 ∧
    iter k 24562134802 ≠ iter k 221059213217 ∧
    iter k 196573687570 ≠ iter k 1769163188129 ∧
    iter k 392942612242 ≠ iter k 3536483510177 :=
  ⟨cell5_never_meet k, cell6_never_meet k, cell9_never_meet k, cell12_never_meet k, cell14_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1301
