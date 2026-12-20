set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 107.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 107, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 107 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 107.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ107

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










/-- Cell 0 at j = 107: u = 0 + 107*2 = 214, B = 123346, arrivals 90/109. -/
theorem cell0_arrivals :
    iter 90 123346 = 1 ∧ iter 109 1110113 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 123346 ↔ P 1110113 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 123346 ≠ iter k 1110113 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 107: u = 1 + 107*4 = 429, B = 247186, arrivals 61/164. -/
theorem cell1_arrivals :
    iter 61 247186 = 1 ∧ iter 164 2224673 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 247186 ↔ P 2224673 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 247186 ≠ iter k 2224673 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 107: u = 7 + 107*8 = 863, B = 497170, arrivals 81/111. -/
theorem cell2_arrivals :
    iter 81 497170 = 1 ∧ iter 111 4474529 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 497170 ↔ P 4474529 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 110, value 2. -/
theorem cell2_meet : iter 110 497170 = iter 110 4474529 := by
  decide +kernel
/-- Cell 3 at j = 107: u = 11 + 107*16 = 1723, B = 992530, arrivals 120/128. -/
theorem cell3_arrivals :
    iter 120 992530 = 1 ∧ iter 128 8932769 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 992530 ↔ P 8932769 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 127, value 2. -/
theorem cell3_meet : iter 127 992530 = iter 127 8932769 := by
  decide +kernel
/-- Cell 4 at j = 107: u = 19 + 107*32 = 3443, B = 1983250, arrivals 94/129. -/
theorem cell4_arrivals :
    iter 94 1983250 = 1 ∧ iter 129 17849249 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1983250 ↔ P 17849249 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 1983250 ≠ iter k 17849249 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 107: u = 3 + 107*64 = 6851, B = 3946258, arrivals 198/187. -/
theorem cell5_arrivals :
    iter 198 3946258 = 1 ∧ iter 187 35516321 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3946258 ↔ P 35516321 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 3946258 ≠ iter k 35516321 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 107: u = 99 + 107*128 = 13795, B = 7946002, arrivals 123/123. -/
theorem cell6_arrivals :
    iter 123 7946002 = 1 ∧ iter 123 71514017 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7946002 ↔ P 71514017 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 37, value 604766. -/
theorem cell6_meet : iter 37 7946002 = iter 37 71514017 := by
  decide +kernel
/-- Cell 7 at j = 107: u = 35 + 107*256 = 27427, B = 15798034, arrivals 189/189. -/
theorem cell7_arrivals :
    iter 189 15798034 = 1 ∧ iter 189 142182305 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15798034 ↔ P 142182305 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 20, value 8006789. -/
theorem cell7_meet : iter 20 15798034 = iter 20 142182305 := by
  decide +kernel
/-- Cell 8 at j = 107: u = 419 + 107*512 = 55203, B = 31797010, arrivals 152/152. -/
theorem cell8_arrivals :
    iter 152 31797010 = 1 ∧ iter 152 286173089 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31797010 ↔ P 286173089 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 44, value 510482. -/
theorem cell8_meet : iter 44 31797010 = iter 44 286173089 := by
  decide +kernel
/-- Cell 9 at j = 107: u = 675 + 107*1024 = 110243, B = 63500050, arrivals 99/134. -/
theorem cell9_arrivals :
    iter 99 63500050 = 1 ∧ iter 134 571500449 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 63500050 ↔ P 571500449 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 63500050 ≠ iter k 571500449 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 107: u = 163 + 107*2048 = 219299, B = 126316306, arrivals 119/89. -/
theorem cell10_arrivals :
    iter 119 126316306 = 1 ∧ iter 89 1136846753 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 126316306 ↔ P 1136846753 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 118, value 2. -/
theorem cell10_meet : iter 118 126316306 = iter 118 1136846753 := by
  decide +kernel
/-- Cell 11 at j = 107: u = 1187 + 107*4096 = 439459, B = 253128466, arrivals 136/231. -/
theorem cell11_arrivals :
    iter 136 253128466 = 1 ∧ iter 231 2278156193 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 253128466 ↔ P 2278156193 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 253128466 ≠ iter k 2278156193 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 107: u = 7331 + 107*8192 = 883875, B = 509112082, arrivals 118/148. -/
theorem cell12_arrivals :
    iter 118 509112082 = 1 ∧ iter 148 4582008737 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 509112082 ↔ P 4582008737 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 147, value 2. -/
theorem cell12_meet : iter 147 509112082 = iter 147 4582008737 := by
  decide +kernel
/-- Cell 13 at j = 107: u = 3235 + 107*16384 = 1756323, B = 1011642130, arrivals 138/138. -/
theorem cell13_arrivals :
    iter 138 1011642130 = 1 ∧ iter 138 9104779169 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1011642130 ↔ P 9104779169 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 43, value 1203050. -/
theorem cell13_meet : iter 43 1011642130 = iter 43 9104779169 := by
  decide +kernel
/-- Cell 14 at j = 107: u = 11427 + 107*32768 = 3517603, B = 2026139410, arrivals 107/139. -/
theorem cell14_arrivals :
    iter 107 2026139410 = 1 ∧ iter 139 18235254689 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2026139410 ↔ P 18235254689 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 138, value 2. -/
theorem cell14_meet : iter 138 2026139410 = iter 138 18235254689 := by
  decide +kernel
/-- Cell 16 at j = 107: u = 27811 + 107*131072 = 14052515, B = 8094248722, arrivals 109/95. -/
theorem cell16_arrivals :
    iter 109 8094248722 = 1 ∧ iter 95 72848238497 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8094248722 ↔ P 72848238497 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 108, value 2. -/
theorem cell16_meet : iter 108 8094248722 = iter 108 72848238497 := by
  decide +kernel
/-- Cell 17 at j = 107: u = 224419 + 107*262144 = 28273827, B = 16285724434, arrivals 161/210. -/
theorem cell17_arrivals :
    iter 161 16285724434 = 1 ∧ iter 210 146571519905 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16285724434 ↔ P 146571519905 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 16285724434 ≠ iter k 146571519905 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 107: u = 93347 + 107*524288 = 56192163, B = 32366685970, arrivals 111/200. -/
theorem cell18_arrivals :
    iter 111 32366685970 = 1 ∧ iter 200 291300173729 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32366685970 ↔ P 291300173729 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 32366685970 ≠ iter k 291300173729 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 107: u = 409824419 + 107*452984832 = 48879201443, B = 28154420031250, arrivals 243/243. -/
theorem cell28_arrivals :
    iter 243 28154420031250 = 1 ∧ iter 243 253389780281249 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28154420031250 ↔ P 253389780281249 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 129, value 47351. -/
theorem cell28_meet : iter 129 28154420031250 = iter 129 253389780281249 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 107: [0, 1, 4, 5, 9, 11, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 123346 ≠ iter k 1110113 ∧
    iter k 247186 ≠ iter k 2224673 ∧
    iter k 1983250 ≠ iter k 17849249 ∧
    iter k 3946258 ≠ iter k 35516321 ∧
    iter k 63500050 ≠ iter k 571500449 ∧
    iter k 253128466 ≠ iter k 2278156193 ∧
    iter k 16285724434 ≠ iter k 146571519905 ∧
    iter k 32366685970 ≠ iter k 291300173729 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell4_never_meet k, cell5_never_meet k, cell9_never_meet k, cell11_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ107
