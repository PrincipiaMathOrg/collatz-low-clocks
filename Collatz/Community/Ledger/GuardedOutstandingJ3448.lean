set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3448.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3448, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3448 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3448.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3448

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










/-- Cell 0 at j = 3448: u = 0 + 3448*2 = 6896, B = 3972178, arrivals 84/141. -/
theorem cell0_arrivals :
    iter 84 3972178 = 1 ∧ iter 141 35749601 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3972178 ↔ P 35749601 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3972178 ≠ iter k 35749601 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3448: u = 1 + 3448*4 = 13793, B = 7944850, arrivals 161/66. -/
theorem cell1_arrivals :
    iter 161 7944850 = 1 ∧ iter 66 71503649 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7944850 ↔ P 71503649 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 7944850 ≠ iter k 71503649 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3448: u = 7 + 3448*8 = 27591, B = 15892498, arrivals 89/246. -/
theorem cell2_arrivals :
    iter 89 15892498 = 1 ∧ iter 246 143032481 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15892498 ↔ P 143032481 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 15892498 ≠ iter k 143032481 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3448: u = 11 + 3448*16 = 55179, B = 31783186, arrivals 171/90. -/
theorem cell3_arrivals :
    iter 171 31783186 = 1 ∧ iter 90 286048673 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31783186 ↔ P 286048673 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 31783186 ≠ iter k 286048673 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3448: u = 19 + 3448*32 = 110355, B = 63564562, arrivals 164/88. -/
theorem cell4_arrivals :
    iter 164 63564562 = 1 ∧ iter 88 572081057 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 63564562 ↔ P 572081057 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 163, value 2. -/
theorem cell4_meet : iter 163 63564562 = iter 163 572081057 := by
  decide +kernel
/-- Cell 5 at j = 3448: u = 3 + 3448*64 = 220675, B = 127108882, arrivals 89/146. -/
theorem cell5_arrivals :
    iter 89 127108882 = 1 ∧ iter 146 1143979937 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 127108882 ↔ P 1143979937 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 127108882 ≠ iter k 1143979937 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3448: u = 99 + 3448*128 = 441443, B = 254271250, arrivals 128/174. -/
theorem cell6_arrivals :
    iter 128 254271250 = 1 ∧ iter 174 2288441249 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 254271250 ↔ P 2288441249 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 173, value 2. -/
theorem cell6_meet : iter 173 254271250 = iter 173 2288441249 := by
  decide +kernel
/-- Cell 7 at j = 3448: u = 35 + 3448*256 = 882723, B = 508448530, arrivals 167/167. -/
theorem cell7_arrivals :
    iter 167 508448530 = 1 ∧ iter 167 4576036769 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 508448530 ↔ P 4576036769 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 50902265. -/
theorem cell7_meet : iter 16 508448530 = iter 16 4576036769 := by
  decide +kernel
/-- Cell 8 at j = 3448: u = 419 + 3448*512 = 1765795, B = 1017098002, arrivals 95/95. -/
theorem cell8_arrivals :
    iter 95 1017098002 = 1 ∧ iter 95 9153882017 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1017098002 ↔ P 9153882017 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 76368485. -/
theorem cell8_meet : iter 18 1017098002 = iter 18 9153882017 := by
  decide +kernel
/-- Cell 9 at j = 3448: u = 675 + 3448*1024 = 3531427, B = 2034102034, arrivals 96/150. -/
theorem cell9_arrivals :
    iter 96 2034102034 = 1 ∧ iter 150 18306918305 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2034102034 ↔ P 18306918305 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 149, value 2. -/
theorem cell9_meet : iter 149 2034102034 = iter 149 18306918305 := by
  decide +kernel
/-- Cell 10 at j = 3448: u = 163 + 3448*2048 = 7061667, B = 4067520274, arrivals 94/208. -/
theorem cell10_arrivals :
    iter 94 4067520274 = 1 ∧ iter 208 36607682465 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4067520274 ↔ P 36607682465 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 207, value 2. -/
theorem cell10_meet : iter 207 4067520274 = iter 207 36607682465 := by
  decide +kernel
/-- Cell 11 at j = 3448: u = 1187 + 3448*4096 = 14124195, B = 8135536402, arrivals 125/125. -/
theorem cell11_arrivals :
    iter 125 8135536402 = 1 ∧ iter 125 73219827617 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8135536402 ↔ P 73219827617 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 58, value 5811446. -/
theorem cell11_meet : iter 58 8135536402 = iter 58 73219827617 := by
  decide +kernel
/-- Cell 12 at j = 3448: u = 7331 + 3448*8192 = 28253347, B = 16273927954, arrivals 161/153. -/
theorem cell12_arrivals :
    iter 161 16273927954 = 1 ∧ iter 153 146465351585 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16273927954 ↔ P 146465351585 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 160, value 2. -/
theorem cell12_meet : iter 160 16273927954 = iter 160 146465351585 := by
  decide +kernel
/-- Cell 13 at j = 3448: u = 3235 + 3448*16384 = 56495267, B = 32541273874, arrivals 127/238. -/
theorem cell13_arrivals :
    iter 127 32541273874 = 1 ∧ iter 238 292871464865 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32541273874 ↔ P 292871464865 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 32541273874 ≠ iter k 292871464865 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3448: u = 11427 + 3448*32768 = 112995491, B = 65085402898, arrivals 128/174. -/
theorem cell14_arrivals :
    iter 128 65085402898 = 1 ∧ iter 174 585768626081 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 65085402898 ↔ P 585768626081 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 173, value 2. -/
theorem cell14_meet : iter 173 65085402898 = iter 173 585768626081 := by
  decide +kernel
/-- Cell 16 at j = 3448: u = 27811 + 3448*131072 = 451964067, B = 260331302674, arrivals 157/157. -/
theorem cell16_arrivals :
    iter 157 260331302674 = 1 ∧ iter 157 2342981724065 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 260331302674 ↔ P 2342981724065 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 48, value 29023796. -/
theorem cell16_meet : iter 48 260331302674 = iter 48 2342981724065 := by
  decide +kernel
/-- Cell 17 at j = 3448: u = 224419 + 3448*262144 = 904096931, B = 520759832338, arrivals 139/166. -/
theorem cell17_arrivals :
    iter 139 520759832338 = 1 ∧ iter 166 4686838491041 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 520759832338 ↔ P 4686838491041 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 520759832338 ≠ iter k 4686838491041 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3448: u = 93347 + 3448*524288 = 1807838371, B = 1041314901778, arrivals 178/148. -/
theorem cell18_arrivals :
    iter 178 1041314901778 = 1 ∧ iter 148 9371834116001 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1041314901778 ↔ P 9371834116001 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 177, value 2. -/
theorem cell18_meet : iter 177 1041314901778 = iter 177 9371834116001 := by
  decide +kernel
/-- Cell 28 at j = 3448: u = 409824419 + 3448*452984832 = 1562301525155, B = 899885678489362, arrivals 332/210. -/
theorem cell28_arrivals :
    iter 332 899885678489362 = 1 ∧ iter 210 8098971106404257 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 899885678489362 ↔ P 8098971106404257 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 331, value 2. -/
theorem cell28_meet : iter 331 899885678489362 = iter 331 8098971106404257 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 3448: [0, 1, 2, 3, 5, 13, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3972178 ≠ iter k 35749601 ∧
    iter k 7944850 ≠ iter k 71503649 ∧
    iter k 15892498 ≠ iter k 143032481 ∧
    iter k 31783186 ≠ iter k 286048673 ∧
    iter k 127108882 ≠ iter k 1143979937 ∧
    iter k 32541273874 ≠ iter k 292871464865 ∧
    iter k 520759832338 ≠ iter k 4686838491041 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell5_never_meet k, cell13_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ3448
