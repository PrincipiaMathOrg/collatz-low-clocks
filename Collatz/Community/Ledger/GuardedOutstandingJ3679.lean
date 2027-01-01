set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3679.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3679, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3679 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3679.  For the 14 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3679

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










/-- Cell 0 at j = 3679: u = 0 + 3679*2 = 7358, B = 4238290, arrivals 103/100. -/
theorem cell0_arrivals :
    iter 103 4238290 = 1 ∧ iter 100 38144609 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4238290 ↔ P 38144609 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4238290 ≠ iter k 38144609 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3679: u = 1 + 3679*4 = 14717, B = 8477074, arrivals 74/101. -/
theorem cell1_arrivals :
    iter 74 8477074 = 1 ∧ iter 101 76293665 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8477074 ↔ P 76293665 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 8477074 ≠ iter k 76293665 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3679: u = 7 + 3679*8 = 29439, B = 16956946, arrivals 102/75. -/
theorem cell2_arrivals :
    iter 102 16956946 = 1 ∧ iter 75 152612513 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16956946 ↔ P 152612513 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 16956946 ≠ iter k 152612513 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3679: u = 11 + 3679*16 = 58875, B = 33912082, arrivals 106/179. -/
theorem cell3_arrivals :
    iter 106 33912082 = 1 ∧ iter 179 305208737 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33912082 ↔ P 305208737 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 33912082 ≠ iter k 305208737 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3679: u = 19 + 3679*32 = 117747, B = 67822354, arrivals 188/123. -/
theorem cell4_arrivals :
    iter 188 67822354 = 1 ∧ iter 123 610401185 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 67822354 ↔ P 610401185 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 67822354 ≠ iter k 610401185 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3679: u = 3 + 3679*64 = 235459, B = 135624466, arrivals 108/105. -/
theorem cell5_arrivals :
    iter 108 135624466 = 1 ∧ iter 105 1220620193 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 135624466 ↔ P 1220620193 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 135624466 ≠ iter k 1220620193 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3679: u = 99 + 3679*128 = 471011, B = 271302418, arrivals 128/106. -/
theorem cell6_arrivals :
    iter 128 271302418 = 1 ∧ iter 106 2441721761 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 271302418 ↔ P 2441721761 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 127, value 2. -/
theorem cell6_meet : iter 127 271302418 = iter 127 2441721761 := by
  decide +kernel
/-- Cell 7 at j = 3679: u = 35 + 3679*256 = 941859, B = 542510866, arrivals 191/191. -/
theorem cell7_arrivals :
    iter 191 542510866 = 1 ∧ iter 191 4882597793 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 542510866 ↔ P 4882597793 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 122202776. -/
theorem cell7_meet : iter 18 542510866 = iter 18 4882597793 := by
  decide +kernel
/-- Cell 8 at j = 3679: u = 419 + 3679*512 = 1884067, B = 1085222674, arrivals 165/314. -/
theorem cell8_arrivals :
    iter 165 1085222674 = 1 ∧ iter 314 9767004065 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1085222674 ↔ P 9767004065 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 1085222674 ≠ iter k 9767004065 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3679: u = 675 + 3679*1024 = 3767971, B = 2170351378, arrivals 109/250. -/
theorem cell9_arrivals :
    iter 109 2170351378 = 1 ∧ iter 250 19533162401 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2170351378 ↔ P 19533162401 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2170351378 ≠ iter k 19533162401 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3679: u = 163 + 3679*2048 = 7534755, B = 4340018962, arrivals 110/308. -/
theorem cell10_arrivals :
    iter 110 4340018962 = 1 ∧ iter 308 39060170657 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4340018962 ↔ P 39060170657 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 307, value 2. -/
theorem cell10_meet : iter 307 4340018962 = iter 307 39060170657 := by
  decide +kernel
/-- Cell 11 at j = 3679: u = 1187 + 3679*4096 = 15070371, B = 8680533778, arrivals 84/187. -/
theorem cell11_arrivals :
    iter 84 8680533778 = 1 ∧ iter 187 78124804001 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8680533778 ↔ P 78124804001 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 8680533778 ≠ iter k 78124804001 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3679: u = 7331 + 3679*8192 = 30145699, B = 17363922706, arrivals 85/134. -/
theorem cell12_arrivals :
    iter 85 17363922706 = 1 ∧ iter 134 156275304353 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17363922706 ↔ P 156275304353 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 17363922706 ≠ iter k 156275304353 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3679: u = 3235 + 3679*16384 = 60279971, B = 34721263378, arrivals 197/170. -/
theorem cell13_arrivals :
    iter 197 34721263378 = 1 ∧ iter 170 312491370401 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34721263378 ↔ P 312491370401 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 34721263378 ≠ iter k 312491370401 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3679: u = 11427 + 3679*32768 = 120564899, B = 69445381906, arrivals 247/133. -/
theorem cell14_arrivals :
    iter 247 69445381906 = 1 ∧ iter 133 625008437153 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 69445381906 ↔ P 625008437153 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 246, value 2. -/
theorem cell14_meet : iter 246 69445381906 = iter 246 625008437153 := by
  decide +kernel
/-- Cell 16 at j = 3679: u = 27811 + 3679*131072 = 482241699, B = 277771218706, arrivals 119/116. -/
theorem cell16_arrivals :
    iter 119 277771218706 = 1 ∧ iter 116 2499940968353 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 277771218706 ↔ P 2499940968353 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 277771218706 ≠ iter k 2499940968353 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3679: u = 224419 + 3679*262144 = 964652195, B = 555639664402, arrivals 201/315. -/
theorem cell17_arrivals :
    iter 201 555639664402 = 1 ∧ iter 315 5000756979617 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 555639664402 ↔ P 5000756979617 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 314, value 2. -/
theorem cell17_meet : iter 314 555639664402 = iter 314 5000756979617 := by
  decide +kernel
/-- Cell 18 at j = 3679: u = 93347 + 3679*524288 = 1928948899, B = 1111074565906, arrivals 140/175. -/
theorem cell18_arrivals :
    iter 140 1111074565906 = 1 ∧ iter 175 9999671093153 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1111074565906 ↔ P 9999671093153 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1111074565906 ≠ iter k 9999671093153 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3679: u = 409824419 + 3679*452984832 = 1666941021347, B = 960158028295954, arrivals 264/145. -/
theorem cell28_arrivals :
    iter 264 960158028295954 = 1 ∧ iter 145 8641422254663585 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 960158028295954 ↔ P 8641422254663585 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 960158028295954 ≠ iter k 8641422254663585 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 14 opposite-parity cells at j = 3679: [0, 1, 2, 3, 4, 5, 8, 9, 11, 12, 13, 16, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4238290 ≠ iter k 38144609 ∧
    iter k 8477074 ≠ iter k 76293665 ∧
    iter k 16956946 ≠ iter k 152612513 ∧
    iter k 33912082 ≠ iter k 305208737 ∧
    iter k 67822354 ≠ iter k 610401185 ∧
    iter k 135624466 ≠ iter k 1220620193 ∧
    iter k 1085222674 ≠ iter k 9767004065 ∧
    iter k 2170351378 ≠ iter k 19533162401 ∧
    iter k 8680533778 ≠ iter k 78124804001 ∧
    iter k 17363922706 ≠ iter k 156275304353 ∧
    iter k 34721263378 ≠ iter k 312491370401 ∧
    iter k 277771218706 ≠ iter k 2499940968353 ∧
    iter k 1111074565906 ≠ iter k 9999671093153 ∧
    iter k 960158028295954 ≠ iter k 8641422254663585 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell8_never_meet k, cell9_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k, cell16_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3679
