set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1954.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1954, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1954 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1954.  For the 3 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1954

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










/-- Cell 0 at j = 1954: u = 0 + 1954*2 = 3908, B = 2251090, arrivals 137/75. -/
theorem cell0_arrivals :
    iter 137 2251090 = 1 ∧ iter 75 20259809 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2251090 ↔ P 20259809 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 136, value 2. -/
theorem cell0_meet : iter 136 2251090 = iter 136 20259809 := by
  decide +kernel
/-- Cell 1 at j = 1954: u = 1 + 1954*4 = 7817, B = 4502674, arrivals 108/108. -/
theorem cell1_arrivals :
    iter 108 4502674 = 1 ∧ iter 108 40524065 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4502674 ↔ P 40524065 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 20, value 84521. -/
theorem cell1_meet : iter 20 4502674 = iter 20 40524065 := by
  decide +kernel
/-- Cell 2 at j = 1954: u = 7 + 1954*8 = 15639, B = 9008146, arrivals 63/66. -/
theorem cell2_arrivals :
    iter 63 9008146 = 1 ∧ iter 66 81073313 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9008146 ↔ P 81073313 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 9008146 ≠ iter k 81073313 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1954: u = 11 + 1954*16 = 31275, B = 18014482, arrivals 132/186. -/
theorem cell3_arrivals :
    iter 132 18014482 = 1 ∧ iter 186 162130337 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18014482 ↔ P 162130337 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 185, value 2. -/
theorem cell3_meet : iter 185 18014482 = iter 185 162130337 := by
  decide +kernel
/-- Cell 4 at j = 1954: u = 19 + 1954*32 = 62547, B = 36027154, arrivals 65/133. -/
theorem cell4_arrivals :
    iter 65 36027154 = 1 ∧ iter 133 324244385 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36027154 ↔ P 324244385 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 132, value 2. -/
theorem cell4_meet : iter 132 36027154 = iter 132 324244385 := by
  decide +kernel
/-- Cell 5 at j = 1954: u = 3 + 1954*64 = 125059, B = 72034066, arrivals 134/142. -/
theorem cell5_arrivals :
    iter 134 72034066 = 1 ∧ iter 142 648306593 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 72034066 ↔ P 648306593 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 141, value 2. -/
theorem cell5_meet : iter 141 72034066 = iter 141 648306593 := by
  decide +kernel
/-- Cell 6 at j = 1954: u = 99 + 1954*128 = 250211, B = 144121618, arrivals 170/170. -/
theorem cell6_arrivals :
    iter 170 144121618 = 1 ∧ iter 170 1297094561 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 144121618 ↔ P 1297094561 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 81, value 19568. -/
theorem cell6_meet : iter 81 144121618 = iter 81 1297094561 := by
  decide +kernel
/-- Cell 7 at j = 1954: u = 35 + 1954*256 = 500259, B = 288149266, arrivals 136/198. -/
theorem cell7_arrivals :
    iter 136 288149266 = 1 ∧ iter 198 2593343393 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 288149266 ↔ P 2593343393 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 197, value 2. -/
theorem cell7_meet : iter 197 288149266 = iter 197 2593343393 := by
  decide +kernel
/-- Cell 8 at j = 1954: u = 419 + 1954*512 = 1000867, B = 576499474, arrivals 99/199. -/
theorem cell8_arrivals :
    iter 99 576499474 = 1 ∧ iter 199 5188495265 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 576499474 ↔ P 5188495265 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 198, value 2. -/
theorem cell8_meet : iter 198 576499474 = iter 198 5188495265 := by
  decide +kernel
/-- Cell 9 at j = 1954: u = 675 + 1954*1024 = 2001571, B = 1152904978, arrivals 138/211. -/
theorem cell9_arrivals :
    iter 138 1152904978 = 1 ∧ iter 211 10376144801 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1152904978 ↔ P 10376144801 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1152904978 ≠ iter k 10376144801 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1954: u = 163 + 1954*2048 = 4001955, B = 2305126162, arrivals 85/139. -/
theorem cell10_arrivals :
    iter 85 2305126162 = 1 ∧ iter 139 20746135457 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2305126162 ↔ P 20746135457 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 138, value 2. -/
theorem cell10_meet : iter 138 2305126162 = iter 138 20746135457 := by
  decide +kernel
/-- Cell 11 at j = 1954: u = 1187 + 1954*4096 = 8004771, B = 4610748178, arrivals 118/118. -/
theorem cell11_arrivals :
    iter 118 4610748178 = 1 ∧ iter 118 41496733601 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4610748178 ↔ P 41496733601 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 32, value 15403889. -/
theorem cell11_meet : iter 32 4610748178 = iter 32 41496733601 := by
  decide +kernel
/-- Cell 12 at j = 1954: u = 7331 + 1954*8192 = 16014499, B = 9224351506, arrivals 138/214. -/
theorem cell12_arrivals :
    iter 138 9224351506 = 1 ∧ iter 214 83019163553 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9224351506 ↔ P 83019163553 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 213, value 2. -/
theorem cell12_meet : iter 213 9224351506 = iter 213 83019163553 := by
  decide +kernel
/-- Cell 13 at j = 1954: u = 3235 + 1954*16384 = 32017571, B = 18442120978, arrivals 204/204. -/
theorem cell13_arrivals :
    iter 204 18442120978 = 1 ∧ iter 204 165979088801 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18442120978 ↔ P 165979088801 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 35, value 69314222. -/
theorem cell13_meet : iter 35 18442120978 = iter 35 165979088801 := by
  decide +kernel
/-- Cell 14 at j = 1954: u = 11427 + 1954*32768 = 64040099, B = 36887097106, arrivals 121/205. -/
theorem cell14_arrivals :
    iter 121 36887097106 = 1 ∧ iter 205 331983873953 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36887097106 ↔ P 331983873953 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 204, value 2. -/
theorem cell14_meet : iter 204 36887097106 = iter 204 331983873953 := by
  decide +kernel
/-- Cell 16 at j = 1954: u = 27811 + 1954*131072 = 256142499, B = 147538079506, arrivals 145/145. -/
theorem cell16_arrivals :
    iter 145 147538079506 = 1 ∧ iter 145 1327842715553 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 147538079506 ↔ P 1327842715553 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 34, value 1109035901. -/
theorem cell16_meet : iter 34 147538079506 = iter 34 1327842715553 := by
  decide +kernel
/-- Cell 17 at j = 1954: u = 224419 + 1954*262144 = 512453795, B = 295173386002, arrivals 108/208. -/
theorem cell17_arrivals :
    iter 108 295173386002 = 1 ∧ iter 208 2656560474017 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 295173386002 ↔ P 2656560474017 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 207, value 2. -/
theorem cell17_meet : iter 207 295173386002 = iter 207 2656560474017 := by
  decide +kernel
/-- Cell 18 at j = 1954: u = 93347 + 1954*524288 = 1024552099, B = 590142009106, arrivals 155/147. -/
theorem cell18_arrivals :
    iter 155 590142009106 = 1 ∧ iter 147 5311278081953 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 590142009106 ↔ P 5311278081953 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 154, value 2. -/
theorem cell18_meet : iter 154 590142009106 = iter 154 5311278081953 := by
  decide +kernel
/-- Cell 28 at j = 1954: u = 409824419 + 1954*452984832 = 885542186147, B = 510072299220754, arrivals 225/252. -/
theorem cell28_arrivals :
    iter 225 510072299220754 = 1 ∧ iter 252 4590650692986785 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 510072299220754 ↔ P 4590650692986785 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 510072299220754 ≠ iter k 4590650692986785 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 3 opposite-parity cells at j = 1954: [2, 9, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 9008146 ≠ iter k 81073313 ∧
    iter k 1152904978 ≠ iter k 10376144801 ∧
    iter k 510072299220754 ≠ iter k 4590650692986785 :=
  ⟨cell2_never_meet k, cell9_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1954
