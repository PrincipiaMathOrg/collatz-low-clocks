set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3151.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3151, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3151 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3151.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3151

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










/-- Cell 0 at j = 3151: u = 0 + 3151*2 = 6302, B = 3630034, arrivals 52/52. -/
theorem cell0_arrivals :
    iter 52 3630034 = 1 ∧ iter 52 32670305 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3630034 ↔ P 32670305 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 32, value 4043. -/
theorem cell0_meet : iter 32 3630034 = iter 32 32670305 := by
  decide +kernel
/-- Cell 1 at j = 3151: u = 1 + 3151*4 = 12605, B = 7260562, arrivals 115/80. -/
theorem cell1_arrivals :
    iter 115 7260562 = 1 ∧ iter 80 65345057 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7260562 ↔ P 65345057 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 7260562 ≠ iter k 65345057 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3151: u = 7 + 3151*8 = 25215, B = 14523922, arrivals 54/100. -/
theorem cell2_arrivals :
    iter 54 14523922 = 1 ∧ iter 100 130715297 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14523922 ↔ P 130715297 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 99, value 2. -/
theorem cell2_meet : iter 99 14523922 = iter 99 130715297 := by
  decide +kernel
/-- Cell 3 at j = 3151: u = 11 + 3151*16 = 50427, B = 29046034, arrivals 55/128. -/
theorem cell3_arrivals :
    iter 55 29046034 = 1 ∧ iter 128 261414305 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29046034 ↔ P 261414305 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 29046034 ≠ iter k 261414305 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3151: u = 19 + 3151*32 = 100851, B = 58090258, arrivals 156/156. -/
theorem cell4_arrivals :
    iter 156 58090258 = 1 ∧ iter 156 522812321 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 58090258 ↔ P 522812321 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 28, value 345017. -/
theorem cell4_meet : iter 28 58090258 = iter 28 522812321 := by
  decide +kernel
/-- Cell 5 at j = 3151: u = 3 + 3151*64 = 201667, B = 116160274, arrivals 84/222. -/
theorem cell5_arrivals :
    iter 84 116160274 = 1 ∧ iter 222 1045442465 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 116160274 ↔ P 1045442465 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 221, value 2. -/
theorem cell5_meet : iter 221 116160274 = iter 221 1045442465 := by
  decide +kernel
/-- Cell 6 at j = 3151: u = 99 + 3151*128 = 403427, B = 232374034, arrivals 158/58. -/
theorem cell6_arrivals :
    iter 158 232374034 = 1 ∧ iter 58 2091366305 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 232374034 ↔ P 2091366305 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 157, value 2. -/
theorem cell6_meet : iter 157 232374034 = iter 157 2091366305 := by
  decide +kernel
/-- Cell 7 at j = 3151: u = 35 + 3151*256 = 806691, B = 464654098, arrivals 243/243. -/
theorem cell7_arrivals :
    iter 243 464654098 = 1 ∧ iter 243 4181886881 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 464654098 ↔ P 4181886881 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 104665223. -/
theorem cell7_meet : iter 18 464654098 = iter 18 4181886881 := by
  decide +kernel
/-- Cell 8 at j = 3151: u = 419 + 3151*512 = 1613731, B = 929509138, arrivals 168/179. -/
theorem cell8_arrivals :
    iter 168 929509138 = 1 ∧ iter 179 8365582241 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 929509138 ↔ P 8365582241 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 929509138 ≠ iter k 8365582241 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3151: u = 675 + 3151*1024 = 3227299, B = 1858924306, arrivals 123/123. -/
theorem cell9_arrivals :
    iter 123 1858924306 = 1 ∧ iter 123 16730318753 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1858924306 ↔ P 16730318753 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 29, value 16561109. -/
theorem cell9_meet : iter 29 1858924306 = iter 29 16730318753 := by
  decide +kernel
/-- Cell 10 at j = 3151: u = 163 + 3151*2048 = 6453411, B = 3717164818, arrivals 108/162. -/
theorem cell10_arrivals :
    iter 108 3717164818 = 1 ∧ iter 162 33454483361 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3717164818 ↔ P 33454483361 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 161, value 2. -/
theorem cell10_meet : iter 161 3717164818 = iter 161 33454483361 := by
  decide +kernel
/-- Cell 11 at j = 3151: u = 1187 + 3151*4096 = 12907683, B = 7434825490, arrivals 144/163. -/
theorem cell11_arrivals :
    iter 144 7434825490 = 1 ∧ iter 163 66913429409 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7434825490 ↔ P 66913429409 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 7434825490 ≠ iter k 66913429409 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3151: u = 7331 + 3151*8192 = 25820323, B = 14872506130, arrivals 64/145. -/
theorem cell12_arrivals :
    iter 64 14872506130 = 1 ∧ iter 145 133852555169 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14872506130 ↔ P 133852555169 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 14872506130 ≠ iter k 133852555169 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3151: u = 3235 + 3151*16384 = 51629219, B = 29738430226, arrivals 249/92. -/
theorem cell13_arrivals :
    iter 249 29738430226 = 1 ∧ iter 92 267645872033 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29738430226 ↔ P 267645872033 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 29738430226 ≠ iter k 267645872033 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3151: u = 11427 + 3151*32768 = 103263395, B = 59479715602, arrivals 250/315. -/
theorem cell14_arrivals :
    iter 250 59479715602 = 1 ∧ iter 315 535317440417 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 59479715602 ↔ P 535317440417 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 59479715602 ≠ iter k 535317440417 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3151: u = 27811 + 3151*131072 = 413035683, B = 237908553490, arrivals 149/130. -/
theorem cell16_arrivals :
    iter 149 237908553490 = 1 ∧ iter 130 2141176981409 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 237908553490 ↔ P 2141176981409 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 237908553490 ≠ iter k 2141176981409 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3151: u = 224419 + 3151*262144 = 826240163, B = 475914333970, arrivals 207/188. -/
theorem cell17_arrivals :
    iter 207 475914333970 = 1 ∧ iter 188 4283229005729 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 475914333970 ↔ P 4283229005729 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 475914333970 ≠ iter k 4283229005729 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3151: u = 93347 + 3151*524288 = 1652124835, B = 951623905042, arrivals 151/235. -/
theorem cell18_arrivals :
    iter 151 951623905042 = 1 ∧ iter 235 8564615145377 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 951623905042 ↔ P 8564615145377 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 234, value 2. -/
theorem cell18_meet : iter 234 951623905042 = iter 234 8564615145377 := by
  decide +kernel
/-- Cell 28 at j = 3151: u = 409824419 + 3151*452984832 = 1427765030051, B = 822392657309458, arrivals 156/305. -/
theorem cell28_arrivals :
    iter 156 822392657309458 = 1 ∧ iter 305 7401533915785121 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 822392657309458 ↔ P 7401533915785121 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 822392657309458 ≠ iter k 7401533915785121 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 10 opposite-parity cells at j = 3151: [1, 3, 8, 11, 12, 13, 14, 16, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 7260562 ≠ iter k 65345057 ∧
    iter k 29046034 ≠ iter k 261414305 ∧
    iter k 929509138 ≠ iter k 8365582241 ∧
    iter k 7434825490 ≠ iter k 66913429409 ∧
    iter k 14872506130 ≠ iter k 133852555169 ∧
    iter k 29738430226 ≠ iter k 267645872033 ∧
    iter k 59479715602 ≠ iter k 535317440417 ∧
    iter k 237908553490 ≠ iter k 2141176981409 ∧
    iter k 475914333970 ≠ iter k 4283229005729 ∧
    iter k 822392657309458 ≠ iter k 7401533915785121 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell8_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k, cell16_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3151
