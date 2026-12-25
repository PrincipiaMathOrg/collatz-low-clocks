set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2575.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2575, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2575 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2575.  For the 12 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2575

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










/-- Cell 0 at j = 2575: u = 0 + 2575*2 = 5150, B = 2966482, arrivals 93/82. -/
theorem cell0_arrivals :
    iter 93 2966482 = 1 ∧ iter 82 26698337 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2966482 ↔ P 26698337 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2966482 ≠ iter k 26698337 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2575: u = 1 + 2575*4 = 10301, B = 5933458, arrivals 140/113. -/
theorem cell1_arrivals :
    iter 140 5933458 = 1 ∧ iter 113 53401121 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5933458 ↔ P 53401121 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 5933458 ≠ iter k 53401121 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2575: u = 7 + 2575*8 = 20607, B = 11869714, arrivals 141/98. -/
theorem cell2_arrivals :
    iter 141 11869714 = 1 ∧ iter 98 106827425 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11869714 ↔ P 106827425 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 11869714 ≠ iter k 106827425 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2575: u = 11 + 2575*16 = 41211, B = 23737618, arrivals 142/85. -/
theorem cell3_arrivals :
    iter 142 23737618 = 1 ∧ iter 85 213638561 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23737618 ↔ P 213638561 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 23737618 ≠ iter k 213638561 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2575: u = 19 + 2575*32 = 82419, B = 47473426, arrivals 67/208. -/
theorem cell4_arrivals :
    iter 67 47473426 = 1 ∧ iter 208 427260833 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 47473426 ↔ P 427260833 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 47473426 ≠ iter k 427260833 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2575: u = 3 + 2575*64 = 164803, B = 94926610, arrivals 117/133. -/
theorem cell5_arrivals :
    iter 117 94926610 = 1 ∧ iter 133 854339489 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 94926610 ↔ P 854339489 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 132, value 2. -/
theorem cell5_meet : iter 132 94926610 = iter 132 854339489 := by
  decide +kernel
/-- Cell 6 at j = 2575: u = 99 + 2575*128 = 329699, B = 189906706, arrivals 202/134. -/
theorem cell6_arrivals :
    iter 202 189906706 = 1 ∧ iter 134 1709160353 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 189906706 ↔ P 1709160353 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 201, value 2. -/
theorem cell6_meet : iter 201 189906706 = iter 201 1709160353 := by
  decide +kernel
/-- Cell 7 at j = 2575: u = 35 + 2575*256 = 659235, B = 379719442, arrivals 89/89. -/
theorem cell7_arrivals :
    iter 89 379719442 = 1 ∧ iter 89 3417474977 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 379719442 ↔ P 3417474977 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 85533347. -/
theorem cell7_meet : iter 18 379719442 = iter 18 3417474977 := by
  decide +kernel
/-- Cell 8 at j = 2575: u = 419 + 2575*512 = 1318819, B = 759639826, arrivals 120/147. -/
theorem cell8_arrivals :
    iter 120 759639826 = 1 ∧ iter 147 6836758433 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 759639826 ↔ P 6836758433 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 759639826 ≠ iter k 6836758433 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2575: u = 675 + 2575*1024 = 2637475, B = 1519185682, arrivals 105/121. -/
theorem cell9_arrivals :
    iter 105 1519185682 = 1 ∧ iter 121 13672671137 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1519185682 ↔ P 13672671137 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 120, value 2. -/
theorem cell9_meet : iter 120 1519185682 = iter 120 13672671137 := by
  decide +kernel
/-- Cell 10 at j = 2575: u = 163 + 2575*2048 = 5273763, B = 3037687570, arrivals 138/279. -/
theorem cell10_arrivals :
    iter 138 3037687570 = 1 ∧ iter 279 27339188129 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3037687570 ↔ P 27339188129 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3037687570 ≠ iter k 27339188129 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2575: u = 1187 + 2575*4096 = 10548387, B = 6075870994, arrivals 280/139. -/
theorem cell11_arrivals :
    iter 280 6075870994 = 1 ∧ iter 139 54682838945 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6075870994 ↔ P 54682838945 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 6075870994 ≠ iter k 54682838945 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2575: u = 7331 + 2575*8192 = 21101731, B = 12154597138, arrivals 140/108. -/
theorem cell12_arrivals :
    iter 140 12154597138 = 1 ∧ iter 108 109391374241 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12154597138 ↔ P 109391374241 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 139, value 2. -/
theorem cell12_meet : iter 139 12154597138 = iter 139 109391374241 := by
  decide +kernel
/-- Cell 13 at j = 2575: u = 3235 + 2575*16384 = 42192035, B = 24302612242, arrivals 374/141. -/
theorem cell13_arrivals :
    iter 374 24302612242 = 1 ∧ iter 141 218723510177 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24302612242 ↔ P 218723510177 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 24302612242 ≠ iter k 218723510177 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2575: u = 11427 + 2575*32768 = 84389027, B = 48608079634, arrivals 226/237. -/
theorem cell14_arrivals :
    iter 226 48608079634 = 1 ∧ iter 237 437472716705 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 48608079634 ↔ P 437472716705 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 48608079634 ≠ iter k 437472716705 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2575: u = 27811 + 2575*131072 = 337538211, B = 194422009618, arrivals 201/209. -/
theorem cell16_arrivals :
    iter 201 194422009618 = 1 ∧ iter 209 1749798086561 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 194422009618 ↔ P 1749798086561 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 208, value 2. -/
theorem cell16_meet : iter 208 194422009618 = iter 208 1749798086561 := by
  decide +kernel
/-- Cell 17 at j = 2575: u = 224419 + 2575*262144 = 675245219, B = 388941246226, arrivals 145/305. -/
theorem cell17_arrivals :
    iter 145 388941246226 = 1 ∧ iter 305 3500471216033 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 388941246226 ↔ P 3500471216033 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 304, value 2. -/
theorem cell17_meet : iter 304 388941246226 = iter 304 3500471216033 := by
  decide +kernel
/-- Cell 18 at j = 2575: u = 93347 + 2575*524288 = 1350134947, B = 777677729554, arrivals 114/203. -/
theorem cell18_arrivals :
    iter 114 777677729554 = 1 ∧ iter 203 6999099565985 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 777677729554 ↔ P 6999099565985 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 777677729554 ≠ iter k 6999099565985 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2575: u = 409824419 + 2575*452984832 = 1166845766819, B = 672103161687826, arrivals 216/219. -/
theorem cell28_arrivals :
    iter 216 672103161687826 = 1 ∧ iter 219 6048928455190433 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 672103161687826 ↔ P 6048928455190433 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 672103161687826 ≠ iter k 6048928455190433 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 12 opposite-parity cells at j = 2575: [0, 1, 2, 3, 4, 8, 10, 11, 13, 14, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2966482 ≠ iter k 26698337 ∧
    iter k 5933458 ≠ iter k 53401121 ∧
    iter k 11869714 ≠ iter k 106827425 ∧
    iter k 23737618 ≠ iter k 213638561 ∧
    iter k 47473426 ≠ iter k 427260833 ∧
    iter k 759639826 ≠ iter k 6836758433 ∧
    iter k 3037687570 ≠ iter k 27339188129 ∧
    iter k 6075870994 ≠ iter k 54682838945 ∧
    iter k 24302612242 ≠ iter k 218723510177 ∧
    iter k 48608079634 ≠ iter k 437472716705 ∧
    iter k 777677729554 ≠ iter k 6999099565985 ∧
    iter k 672103161687826 ≠ iter k 6048928455190433 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell8_never_meet k, cell10_never_meet k, cell11_never_meet k, cell13_never_meet k, cell14_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2575
