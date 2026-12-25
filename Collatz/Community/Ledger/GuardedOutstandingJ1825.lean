set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1825.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1825, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1825 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1825.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1825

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










/-- Cell 0 at j = 1825: u = 0 + 1825*2 = 3650, B = 2102482, arrivals 72/129. -/
theorem cell0_arrivals :
    iter 72 2102482 = 1 ∧ iter 129 18922337 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2102482 ↔ P 18922337 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2102482 ≠ iter k 18922337 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1825: u = 1 + 1825*4 = 7301, B = 4205458, arrivals 111/87. -/
theorem cell1_arrivals :
    iter 111 4205458 = 1 ∧ iter 87 37849121 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4205458 ↔ P 37849121 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 110, value 2. -/
theorem cell1_meet : iter 110 4205458 = iter 110 37849121 := by
  decide +kernel
/-- Cell 2 at j = 1825: u = 7 + 1825*8 = 14607, B = 8413714, arrivals 150/88. -/
theorem cell2_arrivals :
    iter 150 8413714 = 1 ∧ iter 88 75723425 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8413714 ↔ P 75723425 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 149, value 2. -/
theorem cell2_meet : iter 149 8413714 = iter 149 75723425 := by
  decide +kernel
/-- Cell 3 at j = 1825: u = 11 + 1825*16 = 29211, B = 16825618, arrivals 121/113. -/
theorem cell3_arrivals :
    iter 121 16825618 = 1 ∧ iter 113 151430561 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16825618 ↔ P 151430561 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 120, value 2. -/
theorem cell3_meet : iter 120 16825618 = iter 120 151430561 := by
  decide +kernel
/-- Cell 4 at j = 1825: u = 19 + 1825*32 = 58419, B = 33649426, arrivals 122/160. -/
theorem cell4_arrivals :
    iter 122 33649426 = 1 ∧ iter 160 302844833 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33649426 ↔ P 302844833 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 159, value 2. -/
theorem cell4_meet : iter 159 33649426 = iter 159 302844833 := by
  decide +kernel
/-- Cell 5 at j = 1825: u = 3 + 1825*64 = 116803, B = 67278610, arrivals 69/69. -/
theorem cell5_arrivals :
    iter 69 67278610 = 1 ∧ iter 69 605507489 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 67278610 ↔ P 605507489 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 25, value 3196712. -/
theorem cell5_meet : iter 25 67278610 = iter 25 605507489 := by
  decide +kernel
/-- Cell 6 at j = 1825: u = 99 + 1825*128 = 233699, B = 134610706, arrivals 192/124. -/
theorem cell6_arrivals :
    iter 192 134610706 = 1 ∧ iter 124 1211496353 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 134610706 ↔ P 1211496353 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 191, value 2. -/
theorem cell6_meet : iter 191 134610706 = iter 191 1211496353 := by
  decide +kernel
/-- Cell 7 at j = 1825: u = 35 + 1825*256 = 467235, B = 269127442, arrivals 182/182. -/
theorem cell7_arrivals :
    iter 182 269127442 = 1 ∧ iter 182 2422146977 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 269127442 ↔ P 2422146977 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 40414700. -/
theorem cell7_meet : iter 17 269127442 = iter 17 2422146977 := by
  decide +kernel
/-- Cell 8 at j = 1825: u = 419 + 1825*512 = 934819, B = 538455826, arrivals 164/164. -/
theorem cell8_arrivals :
    iter 164 538455826 = 1 ∧ iter 164 4846102433 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 538455826 ↔ P 4846102433 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 22, value 68225267. -/
theorem cell8_meet : iter 22 538455826 = iter 22 4846102433 := by
  decide +kernel
/-- Cell 9 at j = 1825: u = 675 + 1825*1024 = 1869475, B = 1076817682, arrivals 127/127. -/
theorem cell9_arrivals :
    iter 127 1076817682 = 1 ∧ iter 127 9691359137 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1076817682 ↔ P 9691359137 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 30, value 14390012. -/
theorem cell9_meet : iter 30 1076817682 = iter 30 9691359137 := by
  decide +kernel
/-- Cell 10 at j = 1825: u = 163 + 1825*2048 = 3737763, B = 2152951570, arrivals 74/269. -/
theorem cell10_arrivals :
    iter 74 2152951570 = 1 ∧ iter 269 19376564129 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2152951570 ↔ P 19376564129 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2152951570 ≠ iter k 19376564129 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1825: u = 1187 + 1825*4096 = 7476387, B = 4306398994, arrivals 197/197. -/
theorem cell11_arrivals :
    iter 197 4306398994 = 1 ∧ iter 197 38757590945 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4306398994 ↔ P 38757590945 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 34, value 97112918. -/
theorem cell11_meet : iter 34 4306398994 = iter 34 38757590945 := by
  decide +kernel
/-- Cell 12 at j = 1825: u = 7331 + 1825*8192 = 14957731, B = 8615653138, arrivals 98/309. -/
theorem cell12_arrivals :
    iter 98 8615653138 = 1 ∧ iter 309 77540878241 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8615653138 ↔ P 77540878241 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 8615653138 ≠ iter k 77540878241 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1825: u = 3235 + 1825*16384 = 29904035, B = 17224724242, arrivals 142/131. -/
theorem cell13_arrivals :
    iter 142 17224724242 = 1 ∧ iter 131 155022518177 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17224724242 ↔ P 155022518177 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 17224724242 ≠ iter k 155022518177 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1825: u = 11427 + 1825*32768 = 59813027, B = 34452303634, arrivals 116/116. -/
theorem cell14_arrivals :
    iter 116 34452303634 = 1 ∧ iter 116 310070732705 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34452303634 ↔ P 310070732705 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 81, value 57746. -/
theorem cell14_meet : iter 81 34452303634 = iter 81 310070732705 := by
  decide +kernel
/-- Cell 16 at j = 1825: u = 27811 + 1825*131072 = 239234211, B = 137798905618, arrivals 275/164. -/
theorem cell16_arrivals :
    iter 275 137798905618 = 1 ∧ iter 164 1240190150561 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 137798905618 ↔ P 1240190150561 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 137798905618 ≠ iter k 1240190150561 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1825: u = 224419 + 1825*262144 = 478637219, B = 275695038226, arrivals 203/135. -/
theorem cell17_arrivals :
    iter 203 275695038226 = 1 ∧ iter 135 2481255344033 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 275695038226 ↔ P 2481255344033 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 202, value 2. -/
theorem cell17_meet : iter 202 275695038226 = iter 202 2481255344033 := by
  decide +kernel
/-- Cell 18 at j = 1825: u = 93347 + 1825*524288 = 956918947, B = 551185313554, arrivals 277/188. -/
theorem cell18_arrivals :
    iter 277 551185313554 = 1 ∧ iter 188 4960667821985 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 551185313554 ↔ P 4960667821985 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 551185313554 ≠ iter k 4960667821985 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1825: u = 409824419 + 1825*452984832 = 827107142819, B = 476413714263826, arrivals 190/339. -/
theorem cell28_arrivals :
    iter 190 476413714263826 = 1 ∧ iter 339 4287723428374433 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 476413714263826 ↔ P 4287723428374433 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 476413714263826 ≠ iter k 4287723428374433 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 1825: [0, 10, 12, 13, 16, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2102482 ≠ iter k 18922337 ∧
    iter k 2152951570 ≠ iter k 19376564129 ∧
    iter k 8615653138 ≠ iter k 77540878241 ∧
    iter k 17224724242 ≠ iter k 155022518177 ∧
    iter k 137798905618 ≠ iter k 1240190150561 ∧
    iter k 551185313554 ≠ iter k 4960667821985 ∧
    iter k 476413714263826 ≠ iter k 4287723428374433 :=
  ⟨cell0_never_meet k, cell10_never_meet k, cell12_never_meet k, cell13_never_meet k, cell16_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1825
