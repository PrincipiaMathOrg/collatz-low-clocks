set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 222.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 222, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 222 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 222.  For the 1 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ222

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










/-- Cell 0 at j = 222: u = 0 + 222*2 = 444, B = 255826, arrivals 145/99. -/
theorem cell0_arrivals :
    iter 145 255826 = 1 ∧ iter 99 2302433 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 255826 ↔ P 2302433 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 144, value 2. -/
theorem cell0_meet : iter 144 255826 = iter 144 2302433 := by
  decide +kernel
/-- Cell 1 at j = 222: u = 1 + 222*4 = 889, B = 512146, arrivals 70/122. -/
theorem cell1_arrivals :
    iter 70 512146 = 1 ∧ iter 122 4609313 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 512146 ↔ P 4609313 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 121, value 2. -/
theorem cell1_meet : iter 121 512146 = iter 121 4609313 := by
  decide +kernel
/-- Cell 2 at j = 222: u = 7 + 222*8 = 1783, B = 1027090, arrivals 39/139. -/
theorem cell2_arrivals :
    iter 39 1027090 = 1 ∧ iter 139 9243809 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1027090 ↔ P 9243809 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 138, value 2. -/
theorem cell2_meet : iter 138 1027090 = iter 138 9243809 := by
  decide +kernel
/-- Cell 3 at j = 222: u = 11 + 222*16 = 3563, B = 2052370, arrivals 129/129. -/
theorem cell3_arrivals :
    iter 129 2052370 = 1 ∧ iter 129 18471329 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2052370 ↔ P 18471329 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 25, value 292553. -/
theorem cell3_meet : iter 25 2052370 = iter 25 18471329 := by
  decide +kernel
/-- Cell 4 at j = 222: u = 19 + 222*32 = 7123, B = 4102930, arrivals 57/57. -/
theorem cell4_arrivals :
    iter 57 4102930 = 1 ∧ iter 57 36926369 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4102930 ↔ P 36926369 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 26, value 32492. -/
theorem cell4_meet : iter 26 4102930 = iter 26 36926369 := by
  decide +kernel
/-- Cell 5 at j = 222: u = 3 + 222*64 = 14211, B = 8185618, arrivals 112/112. -/
theorem cell5_arrivals :
    iter 112 8185618 = 1 ∧ iter 112 73670561 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8185618 ↔ P 73670561 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 23, value 518582. -/
theorem cell5_meet : iter 23 8185618 = iter 23 73670561 := by
  decide +kernel
/-- Cell 6 at j = 222: u = 99 + 222*128 = 28515, B = 16424722, arrivals 127/151. -/
theorem cell6_arrivals :
    iter 127 16424722 = 1 ∧ iter 151 147822497 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16424722 ↔ P 147822497 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 150, value 2. -/
theorem cell6_meet : iter 150 16424722 = iter 150 147822497 := by
  decide +kernel
/-- Cell 7 at j = 222: u = 35 + 222*256 = 56867, B = 32755474, arrivals 79/79. -/
theorem cell7_arrivals :
    iter 79 32755474 = 1 ∧ iter 79 294799265 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32755474 ↔ P 294799265 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 41, value 51941. -/
theorem cell7_meet : iter 41 32755474 = iter 41 294799265 := by
  decide +kernel
/-- Cell 8 at j = 222: u = 419 + 222*512 = 114083, B = 65711890, arrivals 80/80. -/
theorem cell8_arrivals :
    iter 80 65711890 = 1 ∧ iter 80 591407009 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 65711890 ↔ P 591407009 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 7400936. -/
theorem cell8_meet : iter 19 65711890 = iter 19 591407009 := by
  decide +kernel
/-- Cell 9 at j = 222: u = 675 + 222*1024 = 228003, B = 131329810, arrivals 162/184. -/
theorem cell9_arrivals :
    iter 162 131329810 = 1 ∧ iter 184 1181968289 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 131329810 ↔ P 1181968289 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 183, value 2. -/
theorem cell9_meet : iter 183 131329810 = iter 183 1181968289 := by
  decide +kernel
/-- Cell 10 at j = 222: u = 163 + 222*2048 = 454819, B = 261975826, arrivals 201/117. -/
theorem cell10_arrivals :
    iter 201 261975826 = 1 ∧ iter 117 2357782433 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 261975826 ↔ P 2357782433 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 200, value 2. -/
theorem cell10_meet : iter 200 261975826 = iter 200 2357782433 := by
  decide +kernel
/-- Cell 11 at j = 222: u = 1187 + 222*4096 = 910499, B = 524447506, arrivals 137/137. -/
theorem cell11_arrivals :
    iter 137 524447506 = 1 ∧ iter 137 4720027553 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 524447506 ↔ P 4720027553 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 34, value 1314083. -/
theorem cell11_meet : iter 34 524447506 = iter 34 4720027553 := by
  decide +kernel
/-- Cell 12 at j = 222: u = 7331 + 222*8192 = 1825955, B = 1051750162, arrivals 133/157. -/
theorem cell12_arrivals :
    iter 133 1051750162 = 1 ∧ iter 157 9465751457 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1051750162 ↔ P 9465751457 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 156, value 2. -/
theorem cell12_meet : iter 156 1051750162 = iter 156 9465751457 := by
  decide +kernel
/-- Cell 13 at j = 222: u = 3235 + 222*16384 = 3640483, B = 2096918290, arrivals 112/218. -/
theorem cell13_arrivals :
    iter 112 2096918290 = 1 ∧ iter 218 18872264609 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2096918290 ↔ P 18872264609 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 217, value 2. -/
theorem cell13_meet : iter 217 2096918290 = iter 217 18872264609 := by
  decide +kernel
/-- Cell 14 at j = 222: u = 11427 + 222*32768 = 7285923, B = 4196691730, arrivals 178/132. -/
theorem cell14_arrivals :
    iter 178 4196691730 = 1 ∧ iter 132 37770225569 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4196691730 ↔ P 37770225569 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 177, value 2. -/
theorem cell14_meet : iter 177 4196691730 = iter 177 37770225569 := by
  decide +kernel
/-- Cell 16 at j = 222: u = 27811 + 222*131072 = 29125795, B = 16776458002, arrivals 115/207. -/
theorem cell16_arrivals :
    iter 115 16776458002 = 1 ∧ iter 207 150988122017 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16776458002 ↔ P 150988122017 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 206, value 2. -/
theorem cell16_meet : iter 206 16776458002 = iter 206 150988122017 := by
  decide +kernel
/-- Cell 17 at j = 222: u = 224419 + 222*262144 = 58420387, B = 33650142994, arrivals 105/138. -/
theorem cell17_arrivals :
    iter 105 33650142994 = 1 ∧ iter 138 302851286945 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33650142994 ↔ P 302851286945 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 33650142994 ≠ iter k 302851286945 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 222: u = 93347 + 222*524288 = 116485283, B = 67095523090, arrivals 190/174. -/
theorem cell18_arrivals :
    iter 190 67095523090 = 1 ∧ iter 174 603859707809 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 67095523090 ↔ P 603859707809 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 189, value 2. -/
theorem cell18_meet : iter 189 67095523090 = iter 189 603859707809 := by
  decide +kernel
/-- Cell 28 at j = 222: u = 409824419 + 222*452984832 = 100972457123, B = 58160135302930, arrivals 144/252. -/
theorem cell28_arrivals :
    iter 144 58160135302930 = 1 ∧ iter 252 523441217726369 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 58160135302930 ↔ P 523441217726369 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 251, value 2. -/
theorem cell28_meet : iter 251 58160135302930 = iter 251 523441217726369 := by
  decide +kernel
/-- The 1 opposite-parity cells at j = 222: [17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 33650142994 ≠ iter k 302851286945 :=
  cell17_never_meet k

end GuardedOutstandingJ222
