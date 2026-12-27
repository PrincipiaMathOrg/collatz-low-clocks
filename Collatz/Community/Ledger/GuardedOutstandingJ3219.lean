set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3219.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3219, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3219 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3219.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3219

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










/-- Cell 0 at j = 3219: u = 0 + 3219*2 = 6438, B = 3708370, arrivals 95/122. -/
theorem cell0_arrivals :
    iter 95 3708370 = 1 ∧ iter 122 33375329 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3708370 ↔ P 33375329 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3708370 ≠ iter k 33375329 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3219: u = 1 + 3219*4 = 12877, B = 7417234, arrivals 77/77. -/
theorem cell1_arrivals :
    iter 77 7417234 = 1 ∧ iter 77 66755105 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7417234 ↔ P 66755105 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 55, value 524. -/
theorem cell1_meet : iter 55 7417234 = iter 55 66755105 := by
  decide +kernel
/-- Cell 2 at j = 3219: u = 7 + 3219*8 = 25759, B = 14837266, arrivals 97/81. -/
theorem cell2_arrivals :
    iter 97 14837266 = 1 ∧ iter 81 133535393 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14837266 ↔ P 133535393 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 96, value 2. -/
theorem cell2_meet : iter 96 14837266 = iter 96 133535393 := by
  decide +kernel
/-- Cell 3 at j = 3219: u = 11 + 3219*16 = 51515, B = 29672722, arrivals 82/128. -/
theorem cell3_arrivals :
    iter 82 29672722 = 1 ∧ iter 128 267054497 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29672722 ↔ P 267054497 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 127, value 2. -/
theorem cell3_meet : iter 127 29672722 = iter 127 267054497 := by
  decide +kernel
/-- Cell 4 at j = 3219: u = 19 + 3219*32 = 103027, B = 59343634, arrivals 83/183. -/
theorem cell4_arrivals :
    iter 83 59343634 = 1 ∧ iter 183 534092705 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 59343634 ↔ P 534092705 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 182, value 2. -/
theorem cell4_meet : iter 182 59343634 = iter 182 534092705 := by
  decide +kernel
/-- Cell 5 at j = 3219: u = 3 + 3219*64 = 206019, B = 118667026, arrivals 84/146. -/
theorem cell5_arrivals :
    iter 84 118667026 = 1 ∧ iter 146 1068003233 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 118667026 ↔ P 1068003233 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 145, value 2. -/
theorem cell5_meet : iter 145 118667026 = iter 145 1068003233 := by
  decide +kernel
/-- Cell 6 at j = 3219: u = 99 + 3219*128 = 412131, B = 237387538, arrivals 120/166. -/
theorem cell6_arrivals :
    iter 120 237387538 = 1 ∧ iter 166 2136487841 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 237387538 ↔ P 2136487841 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 165, value 2. -/
theorem cell6_meet : iter 165 237387538 = iter 165 2136487841 := by
  decide +kernel
/-- Cell 7 at j = 3219: u = 35 + 3219*256 = 824099, B = 474681106, arrivals 205/205. -/
theorem cell7_arrivals :
    iter 205 474681106 = 1 ∧ iter 205 4272129953 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 474681106 ↔ P 4272129953 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 19, value 160385771. -/
theorem cell7_meet : iter 19 474681106 = iter 19 4272129953 := by
  decide +kernel
/-- Cell 8 at j = 3219: u = 419 + 3219*512 = 1648547, B = 949563154, arrivals 87/130. -/
theorem cell8_arrivals :
    iter 87 949563154 = 1 ∧ iter 130 8546068385 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 949563154 ↔ P 8546068385 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 949563154 ≠ iter k 8546068385 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3219: u = 675 + 3219*1024 = 3296931, B = 1899032338, arrivals 104/215. -/
theorem cell9_arrivals :
    iter 104 1899032338 = 1 ∧ iter 215 17091291041 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1899032338 ↔ P 17091291041 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1899032338 ≠ iter k 17091291041 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3219: u = 163 + 3219*2048 = 6592675, B = 3797380882, arrivals 105/189. -/
theorem cell10_arrivals :
    iter 105 3797380882 = 1 ∧ iter 189 34176427937 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3797380882 ↔ P 34176427937 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 188, value 2. -/
theorem cell10_meet : iter 188 3797380882 = iter 188 34176427937 := by
  decide +kernel
/-- Cell 11 at j = 3219: u = 1187 + 3219*4096 = 13186211, B = 7595257618, arrivals 144/106. -/
theorem cell11_arrivals :
    iter 144 7595257618 = 1 ∧ iter 106 68357318561 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7595257618 ↔ P 68357318561 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 143, value 2. -/
theorem cell11_meet : iter 143 7595257618 = iter 143 68357318561 := by
  decide +kernel
/-- Cell 12 at j = 3219: u = 7331 + 3219*8192 = 26377379, B = 15193370386, arrivals 88/153. -/
theorem cell12_arrivals :
    iter 88 15193370386 = 1 ∧ iter 153 136740333473 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15193370386 ↔ P 136740333473 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 15193370386 ≠ iter k 136740333473 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3219: u = 3235 + 3219*16384 = 52743331, B = 30380158738, arrivals 154/211. -/
theorem cell13_arrivals :
    iter 154 30380158738 = 1 ∧ iter 211 273421428641 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30380158738 ↔ P 273421428641 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 30380158738 ≠ iter k 273421428641 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3219: u = 11427 + 3219*32768 = 105491619, B = 60763172626, arrivals 90/185. -/
theorem cell14_arrivals :
    iter 90 60763172626 = 1 ∧ iter 185 546868553633 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 60763172626 ↔ P 546868553633 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 60763172626 ≠ iter k 546868553633 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3219: u = 27811 + 3219*131072 = 421948579, B = 243042381586, arrivals 214/111. -/
theorem cell16_arrivals :
    iter 214 243042381586 = 1 ∧ iter 111 2187381434273 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 243042381586 ↔ P 2187381434273 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 243042381586 ≠ iter k 2187381434273 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3219: u = 224419 + 3219*262144 = 844065955, B = 486181990162, arrivals 169/207. -/
theorem cell17_arrivals :
    iter 169 486181990162 = 1 ∧ iter 207 4375637911457 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 486181990162 ↔ P 4375637911457 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 206, value 2. -/
theorem cell17_meet : iter 206 486181990162 = iter 206 4375637911457 := by
  decide +kernel
/-- Cell 18 at j = 3219: u = 93347 + 3219*524288 = 1687776419, B = 972159217426, arrivals 151/208. -/
theorem cell18_arrivals :
    iter 151 972159217426 = 1 ∧ iter 208 8749432956833 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 972159217426 ↔ P 8749432956833 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 972159217426 ≠ iter k 8749432956833 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3219: u = 409824419 + 3219*452984832 = 1458567998627, B = 840135167209234, arrivals 202/389. -/
theorem cell28_arrivals :
    iter 202 840135167209234 = 1 ∧ iter 389 7561216504883105 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 840135167209234 ↔ P 7561216504883105 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 840135167209234 ≠ iter k 7561216504883105 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 9 opposite-parity cells at j = 3219: [0, 8, 9, 12, 13, 14, 16, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3708370 ≠ iter k 33375329 ∧
    iter k 949563154 ≠ iter k 8546068385 ∧
    iter k 1899032338 ≠ iter k 17091291041 ∧
    iter k 15193370386 ≠ iter k 136740333473 ∧
    iter k 30380158738 ≠ iter k 273421428641 ∧
    iter k 60763172626 ≠ iter k 546868553633 ∧
    iter k 243042381586 ≠ iter k 2187381434273 ∧
    iter k 972159217426 ≠ iter k 8749432956833 ∧
    iter k 840135167209234 ≠ iter k 7561216504883105 :=
  ⟨cell0_never_meet k, cell8_never_meet k, cell9_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k, cell16_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3219
