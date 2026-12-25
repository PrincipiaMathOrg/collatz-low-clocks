set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2047.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2047, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2047 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2047.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2047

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










/-- Cell 0 at j = 2047: u = 0 + 2047*2 = 4094, B = 2358226, arrivals 53/191. -/
theorem cell0_arrivals :
    iter 53 2358226 = 1 ∧ iter 191 21224033 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2358226 ↔ P 21224033 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 190, value 2. -/
theorem cell0_meet : iter 190 2358226 = iter 190 21224033 := by
  decide +kernel
/-- Cell 1 at j = 2047: u = 1 + 2047*4 = 8189, B = 4716946, arrivals 173/173. -/
theorem cell1_arrivals :
    iter 173 4716946 = 1 ∧ iter 173 42452513 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4716946 ↔ P 42452513 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 23, value 99611. -/
theorem cell1_meet : iter 23 4716946 = iter 23 42452513 := by
  decide +kernel
/-- Cell 2 at j = 2047: u = 7 + 2047*8 = 16383, B = 9436690, arrivals 147/193. -/
theorem cell2_arrivals :
    iter 147 9436690 = 1 ∧ iter 193 84930209 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9436690 ↔ P 84930209 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 192, value 2. -/
theorem cell2_meet : iter 192 9436690 = iter 192 84930209 := by
  decide +kernel
/-- Cell 3 at j = 2047: u = 11 + 2047*16 = 32763, B = 18871570, arrivals 56/118. -/
theorem cell3_arrivals :
    iter 56 18871570 = 1 ∧ iter 118 169844129 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18871570 ↔ P 169844129 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 117, value 2. -/
theorem cell3_meet : iter 117 18871570 = iter 117 169844129 := by
  decide +kernel
/-- Cell 4 at j = 2047: u = 19 + 2047*32 = 65523, B = 37741330, arrivals 119/119. -/
theorem cell4_arrivals :
    iter 119 37741330 = 1 ∧ iter 119 339671969 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37741330 ↔ P 339671969 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 96, value 344. -/
theorem cell4_meet : iter 96 37741330 = iter 96 339671969 := by
  decide +kernel
/-- Cell 5 at j = 2047: u = 3 + 2047*64 = 131011, B = 75462418, arrivals 120/120. -/
theorem cell5_arrivals :
    iter 120 75462418 = 1 ∧ iter 120 679161761 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 75462418 ↔ P 679161761 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 28, value 4033757. -/
theorem cell5_meet : iter 28 75462418 = iter 28 679161761 := by
  decide +kernel
/-- Cell 6 at j = 2047: u = 99 + 2047*128 = 262115, B = 150978322, arrivals 121/113. -/
theorem cell6_arrivals :
    iter 121 150978322 = 1 ∧ iter 113 1358804897 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 150978322 ↔ P 1358804897 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 120, value 2. -/
theorem cell6_meet : iter 120 150978322 = iter 120 1358804897 := by
  decide +kernel
/-- Cell 7 at j = 2047: u = 35 + 2047*256 = 524067, B = 301862674, arrivals 198/198. -/
theorem cell7_arrivals :
    iter 198 301862674 = 1 ∧ iter 198 2716764065 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 301862674 ↔ P 2716764065 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 67995794. -/
theorem cell7_meet : iter 18 301862674 = iter 18 2716764065 := by
  decide +kernel
/-- Cell 8 at j = 2047: u = 419 + 2047*512 = 1048483, B = 603926290, arrivals 283/180. -/
theorem cell8_arrivals :
    iter 283 603926290 = 1 ∧ iter 180 5435336609 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 603926290 ↔ P 5435336609 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 603926290 ≠ iter k 5435336609 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2047: u = 675 + 2047*1024 = 2096803, B = 1207758610, arrivals 124/181. -/
theorem cell9_arrivals :
    iter 124 1207758610 = 1 ∧ iter 181 10869827489 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1207758610 ↔ P 10869827489 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1207758610 ≠ iter k 10869827489 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2047: u = 163 + 2047*2048 = 4192419, B = 2414833426, arrivals 63/155. -/
theorem cell10_arrivals :
    iter 63 2414833426 = 1 ∧ iter 155 21733500833 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2414833426 ↔ P 21733500833 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 154, value 2. -/
theorem cell10_meet : iter 154 2414833426 = iter 154 21733500833 := by
  decide +kernel
/-- Cell 11 at j = 2047: u = 1187 + 2047*4096 = 8385699, B = 4830162706, arrivals 183/156. -/
theorem cell11_arrivals :
    iter 183 4830162706 = 1 ∧ iter 156 43471464353 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4830162706 ↔ P 43471464353 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 4830162706 ≠ iter k 43471464353 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2047: u = 7331 + 2047*8192 = 16776355, B = 9663180562, arrivals 130/179. -/
theorem cell12_arrivals :
    iter 130 9663180562 = 1 ∧ iter 179 86968625057 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9663180562 ↔ P 86968625057 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 9663180562 ≠ iter k 86968625057 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2047: u = 3235 + 2047*16384 = 33541283, B = 19319779090, arrivals 128/120. -/
theorem cell13_arrivals :
    iter 128 19319779090 = 1 ∧ iter 120 173878011809 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19319779090 ↔ P 173878011809 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 127, value 2. -/
theorem cell13_meet : iter 127 19319779090 = iter 127 173878011809 := by
  decide +kernel
/-- Cell 14 at j = 2047: u = 11427 + 2047*32768 = 67087523, B = 38642413330, arrivals 186/167. -/
theorem cell14_arrivals :
    iter 186 38642413330 = 1 ∧ iter 167 347781719969 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38642413330 ↔ P 347781719969 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 38642413330 ≠ iter k 347781719969 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2047: u = 27811 + 2047*131072 = 268332195, B = 154559344402, arrivals 161/150. -/
theorem cell16_arrivals :
    iter 161 154559344402 = 1 ∧ iter 150 1391034099617 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 154559344402 ↔ P 1391034099617 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 154559344402 ≠ iter k 1391034099617 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2047: u = 224419 + 2047*262144 = 536833187, B = 309215915794, arrivals 135/135. -/
theorem cell17_arrivals :
    iter 135 309215915794 = 1 ∧ iter 135 2782943242145 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 309215915794 ↔ P 2782943242145 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 122, value 92. -/
theorem cell17_meet : iter 122 309215915794 = iter 122 2782943242145 := by
  decide +kernel
/-- Cell 18 at j = 2047: u = 93347 + 2047*524288 = 1073310883, B = 618227068690, arrivals 152/209. -/
theorem cell18_arrivals :
    iter 152 618227068690 = 1 ∧ iter 209 5564043618209 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 618227068690 ↔ P 5564043618209 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 618227068690 ≠ iter k 5564043618209 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2047: u = 409824419 + 2047*452984832 = 927669775523, B = 534337790701330, arrivals 279/279. -/
theorem cell28_arrivals :
    iter 279 534337790701330 = 1 ∧ iter 279 4809040116311969 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 534337790701330 ↔ P 4809040116311969 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 99, value 22415339. -/
theorem cell28_meet : iter 99 534337790701330 = iter 99 4809040116311969 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 2047: [8, 9, 11, 12, 14, 16, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 603926290 ≠ iter k 5435336609 ∧
    iter k 1207758610 ≠ iter k 10869827489 ∧
    iter k 4830162706 ≠ iter k 43471464353 ∧
    iter k 9663180562 ≠ iter k 86968625057 ∧
    iter k 38642413330 ≠ iter k 347781719969 ∧
    iter k 154559344402 ≠ iter k 1391034099617 ∧
    iter k 618227068690 ≠ iter k 5564043618209 :=
  ⟨cell8_never_meet k, cell9_never_meet k, cell11_never_meet k, cell12_never_meet k, cell14_never_meet k, cell16_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2047
