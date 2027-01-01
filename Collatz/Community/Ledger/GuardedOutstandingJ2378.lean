set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2378.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2378, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2378 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2378.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2378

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










/-- Cell 0 at j = 2378: u = 0 + 2378*2 = 4756, B = 2739538, arrivals 158/126. -/
theorem cell0_arrivals :
    iter 158 2739538 = 1 ∧ iter 126 24655841 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2739538 ↔ P 24655841 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 157, value 2. -/
theorem cell0_meet : iter 157 2739538 = iter 157 24655841 := by
  decide +kernel
/-- Cell 1 at j = 2378: u = 1 + 2378*4 = 9513, B = 5479570, arrivals 132/159. -/
theorem cell1_arrivals :
    iter 132 5479570 = 1 ∧ iter 159 49316129 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5479570 ↔ P 49316129 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 5479570 ≠ iter k 49316129 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2378: u = 7 + 2378*8 = 19031, B = 10961938, arrivals 133/144. -/
theorem cell2_arrivals :
    iter 133 10961938 = 1 ∧ iter 144 98657441 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10961938 ↔ P 98657441 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 10961938 ≠ iter k 98657441 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2378: u = 11 + 2378*16 = 38059, B = 21922066, arrivals 145/145. -/
theorem cell3_arrivals :
    iter 145 21922066 = 1 ∧ iter 145 197298593 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21922066 ↔ P 197298593 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 86, value 7535. -/
theorem cell3_meet : iter 86 21922066 = iter 86 197298593 := by
  decide +kernel
/-- Cell 4 at j = 2378: u = 19 + 2378*32 = 76115, B = 43842322, arrivals 135/146. -/
theorem cell4_arrivals :
    iter 135 43842322 = 1 ∧ iter 146 394580897 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 43842322 ↔ P 394580897 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 43842322 ≠ iter k 394580897 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2378: u = 3 + 2378*64 = 152195, B = 87664402, arrivals 117/117. -/
theorem cell5_arrivals :
    iter 117 87664402 = 1 ∧ iter 117 788979617 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 87664402 ↔ P 788979617 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 24, value 2776889. -/
theorem cell5_meet : iter 24 87664402 = iter 24 788979617 := by
  decide +kernel
/-- Cell 6 at j = 2378: u = 99 + 2378*128 = 304483, B = 175382290, arrivals 118/118. -/
theorem cell6_arrivals :
    iter 118 175382290 = 1 ∧ iter 118 1578440609 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 175382290 ↔ P 1578440609 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 23, value 11110943. -/
theorem cell6_meet : iter 23 175382290 = iter 23 1578440609 := by
  decide +kernel
/-- Cell 7 at j = 2378: u = 35 + 2378*256 = 608803, B = 350670610, arrivals 165/84. -/
theorem cell7_arrivals :
    iter 165 350670610 = 1 ∧ iter 84 3156035489 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 350670610 ↔ P 3156035489 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 350670610 ≠ iter k 3156035489 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 2378: u = 419 + 2378*512 = 1217955, B = 701542162, arrivals 131/131. -/
theorem cell8_arrivals :
    iter 131 701542162 = 1 ∧ iter 131 6313879457 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 701542162 ↔ P 6313879457 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 30, value 9375032. -/
theorem cell8_meet : iter 30 701542162 = iter 30 6313879457 := by
  decide +kernel
/-- Cell 9 at j = 2378: u = 675 + 2378*1024 = 2435747, B = 1402990354, arrivals 167/140. -/
theorem cell9_arrivals :
    iter 167 1402990354 = 1 ∧ iter 140 12626913185 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1402990354 ↔ P 12626913185 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1402990354 ≠ iter k 12626913185 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2378: u = 163 + 2378*2048 = 4870307, B = 2805296914, arrivals 122/168. -/
theorem cell10_arrivals :
    iter 122 2805296914 = 1 ∧ iter 168 25247672225 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2805296914 ↔ P 25247672225 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 167, value 2. -/
theorem cell10_meet : iter 167 2805296914 = iter 167 25247672225 := by
  decide +kernel
/-- Cell 11 at j = 2378: u = 1187 + 2378*4096 = 9741475, B = 5611089682, arrivals 123/123. -/
theorem cell11_arrivals :
    iter 123 5611089682 = 1 ∧ iter 123 50499807137 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5611089682 ↔ P 50499807137 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 45, value 5004551. -/
theorem cell11_meet : iter 45 5611089682 = iter 45 50499807137 := by
  decide +kernel
/-- Cell 12 at j = 2378: u = 7331 + 2378*8192 = 19487907, B = 11225034514, arrivals 124/154. -/
theorem cell12_arrivals :
    iter 124 11225034514 = 1 ∧ iter 154 101025310625 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11225034514 ↔ P 101025310625 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 153, value 2. -/
theorem cell12_meet : iter 153 11225034514 = iter 153 101025310625 := by
  decide +kernel
/-- Cell 13 at j = 2378: u = 3235 + 2378*16384 = 38964387, B = 22443486994, arrivals 125/247. -/
theorem cell13_arrivals :
    iter 125 22443486994 = 1 ∧ iter 247 201991382945 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22443486994 ↔ P 201991382945 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 246, value 2. -/
theorem cell13_meet : iter 246 22443486994 = iter 246 201991382945 := by
  decide +kernel
/-- Cell 14 at j = 2378: u = 11427 + 2378*32768 = 77933731, B = 44889829138, arrivals 172/172. -/
theorem cell14_arrivals :
    iter 172 44889829138 = 1 ∧ iter 172 404008462241 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 44889829138 ↔ P 404008462241 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 41, value 71177582. -/
theorem cell14_meet : iter 41 44889829138 = iter 41 404008462241 := by
  decide +kernel
/-- Cell 16 at j = 2378: u = 27811 + 2378*131072 = 311717027, B = 179549007634, arrivals 142/142. -/
theorem cell16_arrivals :
    iter 142 179549007634 = 1 ∧ iter 142 1615941068705 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 179549007634 ↔ P 1615941068705 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 65, value 1002008. -/
theorem cell16_meet : iter 65 179549007634 = iter 65 1615941068705 := by
  decide +kernel
/-- Cell 17 at j = 2378: u = 224419 + 2378*262144 = 623602851, B = 359195242258, arrivals 213/213. -/
theorem cell17_arrivals :
    iter 213 359195242258 = 1 ∧ iter 213 3232757180321 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 359195242258 ↔ P 3232757180321 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 109, value 868907. -/
theorem cell17_meet : iter 109 359195242258 = iter 109 3232757180321 := by
  decide +kernel
/-- Cell 18 at j = 2378: u = 93347 + 2378*524288 = 1246850211, B = 718185721618, arrivals 149/144. -/
theorem cell18_arrivals :
    iter 149 718185721618 = 1 ∧ iter 144 6463671494561 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 718185721618 ↔ P 6463671494561 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 718185721618 ≠ iter k 6463671494561 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2378: u = 409824419 + 2378*452984832 = 1077607754915, B = 620702066831122, arrivals 135/322. -/
theorem cell28_arrivals :
    iter 135 620702066831122 = 1 ∧ iter 322 5586318601480097 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 620702066831122 ↔ P 5586318601480097 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 620702066831122 ≠ iter k 5586318601480097 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 2378: [1, 2, 4, 7, 9, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 5479570 ≠ iter k 49316129 ∧
    iter k 10961938 ≠ iter k 98657441 ∧
    iter k 43842322 ≠ iter k 394580897 ∧
    iter k 350670610 ≠ iter k 3156035489 ∧
    iter k 1402990354 ≠ iter k 12626913185 ∧
    iter k 718185721618 ≠ iter k 6463671494561 ∧
    iter k 620702066831122 ≠ iter k 5586318601480097 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell4_never_meet k, cell7_never_meet k, cell9_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2378
