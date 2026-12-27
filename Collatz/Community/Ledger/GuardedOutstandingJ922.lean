set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 922.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 922, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 922 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 922.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ922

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










/-- Cell 0 at j = 922: u = 0 + 922*2 = 1844, B = 1062226, arrivals 155/220. -/
theorem cell0_arrivals :
    iter 155 1062226 = 1 ∧ iter 220 9560033 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1062226 ↔ P 9560033 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1062226 ≠ iter k 9560033 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 922: u = 1 + 922*4 = 3689, B = 2124946, arrivals 72/72. -/
theorem cell1_arrivals :
    iter 72 2124946 = 1 ∧ iter 72 19124513 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2124946 ↔ P 19124513 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 29, value 170381. -/
theorem cell1_meet : iter 29 2124946 = iter 29 19124513 := by
  decide +kernel
/-- Cell 2 at j = 922: u = 7 + 922*8 = 7383, B = 4252690, arrivals 73/103. -/
theorem cell2_arrivals :
    iter 73 4252690 = 1 ∧ iter 103 38274209 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4252690 ↔ P 38274209 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 102, value 2. -/
theorem cell2_meet : iter 102 4252690 = iter 102 38274209 := by
  decide +kernel
/-- Cell 3 at j = 922: u = 11 + 922*16 = 14763, B = 8503570, arrivals 93/101. -/
theorem cell3_arrivals :
    iter 93 8503570 = 1 ∧ iter 101 76532129 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8503570 ↔ P 76532129 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 100, value 2. -/
theorem cell3_meet : iter 100 8503570 = iter 100 76532129 := by
  decide +kernel
/-- Cell 4 at j = 922: u = 19 + 922*32 = 29523, B = 17005330, arrivals 75/159. -/
theorem cell4_arrivals :
    iter 75 17005330 = 1 ∧ iter 159 153047969 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17005330 ↔ P 153047969 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 158, value 2. -/
theorem cell4_meet : iter 158 17005330 = iter 158 153047969 := by
  decide +kernel
/-- Cell 5 at j = 922: u = 3 + 922*64 = 59011, B = 33990418, arrivals 141/141. -/
theorem cell5_arrivals :
    iter 141 33990418 = 1 ∧ iter 141 305913761 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33990418 ↔ P 305913761 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 42, value 727589. -/
theorem cell5_meet : iter 42 33990418 = iter 42 305913761 := by
  decide +kernel
/-- Cell 6 at j = 922: u = 99 + 922*128 = 118115, B = 68034322, arrivals 134/226. -/
theorem cell6_arrivals :
    iter 134 68034322 = 1 ∧ iter 226 612308897 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 68034322 ↔ P 612308897 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 225, value 2. -/
theorem cell6_meet : iter 225 68034322 = iter 225 612308897 := by
  decide +kernel
/-- Cell 7 at j = 922: u = 35 + 922*256 = 236067, B = 135974674, arrivals 181/143. -/
theorem cell7_arrivals :
    iter 181 135974674 = 1 ∧ iter 143 1223772065 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 135974674 ↔ P 1223772065 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 180, value 2. -/
theorem cell7_meet : iter 180 135974674 = iter 180 1223772065 := by
  decide +kernel
/-- Cell 8 at j = 922: u = 419 + 922*512 = 472483, B = 272150290, arrivals 106/106. -/
theorem cell8_arrivals :
    iter 106 272150290 = 1 ∧ iter 106 2449352609 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 272150290 ↔ P 2449352609 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 24, value 232759676. -/
theorem cell8_meet : iter 24 272150290 = iter 24 2449352609 := by
  decide +kernel
/-- Cell 9 at j = 922: u = 675 + 922*1024 = 944803, B = 544206610, arrivals 175/110. -/
theorem cell9_arrivals :
    iter 175 544206610 = 1 ∧ iter 110 4897859489 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 544206610 ↔ P 4897859489 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 544206610 ≠ iter k 4897859489 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 922: u = 163 + 922*2048 = 1888419, B = 1087729426, arrivals 184/138. -/
theorem cell10_arrivals :
    iter 184 1087729426 = 1 ∧ iter 138 9789564833 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1087729426 ↔ P 9789564833 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 183, value 2. -/
theorem cell10_meet : iter 183 1087729426 = iter 183 9789564833 := by
  decide +kernel
/-- Cell 11 at j = 922: u = 1187 + 922*4096 = 3777699, B = 2175954706, arrivals 109/109. -/
theorem cell11_arrivals :
    iter 109 2175954706 = 1 ∧ iter 109 19583592353 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2175954706 ↔ P 19583592353 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 42, value 1725104. -/
theorem cell11_meet : iter 42 2175954706 = iter 42 19583592353 := by
  decide +kernel
/-- Cell 12 at j = 922: u = 7331 + 922*8192 = 7560355, B = 4354764562, arrivals 140/186. -/
theorem cell12_arrivals :
    iter 140 4354764562 = 1 ∧ iter 186 39192881057 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4354764562 ↔ P 39192881057 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 185, value 2. -/
theorem cell12_meet : iter 185 4354764562 = iter 185 39192881057 := by
  decide +kernel
/-- Cell 13 at j = 922: u = 3235 + 922*16384 = 15109283, B = 8702947090, arrivals 168/187. -/
theorem cell13_arrivals :
    iter 168 8702947090 = 1 ∧ iter 187 78326523809 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8702947090 ↔ P 78326523809 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 8702947090 ≠ iter k 78326523809 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 922: u = 11427 + 922*32768 = 30223523, B = 17408749330, arrivals 131/131. -/
theorem cell14_arrivals :
    iter 131 17408749330 = 1 ∧ iter 131 156678743969 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17408749330 ↔ P 156678743969 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 102, value 22184. -/
theorem cell14_meet : iter 102 17408749330 = iter 102 156678743969 := by
  decide +kernel
/-- Cell 16 at j = 922: u = 27811 + 922*131072 = 120876195, B = 69624688402, arrivals 171/166. -/
theorem cell16_arrivals :
    iter 171 69624688402 = 1 ∧ iter 166 626622195617 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 69624688402 ↔ P 626622195617 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 69624688402 ≠ iter k 626622195617 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 922: u = 224419 + 922*262144 = 241921187, B = 139346603794, arrivals 145/248. -/
theorem cell17_arrivals :
    iter 145 139346603794 = 1 ∧ iter 248 1254119434145 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 139346603794 ↔ P 1254119434145 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 139346603794 ≠ iter k 1254119434145 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 922: u = 93347 + 922*524288 = 483486883, B = 278488444690, arrivals 192/295. -/
theorem cell18_arrivals :
    iter 192 278488444690 = 1 ∧ iter 295 2506396002209 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 278488444690 ↔ P 2506396002209 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 278488444690 ≠ iter k 2506396002209 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 922: u = 409824419 + 922*452984832 = 418061839523, B = 240803619565330, arrivals 124/327. -/
theorem cell28_arrivals :
    iter 124 240803619565330 = 1 ∧ iter 327 2167232576087969 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 240803619565330 ↔ P 2167232576087969 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 240803619565330 ≠ iter k 2167232576087969 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 922: [0, 9, 13, 16, 17, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1062226 ≠ iter k 9560033 ∧
    iter k 544206610 ≠ iter k 4897859489 ∧
    iter k 8702947090 ≠ iter k 78326523809 ∧
    iter k 69624688402 ≠ iter k 626622195617 ∧
    iter k 139346603794 ≠ iter k 1254119434145 ∧
    iter k 278488444690 ≠ iter k 2506396002209 ∧
    iter k 240803619565330 ≠ iter k 2167232576087969 :=
  ⟨cell0_never_meet k, cell9_never_meet k, cell13_never_meet k, cell16_never_meet k, cell17_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ922
