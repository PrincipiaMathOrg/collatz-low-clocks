set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2003.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2003, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2003 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2003.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2003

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










/-- Cell 0 at j = 2003: u = 0 + 2003*2 = 4006, B = 2307538, arrivals 183/126. -/
theorem cell0_arrivals :
    iter 183 2307538 = 1 ∧ iter 126 20767841 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2307538 ↔ P 20767841 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2307538 ≠ iter k 20767841 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2003: u = 1 + 2003*4 = 8013, B = 4615570, arrivals 62/127. -/
theorem cell1_arrivals :
    iter 62 4615570 = 1 ∧ iter 127 41540129 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4615570 ↔ P 41540129 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 4615570 ≠ iter k 41540129 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2003: u = 7 + 2003*8 = 16031, B = 9233938, arrivals 71/112. -/
theorem cell2_arrivals :
    iter 71 9233938 = 1 ∧ iter 112 83105441 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9233938 ↔ P 83105441 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 9233938 ≠ iter k 83105441 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2003: u = 11 + 2003*16 = 32059, B = 18466066, arrivals 278/72. -/
theorem cell3_arrivals :
    iter 278 18466066 = 1 ∧ iter 72 166194593 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18466066 ↔ P 166194593 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 277, value 2. -/
theorem cell3_meet : iter 277 18466066 = iter 277 166194593 := by
  decide +kernel
/-- Cell 4 at j = 2003: u = 19 + 2003*32 = 64115, B = 36930322, arrivals 141/111. -/
theorem cell4_arrivals :
    iter 141 36930322 = 1 ∧ iter 111 332372897 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36930322 ↔ P 332372897 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 140, value 2. -/
theorem cell4_meet : iter 140 36930322 = iter 140 332372897 := by
  decide +kernel
/-- Cell 5 at j = 2003: u = 3 + 2003*64 = 128195, B = 73840402, arrivals 142/142. -/
theorem cell5_arrivals :
    iter 142 73840402 = 1 ∧ iter 142 664563617 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 73840402 ↔ P 664563617 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 113, value 911. -/
theorem cell5_meet : iter 113 73840402 = iter 113 664563617 := by
  decide +kernel
/-- Cell 6 at j = 2003: u = 99 + 2003*128 = 256483, B = 147734290, arrivals 143/113. -/
theorem cell6_arrivals :
    iter 143 147734290 = 1 ∧ iter 113 1329608609 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 147734290 ↔ P 1329608609 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 142, value 2. -/
theorem cell6_meet : iter 142 147734290 = iter 142 1329608609 := by
  decide +kernel
/-- Cell 7 at j = 2003: u = 35 + 2003*256 = 512803, B = 295374610, arrivals 190/190. -/
theorem cell7_arrivals :
    iter 190 295374610 = 1 ∧ iter 190 2658371489 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 295374610 ↔ P 2658371489 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 19, value 99801497. -/
theorem cell7_meet : iter 19 295374610 = iter 19 2658371489 := by
  decide +kernel
/-- Cell 8 at j = 2003: u = 419 + 2003*512 = 1025955, B = 590950162, arrivals 126/153. -/
theorem cell8_arrivals :
    iter 126 590950162 = 1 ∧ iter 153 5318551457 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 590950162 ↔ P 5318551457 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 590950162 ≠ iter k 5318551457 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2003: u = 675 + 2003*1024 = 2051747, B = 1181806354, arrivals 146/246. -/
theorem cell9_arrivals :
    iter 146 1181806354 = 1 ∧ iter 246 10636257185 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1181806354 ↔ P 10636257185 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 245, value 2. -/
theorem cell9_meet : iter 245 1181806354 = iter 245 10636257185 := by
  decide +kernel
/-- Cell 10 at j = 2003: u = 163 + 2003*2048 = 4102307, B = 2362928914, arrivals 128/147. -/
theorem cell10_arrivals :
    iter 128 2362928914 = 1 ∧ iter 147 21266360225 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2362928914 ↔ P 21266360225 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2362928914 ≠ iter k 21266360225 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2003: u = 1187 + 2003*4096 = 8205475, B = 4726353682, arrivals 259/194. -/
theorem cell11_arrivals :
    iter 259 4726353682 = 1 ∧ iter 194 42537183137 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4726353682 ↔ P 42537183137 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 4726353682 ≠ iter k 42537183137 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2003: u = 7331 + 2003*8192 = 16415907, B = 9455562514, arrivals 122/149. -/
theorem cell12_arrivals :
    iter 122 9455562514 = 1 ∧ iter 149 85100062625 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9455562514 ↔ P 85100062625 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 9455562514 ≠ iter k 85100062625 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2003: u = 3235 + 2003*16384 = 32820387, B = 18904542994, arrivals 150/196. -/
theorem cell13_arrivals :
    iter 150 18904542994 = 1 ∧ iter 196 170140886945 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18904542994 ↔ P 170140886945 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 195, value 2. -/
theorem cell13_meet : iter 195 18904542994 = iter 195 170140886945 := by
  decide +kernel
/-- Cell 14 at j = 2003: u = 11427 + 2003*32768 = 65645731, B = 37811941138, arrivals 170/327. -/
theorem cell14_arrivals :
    iter 170 37811941138 = 1 ∧ iter 327 340307470241 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37811941138 ↔ P 340307470241 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 37811941138 ≠ iter k 340307470241 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2003: u = 27811 + 2003*131072 = 262565027, B = 151237455634, arrivals 264/264. -/
theorem cell16_arrivals :
    iter 264 151237455634 = 1 ∧ iter 264 1361137100705 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 151237455634 ↔ P 1361137100705 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 30, value 673685282. -/
theorem cell16_meet : iter 30 151237455634 = iter 30 1361137100705 := by
  decide +kernel
/-- Cell 17 at j = 2003: u = 224419 + 2003*262144 = 525298851, B = 302572138258, arrivals 276/227. -/
theorem cell17_arrivals :
    iter 276 302572138258 = 1 ∧ iter 227 2723149244321 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 302572138258 ↔ P 2723149244321 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 302572138258 ≠ iter k 2723149244321 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2003: u = 93347 + 2003*524288 = 1050242211, B = 604939513618, arrivals 136/174. -/
theorem cell18_arrivals :
    iter 136 604939513618 = 1 ∧ iter 174 5444455622561 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 604939513618 ↔ P 5444455622561 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 173, value 2. -/
theorem cell18_meet : iter 173 604939513618 = iter 173 5444455622561 := by
  decide +kernel
/-- Cell 28 at j = 2003: u = 409824419 + 2003*452984832 = 907738442915, B = 522857343119122, arrivals 176/198. -/
theorem cell28_arrivals :
    iter 176 522857343119122 = 1 ∧ iter 198 4705716088072097 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 522857343119122 ↔ P 4705716088072097 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 197, value 2. -/
theorem cell28_meet : iter 197 522857343119122 = iter 197 4705716088072097 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 2003: [0, 1, 2, 8, 10, 11, 12, 14, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2307538 ≠ iter k 20767841 ∧
    iter k 4615570 ≠ iter k 41540129 ∧
    iter k 9233938 ≠ iter k 83105441 ∧
    iter k 590950162 ≠ iter k 5318551457 ∧
    iter k 2362928914 ≠ iter k 21266360225 ∧
    iter k 4726353682 ≠ iter k 42537183137 ∧
    iter k 9455562514 ≠ iter k 85100062625 ∧
    iter k 37811941138 ≠ iter k 340307470241 ∧
    iter k 302572138258 ≠ iter k 2723149244321 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell8_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell14_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ2003
