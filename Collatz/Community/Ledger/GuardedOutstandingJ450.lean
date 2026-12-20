set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 450.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 450, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 450 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 450.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ450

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










/-- Cell 0 at j = 450: u = 0 + 450*2 = 900, B = 518482, arrivals 173/127. -/
theorem cell0_arrivals :
    iter 173 518482 = 1 ∧ iter 127 4666337 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 518482 ↔ P 4666337 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 172, value 2. -/
theorem cell0_meet : iter 172 518482 = iter 172 4666337 := by
  decide +kernel
/-- Cell 1 at j = 450: u = 1 + 450*4 = 1801, B = 1037458, arrivals 128/128. -/
theorem cell1_arrivals :
    iter 128 1037458 = 1 ∧ iter 128 9337121 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1037458 ↔ P 9337121 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 17, value 51932. -/
theorem cell1_meet : iter 17 1037458 = iter 17 9337121 := by
  decide +kernel
/-- Cell 2 at j = 450: u = 7 + 450*8 = 3607, B = 2077714, arrivals 129/148. -/
theorem cell2_arrivals :
    iter 129 2077714 = 1 ∧ iter 148 18699425 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2077714 ↔ P 18699425 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 2077714 ≠ iter k 18699425 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 450: u = 11 + 450*16 = 7211, B = 4153618, arrivals 106/106. -/
theorem cell3_arrivals :
    iter 106 4153618 = 1 ∧ iter 106 37382561 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4153618 ↔ P 37382561 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 39, value 26345. -/
theorem cell3_meet : iter 39 4153618 = iter 39 37382561 := by
  decide +kernel
/-- Cell 4 at j = 450: u = 19 + 450*32 = 14419, B = 8305426, arrivals 150/85. -/
theorem cell4_arrivals :
    iter 150 8305426 = 1 ∧ iter 85 74748833 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8305426 ↔ P 74748833 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 8305426 ≠ iter k 74748833 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 450: u = 3 + 450*64 = 28803, B = 16590610, arrivals 197/108. -/
theorem cell5_arrivals :
    iter 197 16590610 = 1 ∧ iter 108 149315489 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16590610 ↔ P 149315489 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 16590610 ≠ iter k 149315489 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 450: u = 99 + 450*128 = 57699, B = 33234706, arrivals 109/282. -/
theorem cell6_arrivals :
    iter 109 33234706 = 1 ∧ iter 282 299112353 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33234706 ↔ P 299112353 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 33234706 ≠ iter k 299112353 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 450: u = 35 + 450*256 = 115235, B = 66375442, arrivals 180/115. -/
theorem cell7_arrivals :
    iter 180 66375442 = 1 ∧ iter 115 597378977 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 66375442 ↔ P 597378977 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 66375442 ≠ iter k 597378977 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 450: u = 419 + 450*512 = 230819, B = 132951826, arrivals 127/127. -/
theorem cell8_arrivals :
    iter 127 132951826 = 1 ∧ iter 127 1196566433 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 132951826 ↔ P 1196566433 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 121, value 20. -/
theorem cell8_meet : iter 121 132951826 = iter 121 1196566433 := by
  decide +kernel
/-- Cell 9 at j = 450: u = 675 + 450*1024 = 461475, B = 265809682, arrivals 112/112. -/
theorem cell9_arrivals :
    iter 112 265809682 = 1 ∧ iter 112 2392287137 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 265809682 ↔ P 2392287137 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 27, value 9472367. -/
theorem cell9_meet : iter 27 265809682 = iter 27 2392287137 := by
  decide +kernel
/-- Cell 10 at j = 450: u = 163 + 450*2048 = 921763, B = 530935570, arrivals 175/91. -/
theorem cell10_arrivals :
    iter 175 530935570 = 1 ∧ iter 91 4778420129 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 530935570 ↔ P 4778420129 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 174, value 2. -/
theorem cell10_meet : iter 174 530935570 = iter 174 4778420129 := by
  decide +kernel
/-- Cell 11 at j = 450: u = 1187 + 450*4096 = 1844387, B = 1062366994, arrivals 138/138. -/
theorem cell11_arrivals :
    iter 138 1062366994 = 1 ∧ iter 138 9561302945 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1062366994 ↔ P 9561302945 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 62, value 587. -/
theorem cell11_meet : iter 62 1062366994 = iter 62 9561302945 := by
  decide +kernel
/-- Cell 12 at j = 450: u = 7331 + 450*8192 = 3693731, B = 2127589138, arrivals 185/185. -/
theorem cell12_arrivals :
    iter 185 2127589138 = 1 ∧ iter 185 19148302241 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2127589138 ↔ P 19148302241 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 50, value 4803311. -/
theorem cell12_meet : iter 50 2127589138 = iter 50 19148302241 := by
  decide +kernel
/-- Cell 13 at j = 450: u = 3235 + 450*16384 = 7376035, B = 4248596242, arrivals 140/132. -/
theorem cell13_arrivals :
    iter 140 4248596242 = 1 ∧ iter 132 38237366177 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4248596242 ↔ P 38237366177 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 139, value 2. -/
theorem cell13_meet : iter 139 4248596242 = iter 139 38237366177 := by
  decide +kernel
/-- Cell 14 at j = 450: u = 11427 + 450*32768 = 14757027, B = 8500047634, arrivals 149/179. -/
theorem cell14_arrivals :
    iter 149 8500047634 = 1 ∧ iter 179 76500428705 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8500047634 ↔ P 76500428705 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 178, value 2. -/
theorem cell14_meet : iter 178 8500047634 = iter 178 76500428705 := by
  decide +kernel
/-- Cell 16 at j = 450: u = 27811 + 450*131072 = 59010211, B = 33989881618, arrivals 143/143. -/
theorem cell16_arrivals :
    iter 143 33989881618 = 1 ∧ iter 143 305908934561 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33989881618 ↔ P 305908934561 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 42, value 998048. -/
theorem cell16_meet : iter 42 33989881618 = iter 42 305908934561 := by
  decide +kernel
/-- Cell 17 at j = 450: u = 224419 + 450*262144 = 118189219, B = 68076990226, arrivals 136/136. -/
theorem cell17_arrivals :
    iter 136 68076990226 = 1 ∧ iter 136 612692912033 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 68076990226 ↔ P 612692912033 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 91, value 335. -/
theorem cell17_meet : iter 91 68076990226 = iter 91 612692912033 := by
  decide +kernel
/-- Cell 18 at j = 450: u = 93347 + 450*524288 = 236022947, B = 135949217554, arrivals 126/137. -/
theorem cell18_arrivals :
    iter 126 135949217554 = 1 ∧ iter 137 1223542957985 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 135949217554 ↔ P 1223542957985 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 135949217554 ≠ iter k 1223542957985 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 450: u = 409824419 + 450*452984832 = 204252998819, B = 117649727319826, arrivals 196/196. -/
theorem cell28_arrivals :
    iter 196 117649727319826 = 1 ∧ iter 196 1058847545878433 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 117649727319826 ↔ P 1058847545878433 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 80, value 394384835. -/
theorem cell28_meet : iter 80 117649727319826 = iter 80 1058847545878433 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 450: [2, 4, 5, 6, 7, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2077714 ≠ iter k 18699425 ∧
    iter k 8305426 ≠ iter k 74748833 ∧
    iter k 16590610 ≠ iter k 149315489 ∧
    iter k 33234706 ≠ iter k 299112353 ∧
    iter k 66375442 ≠ iter k 597378977 ∧
    iter k 135949217554 ≠ iter k 1223542957985 :=
  ⟨cell2_never_meet k, cell4_never_meet k, cell5_never_meet k, cell6_never_meet k, cell7_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ450
