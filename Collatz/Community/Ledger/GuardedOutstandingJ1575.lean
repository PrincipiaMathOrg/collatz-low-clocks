set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1575.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1575, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1575 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1575.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1575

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










/-- Cell 0 at j = 1575: u = 0 + 1575*2 = 3150, B = 1814482, arrivals 124/124. -/
theorem cell0_arrivals :
    iter 124 1814482 = 1 ∧ iter 124 16330337 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1814482 ↔ P 16330337 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 61, value 1460. -/
theorem cell0_meet : iter 61 1814482 = iter 61 16330337 := by
  decide +kernel
/-- Cell 1 at j = 1575: u = 1 + 1575*4 = 6301, B = 3629458, arrivals 52/79. -/
theorem cell1_arrivals :
    iter 52 3629458 = 1 ∧ iter 79 32665121 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3629458 ↔ P 32665121 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 3629458 ≠ iter k 32665121 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1575: u = 7 + 1575*8 = 12607, B = 7261714, arrivals 172/126. -/
theorem cell2_arrivals :
    iter 172 7261714 = 1 ∧ iter 126 65355425 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7261714 ↔ P 65355425 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 171, value 2. -/
theorem cell2_meet : iter 171 7261714 = iter 171 65355425 := by
  decide +kernel
/-- Cell 3 at j = 1575: u = 11 + 1575*16 = 25211, B = 14521618, arrivals 116/116. -/
theorem cell3_arrivals :
    iter 116 14521618 = 1 ∧ iter 116 130694561 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14521618 ↔ P 130694561 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 89, value 209. -/
theorem cell3_meet : iter 89 14521618 = iter 89 130694561 := by
  decide +kernel
/-- Cell 4 at j = 1575: u = 19 + 1575*32 = 50419, B = 29041426, arrivals 90/117. -/
theorem cell4_arrivals :
    iter 90 29041426 = 1 ∧ iter 117 261372833 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29041426 ↔ P 261372833 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 29041426 ≠ iter k 261372833 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1575: u = 3 + 1575*64 = 100803, B = 58062610, arrivals 167/167. -/
theorem cell5_arrivals :
    iter 167 58062610 = 1 ∧ iter 167 522563489 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 58062610 ↔ P 522563489 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 33, value 7856165. -/
theorem cell5_meet : iter 33 58062610 = iter 33 522563489 := by
  decide +kernel
/-- Cell 6 at j = 1575: u = 99 + 1575*128 = 201699, B = 116178706, arrivals 157/119. -/
theorem cell6_arrivals :
    iter 157 116178706 = 1 ∧ iter 119 1045608353 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 116178706 ↔ P 1045608353 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 156, value 2. -/
theorem cell6_meet : iter 156 116178706 = iter 156 1045608353 := by
  decide +kernel
/-- Cell 7 at j = 1575: u = 35 + 1575*256 = 403235, B = 232263442, arrivals 158/131. -/
theorem cell7_arrivals :
    iter 158 232263442 = 1 ∧ iter 131 2090370977 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 232263442 ↔ P 2090370977 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 232263442 ≠ iter k 2090370977 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 1575: u = 419 + 1575*512 = 806819, B = 464727826, arrivals 94/94. -/
theorem cell8_arrivals :
    iter 94 464727826 = 1 ∧ iter 94 4182550433 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 464727826 ↔ P 4182550433 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 41, value 736877. -/
theorem cell8_meet : iter 41 464727826 = iter 41 4182550433 := by
  decide +kernel
/-- Cell 9 at j = 1575: u = 675 + 1575*1024 = 1613475, B = 929361682, arrivals 133/95. -/
theorem cell9_arrivals :
    iter 133 929361682 = 1 ∧ iter 95 8364255137 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 929361682 ↔ P 8364255137 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 132, value 2. -/
theorem cell9_meet : iter 132 929361682 = iter 132 8364255137 := by
  decide +kernel
/-- Cell 10 at j = 1575: u = 163 + 1575*2048 = 3225763, B = 1858039570, arrivals 123/226. -/
theorem cell10_arrivals :
    iter 123 1858039570 = 1 ∧ iter 226 16722356129 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1858039570 ↔ P 16722356129 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1858039570 ≠ iter k 16722356129 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1575: u = 1187 + 1575*4096 = 6452387, B = 3716574994, arrivals 143/246. -/
theorem cell11_arrivals :
    iter 143 3716574994 = 1 ∧ iter 246 33449174945 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3716574994 ↔ P 33449174945 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 3716574994 ≠ iter k 33449174945 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1575: u = 7331 + 1575*8192 = 12909731, B = 7436005138, arrivals 125/144. -/
theorem cell12_arrivals :
    iter 125 7436005138 = 1 ∧ iter 144 66924046241 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7436005138 ↔ P 66924046241 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 7436005138 ≠ iter k 66924046241 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1575: u = 3235 + 1575*16384 = 25808035, B = 14865428242, arrivals 145/202. -/
theorem cell13_arrivals :
    iter 145 14865428242 = 1 ∧ iter 202 133788854177 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14865428242 ↔ P 133788854177 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 14865428242 ≠ iter k 133788854177 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1575: u = 11427 + 1575*32768 = 51621027, B = 29733711634, arrivals 295/230. -/
theorem cell14_arrivals :
    iter 295 29733711634 = 1 ∧ iter 230 267603404705 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29733711634 ↔ P 267603404705 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 29733711634 ≠ iter k 267603404705 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1575: u = 27811 + 1575*131072 = 206466211, B = 118924537618, arrivals 94/94. -/
theorem cell16_arrivals :
    iter 94 118924537618 = 1 ∧ iter 94 1070320838561 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 118924537618 ↔ P 1070320838561 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 30, value 176582603. -/
theorem cell16_meet : iter 30 118924537618 = iter 30 1070320838561 := by
  decide +kernel
/-- Cell 17 at j = 1575: u = 224419 + 1575*262144 = 413101219, B = 237946302226, arrivals 252/130. -/
theorem cell17_arrivals :
    iter 252 237946302226 = 1 ∧ iter 130 2141516720033 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 237946302226 ↔ P 2141516720033 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 251, value 2. -/
theorem cell17_meet : iter 251 237946302226 = iter 251 2141516720033 := by
  decide +kernel
/-- Cell 18 at j = 1575: u = 93347 + 1575*524288 = 825846947, B = 475687841554, arrivals 96/131. -/
theorem cell18_arrivals :
    iter 96 475687841554 = 1 ∧ iter 131 4281190573985 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 475687841554 ↔ P 4281190573985 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 475687841554 ≠ iter k 4281190573985 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1575: u = 409824419 + 1575*452984832 = 713860934819, B = 411183898455826, arrivals 185/220. -/
theorem cell28_arrivals :
    iter 185 411183898455826 = 1 ∧ iter 220 3700655086102433 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 411183898455826 ↔ P 3700655086102433 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 411183898455826 ≠ iter k 3700655086102433 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 10 opposite-parity cells at j = 1575: [1, 4, 7, 10, 11, 12, 13, 14, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3629458 ≠ iter k 32665121 ∧
    iter k 29041426 ≠ iter k 261372833 ∧
    iter k 232263442 ≠ iter k 2090370977 ∧
    iter k 1858039570 ≠ iter k 16722356129 ∧
    iter k 3716574994 ≠ iter k 33449174945 ∧
    iter k 7436005138 ≠ iter k 66924046241 ∧
    iter k 14865428242 ≠ iter k 133788854177 ∧
    iter k 29733711634 ≠ iter k 267603404705 ∧
    iter k 475687841554 ≠ iter k 4281190573985 ∧
    iter k 411183898455826 ≠ iter k 3700655086102433 :=
  ⟨cell1_never_meet k, cell4_never_meet k, cell7_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1575
