set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1202.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1202, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1202 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1202.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1202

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










/-- Cell 0 at j = 1202: u = 0 + 1202*2 = 2404, B = 1384786, arrivals 92/106. -/
theorem cell0_arrivals :
    iter 92 1384786 = 1 ∧ iter 106 12463073 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1384786 ↔ P 12463073 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 105, value 2. -/
theorem cell0_meet : iter 105 1384786 = iter 105 12463073 := by
  decide +kernel
/-- Cell 1 at j = 1202: u = 1 + 1202*4 = 4809, B = 2770066, arrivals 112/131. -/
theorem cell1_arrivals :
    iter 112 2770066 = 1 ∧ iter 131 24930593 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2770066 ↔ P 24930593 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 2770066 ≠ iter k 24930593 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1202: u = 7 + 1202*8 = 9623, B = 5542930, arrivals 132/140. -/
theorem cell2_arrivals :
    iter 132 5542930 = 1 ∧ iter 140 49886369 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5542930 ↔ P 49886369 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 139, value 2. -/
theorem cell2_meet : iter 139 5542930 = iter 139 49886369 := by
  decide +kernel
/-- Cell 3 at j = 1202: u = 11 + 1202*16 = 19243, B = 11084050, arrivals 109/144. -/
theorem cell3_arrivals :
    iter 109 11084050 = 1 ∧ iter 144 99756449 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11084050 ↔ P 99756449 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 11084050 ≠ iter k 99756449 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1202: u = 19 + 1202*32 = 38483, B = 22166290, arrivals 199/126. -/
theorem cell4_arrivals :
    iter 199 22166290 = 1 ∧ iter 126 199496609 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22166290 ↔ P 199496609 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 22166290 ≠ iter k 199496609 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1202: u = 3 + 1202*64 = 76931, B = 44312338, arrivals 154/181. -/
theorem cell5_arrivals :
    iter 154 44312338 = 1 ∧ iter 181 398811041 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 44312338 ↔ P 398811041 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 44312338 ≠ iter k 398811041 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1202: u = 99 + 1202*128 = 153955, B = 88678162, arrivals 112/112. -/
theorem cell6_arrivals :
    iter 112 88678162 = 1 ∧ iter 112 798103457 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 88678162 ↔ P 798103457 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 35, value 8998958. -/
theorem cell6_meet : iter 35 88678162 = iter 35 798103457 := by
  decide +kernel
/-- Cell 7 at j = 1202: u = 35 + 1202*256 = 307747, B = 177262354, arrivals 202/202. -/
theorem cell7_arrivals :
    iter 202 177262354 = 1 ∧ iter 202 1595361185 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 177262354 ↔ P 1595361185 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 28, value 3158453. -/
theorem cell7_meet : iter 28 177262354 = iter 28 1595361185 := by
  decide +kernel
/-- Cell 8 at j = 1202: u = 419 + 1202*512 = 615843, B = 354725650, arrivals 114/114. -/
theorem cell8_arrivals :
    iter 114 354725650 = 1 ∧ iter 114 3192530849 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 354725650 ↔ P 3192530849 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 59927546. -/
theorem cell8_meet : iter 20 354725650 = iter 20 3192530849 := by
  decide +kernel
/-- Cell 9 at j = 1202: u = 675 + 1202*1024 = 1231523, B = 709357330, arrivals 204/131. -/
theorem cell9_arrivals :
    iter 204 709357330 = 1 ∧ iter 131 6384215969 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 709357330 ↔ P 6384215969 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 709357330 ≠ iter k 6384215969 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1202: u = 163 + 1202*2048 = 2461859, B = 1418030866, arrivals 178/186. -/
theorem cell10_arrivals :
    iter 178 1418030866 = 1 ∧ iter 186 12762277793 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1418030866 ↔ P 12762277793 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 185, value 2. -/
theorem cell10_meet : iter 185 1418030866 = iter 185 12762277793 := by
  decide +kernel
/-- Cell 11 at j = 1202: u = 1187 + 1202*4096 = 4924579, B = 2836557586, arrivals 133/217. -/
theorem cell11_arrivals :
    iter 133 2836557586 = 1 ∧ iter 217 25529018273 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2836557586 ↔ P 25529018273 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 216, value 2. -/
theorem cell11_meet : iter 216 2836557586 = iter 216 25529018273 := by
  decide +kernel
/-- Cell 12 at j = 1202: u = 7331 + 1202*8192 = 9854115, B = 5675970322, arrivals 118/134. -/
theorem cell12_arrivals :
    iter 118 5675970322 = 1 ∧ iter 134 51083732897 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5675970322 ↔ P 51083732897 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 133, value 2. -/
theorem cell12_meet : iter 133 5675970322 = iter 133 51083732897 := by
  decide +kernel
/-- Cell 13 at j = 1202: u = 3235 + 1202*16384 = 19696803, B = 11345358610, arrivals 227/227. -/
theorem cell13_arrivals :
    iter 227 11345358610 = 1 ∧ iter 227 102108227489 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11345358610 ↔ P 102108227489 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 36, value 21320615. -/
theorem cell13_meet : iter 36 11345358610 = iter 36 102108227489 := by
  decide +kernel
/-- Cell 14 at j = 1202: u = 11427 + 1202*32768 = 39398563, B = 22693572370, arrivals 120/120. -/
theorem cell14_arrivals :
    iter 120 22693572370 = 1 ∧ iter 120 204242151329 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22693572370 ↔ P 204242151329 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 62, value 1013168. -/
theorem cell14_meet : iter 62 22693572370 = iter 62 204242151329 := by
  decide +kernel
/-- Cell 16 at j = 1202: u = 27811 + 1202*131072 = 157576355, B = 90763980562, arrivals 211/108. -/
theorem cell16_arrivals :
    iter 211 90763980562 = 1 ∧ iter 108 816875825057 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 90763980562 ↔ P 816875825057 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 90763980562 ≠ iter k 816875825057 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1202: u = 224419 + 1202*262144 = 315321507, B = 181625188114, arrivals 139/193. -/
theorem cell17_arrivals :
    iter 139 181625188114 = 1 ∧ iter 193 1634626693025 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 181625188114 ↔ P 1634626693025 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 192, value 2. -/
theorem cell17_meet : iter 192 181625188114 = iter 192 1634626693025 := by
  decide +kernel
/-- Cell 18 at j = 1202: u = 93347 + 1202*524288 = 630287523, B = 363045613330, arrivals 124/129. -/
theorem cell18_arrivals :
    iter 124 363045613330 = 1 ∧ iter 129 3267410519969 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 363045613330 ↔ P 3267410519969 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 363045613330 ≠ iter k 3267410519969 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1202: u = 409824419 + 1202*452984832 = 544897592483, B = 313861013270290, arrivals 245/245. -/
theorem cell28_arrivals :
    iter 245 313861013270290 = 1 ∧ iter 245 2824749119432609 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 313861013270290 ↔ P 2824749119432609 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 193, value 38657. -/
theorem cell28_meet : iter 193 313861013270290 = iter 193 2824749119432609 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 1202: [1, 3, 4, 5, 9, 16, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2770066 ≠ iter k 24930593 ∧
    iter k 11084050 ≠ iter k 99756449 ∧
    iter k 22166290 ≠ iter k 199496609 ∧
    iter k 44312338 ≠ iter k 398811041 ∧
    iter k 709357330 ≠ iter k 6384215969 ∧
    iter k 90763980562 ≠ iter k 816875825057 ∧
    iter k 363045613330 ≠ iter k 3267410519969 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell9_never_meet k, cell16_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1202
