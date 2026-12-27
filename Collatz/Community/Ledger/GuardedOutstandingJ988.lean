set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 988.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 988, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 988 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 988.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ988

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










/-- Cell 0 at j = 988: u = 0 + 988*2 = 1976, B = 1138258, arrivals 87/201. -/
theorem cell0_arrivals :
    iter 87 1138258 = 1 ∧ iter 201 10244321 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1138258 ↔ P 10244321 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 200, value 2. -/
theorem cell0_meet : iter 200 1138258 = iter 200 10244321 := by
  decide +kernel
/-- Cell 1 at j = 988: u = 1 + 988*4 = 3953, B = 2277010, arrivals 107/118. -/
theorem cell1_arrivals :
    iter 107 2277010 = 1 ∧ iter 118 20493089 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2277010 ↔ P 20493089 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 2277010 ≠ iter k 20493089 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 988: u = 7 + 988*8 = 7911, B = 4556818, arrivals 57/73. -/
theorem cell2_arrivals :
    iter 57 4556818 = 1 ∧ iter 73 41011361 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4556818 ↔ P 41011361 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 72, value 2. -/
theorem cell2_meet : iter 72 4556818 = iter 72 41011361 := by
  decide +kernel
/-- Cell 3 at j = 988: u = 11 + 988*16 = 15819, B = 9111826, arrivals 58/139. -/
theorem cell3_arrivals :
    iter 58 9111826 = 1 ∧ iter 139 82006433 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9111826 ↔ P 82006433 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 9111826 ≠ iter k 82006433 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 988: u = 19 + 988*32 = 31635, B = 18221842, arrivals 59/110. -/
theorem cell4_arrivals :
    iter 59 18221842 = 1 ∧ iter 110 163996577 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18221842 ↔ P 163996577 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 18221842 ≠ iter k 163996577 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 988: u = 3 + 988*64 = 63235, B = 36423442, arrivals 84/179. -/
theorem cell5_arrivals :
    iter 84 36423442 = 1 ∧ iter 179 327810977 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36423442 ↔ P 327810977 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 36423442 ≠ iter k 327810977 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 988: u = 99 + 988*128 = 126563, B = 72900370, arrivals 85/85. -/
theorem cell6_arrivals :
    iter 85 72900370 = 1 ∧ iter 85 656103329 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 72900370 ↔ P 656103329 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 28, value 1298936. -/
theorem cell6_meet : iter 28 72900370 = iter 28 656103329 := by
  decide +kernel
/-- Cell 7 at j = 988: u = 35 + 988*256 = 252963, B = 145706770, arrivals 94/94. -/
theorem cell7_arrivals :
    iter 94 145706770 = 1 ∧ iter 94 1311360929 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 145706770 ↔ P 1311360929 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 14587130. -/
theorem cell7_meet : iter 16 145706770 = iter 16 1311360929 := by
  decide +kernel
/-- Cell 8 at j = 988: u = 419 + 988*512 = 506275, B = 291614482, arrivals 87/125. -/
theorem cell8_arrivals :
    iter 87 291614482 = 1 ∧ iter 125 2624530337 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 291614482 ↔ P 2624530337 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 124, value 2. -/
theorem cell8_meet : iter 124 291614482 = iter 124 2624530337 := by
  decide +kernel
/-- Cell 9 at j = 988: u = 675 + 988*1024 = 1012387, B = 583134994, arrivals 107/107. -/
theorem cell9_arrivals :
    iter 107 583134994 = 1 ∧ iter 107 5248214945 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 583134994 ↔ P 5248214945 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 26, value 13853693. -/
theorem cell9_meet : iter 26 583134994 = iter 26 5248214945 := by
  decide +kernel
/-- Cell 10 at j = 988: u = 163 + 988*2048 = 2023587, B = 1165586194, arrivals 97/233. -/
theorem cell10_arrivals :
    iter 97 1165586194 = 1 ∧ iter 233 10490275745 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1165586194 ↔ P 10490275745 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 232, value 2. -/
theorem cell10_meet : iter 232 1165586194 = iter 232 10490275745 := by
  decide +kernel
/-- Cell 11 at j = 988: u = 1187 + 988*4096 = 4048035, B = 2331668242, arrivals 147/166. -/
theorem cell11_arrivals :
    iter 147 2331668242 = 1 ∧ iter 166 20985014177 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2331668242 ↔ P 20985014177 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 2331668242 ≠ iter k 20985014177 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 988: u = 7331 + 988*8192 = 8101027, B = 4666191634, arrivals 67/167. -/
theorem cell12_arrivals :
    iter 67 4666191634 = 1 ∧ iter 167 41995724705 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4666191634 ↔ P 41995724705 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 166, value 2. -/
theorem cell12_meet : iter 166 4666191634 = iter 166 41995724705 := by
  decide +kernel
/-- Cell 13 at j = 988: u = 3235 + 988*16384 = 16190627, B = 9325801234, arrivals 195/187. -/
theorem cell13_arrivals :
    iter 195 9325801234 = 1 ∧ iter 187 83932211105 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9325801234 ↔ P 83932211105 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 194, value 2. -/
theorem cell13_meet : iter 194 9325801234 = iter 194 83932211105 := by
  decide +kernel
/-- Cell 14 at j = 988: u = 11427 + 988*32768 = 32386211, B = 18654457618, arrivals 112/177. -/
theorem cell14_arrivals :
    iter 112 18654457618 = 1 ∧ iter 177 167890118561 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18654457618 ↔ P 167890118561 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 18654457618 ≠ iter k 167890118561 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 988: u = 27811 + 988*131072 = 129526947, B = 74607521554, arrivals 103/141. -/
theorem cell16_arrivals :
    iter 103 74607521554 = 1 ∧ iter 141 671467693985 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 74607521554 ↔ P 671467693985 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 140, value 2. -/
theorem cell16_meet : iter 140 74607521554 = iter 140 671467693985 := by
  decide +kernel
/-- Cell 17 at j = 988: u = 224419 + 988*262144 = 259222691, B = 149312270098, arrivals 88/245. -/
theorem cell17_arrivals :
    iter 88 149312270098 = 1 ∧ iter 245 1343810430881 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 149312270098 ↔ P 1343810430881 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 149312270098 ≠ iter k 1343810430881 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 988: u = 93347 + 988*524288 = 518089891, B = 298419777298, arrivals 89/241. -/
theorem cell18_arrivals :
    iter 89 298419777298 = 1 ∧ iter 241 2685777995681 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 298419777298 ↔ P 2685777995681 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 240, value 2. -/
theorem cell18_meet : iter 240 298419777298 = iter 240 2685777995681 := by
  decide +kernel
/-- Cell 28 at j = 988: u = 409824419 + 988*452984832 = 447958838435, B = 258024290938642, arrivals 354/151. -/
theorem cell28_arrivals :
    iter 354 258024290938642 = 1 ∧ iter 151 2322218618447777 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 258024290938642 ↔ P 2322218618447777 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 258024290938642 ≠ iter k 2322218618447777 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 988: [1, 3, 4, 5, 11, 14, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2277010 ≠ iter k 20493089 ∧
    iter k 9111826 ≠ iter k 82006433 ∧
    iter k 18221842 ≠ iter k 163996577 ∧
    iter k 36423442 ≠ iter k 327810977 ∧
    iter k 2331668242 ≠ iter k 20985014177 ∧
    iter k 18654457618 ≠ iter k 167890118561 ∧
    iter k 149312270098 ≠ iter k 1343810430881 ∧
    iter k 258024290938642 ≠ iter k 2322218618447777 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell11_never_meet k, cell14_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ988
