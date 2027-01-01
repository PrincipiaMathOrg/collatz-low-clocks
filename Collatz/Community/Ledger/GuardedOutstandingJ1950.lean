set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1950.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1950, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1950 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1950.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1950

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










/-- Cell 0 at j = 1950: u = 0 + 1950*2 = 3900, B = 2246482, arrivals 145/75. -/
theorem cell0_arrivals :
    iter 145 2246482 = 1 ∧ iter 75 20218337 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2246482 ↔ P 20218337 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 144, value 2. -/
theorem cell0_meet : iter 144 2246482 = iter 144 20218337 := by
  decide +kernel
/-- Cell 1 at j = 1950: u = 1 + 1950*4 = 7801, B = 4493458, arrivals 146/146. -/
theorem cell1_arrivals :
    iter 146 4493458 = 1 ∧ iter 146 40441121 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4493458 ↔ P 40441121 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 37, value 38000. -/
theorem cell1_meet : iter 37 4493458 = iter 37 40441121 := by
  decide +kernel
/-- Cell 2 at j = 1950: u = 7 + 1950*8 = 15607, B = 8989714, arrivals 101/193. -/
theorem cell2_arrivals :
    iter 101 8989714 = 1 ∧ iter 193 80907425 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8989714 ↔ P 80907425 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 192, value 2. -/
theorem cell2_meet : iter 192 8989714 = iter 192 80907425 := by
  decide +kernel
/-- Cell 3 at j = 1950: u = 11 + 1950*16 = 31211, B = 17977618, arrivals 167/167. -/
theorem cell3_arrivals :
    iter 167 17977618 = 1 ∧ iter 167 161798561 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17977618 ↔ P 161798561 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 29, value 1441460. -/
theorem cell3_meet : iter 29 17977618 = iter 29 161798561 := by
  decide +kernel
/-- Cell 4 at j = 1950: u = 19 + 1950*32 = 62419, B = 35953426, arrivals 79/122. -/
theorem cell4_arrivals :
    iter 79 35953426 = 1 ∧ iter 122 323580833 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35953426 ↔ P 323580833 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 35953426 ≠ iter k 323580833 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1950: u = 3 + 1950*64 = 124803, B = 71886610, arrivals 66/180. -/
theorem cell5_arrivals :
    iter 66 71886610 = 1 ∧ iter 180 646979489 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 71886610 ↔ P 646979489 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 179, value 2. -/
theorem cell5_meet : iter 179 71886610 = iter 179 646979489 := by
  decide +kernel
/-- Cell 6 at j = 1950: u = 99 + 1950*128 = 249699, B = 143826706, arrivals 181/151. -/
theorem cell6_arrivals :
    iter 181 143826706 = 1 ∧ iter 151 1294440353 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 143826706 ↔ P 1294440353 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 180, value 2. -/
theorem cell6_meet : iter 180 143826706 = iter 180 1294440353 := by
  decide +kernel
/-- Cell 7 at j = 1950: u = 35 + 1950*256 = 499235, B = 287559442, arrivals 114/114. -/
theorem cell7_arrivals :
    iter 114 287559442 = 1 ∧ iter 114 2588034977 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 287559442 ↔ P 2588034977 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 37, value 270197. -/
theorem cell7_meet : iter 37 287559442 = iter 37 2588034977 := by
  decide +kernel
/-- Cell 8 at j = 1950: u = 419 + 1950*512 = 998819, B = 575319826, arrivals 115/115. -/
theorem cell8_arrivals :
    iter 115 575319826 = 1 ∧ iter 115 5177878433 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 575319826 ↔ P 5177878433 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 64796564. -/
theorem cell8_meet : iter 19 575319826 = iter 19 5177878433 := by
  decide +kernel
/-- Cell 9 at j = 1950: u = 675 + 1950*1024 = 1997475, B = 1150545682, arrivals 84/157. -/
theorem cell9_arrivals :
    iter 84 1150545682 = 1 ∧ iter 157 10354911137 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1150545682 ↔ P 10354911137 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1150545682 ≠ iter k 10354911137 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1950: u = 163 + 1950*2048 = 3993763, B = 2300407570, arrivals 90/128. -/
theorem cell10_arrivals :
    iter 90 2300407570 = 1 ∧ iter 128 20703668129 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2300407570 ↔ P 20703668129 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 127, value 2. -/
theorem cell10_meet : iter 127 2300407570 = iter 127 20703668129 := by
  decide +kernel
/-- Cell 11 at j = 1950: u = 1187 + 1950*4096 = 7988387, B = 4601310994, arrivals 202/202. -/
theorem cell11_arrivals :
    iter 202 4601310994 = 1 ∧ iter 202 41411798945 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4601310994 ↔ P 41411798945 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 27, value 54657281. -/
theorem cell11_meet : iter 27 4601310994 = iter 27 41411798945 := by
  decide +kernel
/-- Cell 12 at j = 1950: u = 7331 + 1950*8192 = 15981731, B = 9205477138, arrivals 160/157. -/
theorem cell12_arrivals :
    iter 160 9205477138 = 1 ∧ iter 157 82849294241 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9205477138 ↔ P 82849294241 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 9205477138 ≠ iter k 82849294241 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1950: u = 3235 + 1950*16384 = 31952035, B = 18404372242, arrivals 158/188. -/
theorem cell13_arrivals :
    iter 158 18404372242 = 1 ∧ iter 188 165639350177 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18404372242 ↔ P 165639350177 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 187, value 2. -/
theorem cell13_meet : iter 187 18404372242 = iter 187 165639350177 := by
  decide +kernel
/-- Cell 14 at j = 1950: u = 11427 + 1950*32768 = 63909027, B = 36811599634, arrivals 140/205. -/
theorem cell14_arrivals :
    iter 140 36811599634 = 1 ∧ iter 205 331304396705 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36811599634 ↔ P 331304396705 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 36811599634 ≠ iter k 331304396705 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1950: u = 27811 + 1950*131072 = 255618211, B = 147236089618, arrivals 191/207. -/
theorem cell16_arrivals :
    iter 191 147236089618 = 1 ∧ iter 207 1325124806561 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 147236089618 ↔ P 1325124806561 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 206, value 2. -/
theorem cell16_meet : iter 206 147236089618 = iter 206 1325124806561 := by
  decide +kernel
/-- Cell 17 at j = 1950: u = 224419 + 1950*262144 = 511405219, B = 294569406226, arrivals 92/124. -/
theorem cell17_arrivals :
    iter 92 294569406226 = 1 ∧ iter 124 2651124656033 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 294569406226 ↔ P 2651124656033 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 123, value 2. -/
theorem cell17_meet : iter 123 294569406226 = iter 123 2651124656033 := by
  decide +kernel
/-- Cell 18 at j = 1950: u = 93347 + 1950*524288 = 1022454947, B = 588934049554, arrivals 193/193. -/
theorem cell18_arrivals :
    iter 193 588934049554 = 1 ∧ iter 193 5300406445985 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 588934049554 ↔ P 5300406445985 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 55, value 124649570. -/
theorem cell18_meet : iter 55 588934049554 = iter 55 5300406445985 := by
  decide +kernel
/-- Cell 28 at j = 1950: u = 409824419 + 1950*452984832 = 883730246819, B = 509028622167826, arrivals 290/290. -/
theorem cell28_arrivals :
    iter 290 509028622167826 = 1 ∧ iter 290 4581257599510433 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 509028622167826 ↔ P 4581257599510433 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 163, value 379984466. -/
theorem cell28_meet : iter 163 509028622167826 = iter 163 4581257599510433 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 1950: [4, 9, 12, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 35953426 ≠ iter k 323580833 ∧
    iter k 1150545682 ≠ iter k 10354911137 ∧
    iter k 9205477138 ≠ iter k 82849294241 ∧
    iter k 36811599634 ≠ iter k 331304396705 :=
  ⟨cell4_never_meet k, cell9_never_meet k, cell12_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ1950
