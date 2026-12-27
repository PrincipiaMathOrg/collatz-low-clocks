set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2406.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2406, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2406 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2406.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2406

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










/-- Cell 0 at j = 2406: u = 0 + 2406*2 = 4812, B = 2771794, arrivals 196/196. -/
theorem cell0_arrivals :
    iter 196 2771794 = 1 ∧ iter 196 24946145 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2771794 ↔ P 24946145 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 43, value 2402966. -/
theorem cell0_meet : iter 43 2771794 = iter 43 24946145 := by
  decide +kernel
/-- Cell 1 at j = 2406: u = 1 + 2406*4 = 9625, B = 5544082, arrivals 67/124. -/
theorem cell1_arrivals :
    iter 67 5544082 = 1 ∧ iter 124 49896737 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5544082 ↔ P 49896737 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 5544082 ≠ iter k 49896737 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2406: u = 7 + 2406*8 = 19255, B = 11090962, arrivals 106/95. -/
theorem cell2_arrivals :
    iter 106 11090962 = 1 ∧ iter 95 99818657 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11090962 ↔ P 99818657 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 11090962 ≠ iter k 99818657 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2406: u = 11 + 2406*16 = 38507, B = 22180114, arrivals 153/110. -/
theorem cell3_arrivals :
    iter 153 22180114 = 1 ∧ iter 110 199621025 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22180114 ↔ P 199621025 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 22180114 ≠ iter k 199621025 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2406: u = 19 + 2406*32 = 77011, B = 44358418, arrivals 238/116. -/
theorem cell4_arrivals :
    iter 238 44358418 = 1 ∧ iter 116 399225761 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 44358418 ↔ P 399225761 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 237, value 2. -/
theorem cell4_meet : iter 237 44358418 = iter 237 399225761 := by
  decide +kernel
/-- Cell 5 at j = 2406: u = 3 + 2406*64 = 153987, B = 88696594, arrivals 128/128. -/
theorem cell5_arrivals :
    iter 128 88696594 = 1 ∧ iter 128 798269345 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 88696594 ↔ P 798269345 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 99, value 911. -/
theorem cell5_meet : iter 99 88696594 = iter 99 798269345 := by
  decide +kernel
/-- Cell 6 at j = 2406: u = 99 + 2406*128 = 308067, B = 177446674, arrivals 129/240. -/
theorem cell6_arrivals :
    iter 129 177446674 = 1 ∧ iter 240 1597020065 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 177446674 ↔ P 1597020065 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 177446674 ≠ iter k 1597020065 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2406: u = 35 + 2406*256 = 615971, B = 354799378, arrivals 157/62. -/
theorem cell7_arrivals :
    iter 157 354799378 = 1 ∧ iter 62 3193194401 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 354799378 ↔ P 3193194401 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 354799378 ≠ iter k 3193194401 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 2406: u = 419 + 2406*512 = 1232291, B = 709799698, arrivals 101/101. -/
theorem cell8_arrivals :
    iter 101 709799698 = 1 ∧ iter 101 6388197281 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 709799698 ↔ P 6388197281 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 55, value 50078. -/
theorem cell8_meet : iter 55 709799698 = iter 55 6388197281 := by
  decide +kernel
/-- Cell 9 at j = 2406: u = 675 + 2406*1024 = 2464419, B = 1419505426, arrivals 116/132. -/
theorem cell9_arrivals :
    iter 116 1419505426 = 1 ∧ iter 132 12775548833 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1419505426 ↔ P 12775548833 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 131, value 2. -/
theorem cell9_meet : iter 131 1419505426 = iter 131 12775548833 := by
  decide +kernel
/-- Cell 10 at j = 2406: u = 163 + 2406*2048 = 4927651, B = 2838327058, arrivals 133/217. -/
theorem cell10_arrivals :
    iter 133 2838327058 = 1 ∧ iter 217 25544943521 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2838327058 ↔ P 25544943521 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 216, value 2. -/
theorem cell10_meet : iter 216 2838327058 = iter 216 25544943521 := by
  decide +kernel
/-- Cell 11 at j = 2406: u = 1187 + 2406*4096 = 9856163, B = 5677149970, arrivals 77/118. -/
theorem cell11_arrivals :
    iter 77 5677149970 = 1 ∧ iter 118 51094349729 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5677149970 ↔ P 51094349729 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 5677149970 ≠ iter k 51094349729 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2406: u = 7331 + 2406*8192 = 19717283, B = 11357155090, arrivals 173/119. -/
theorem cell12_arrivals :
    iter 173 11357155090 = 1 ∧ iter 119 102214395809 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11357155090 ↔ P 102214395809 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 172, value 2. -/
theorem cell12_meet : iter 172 11357155090 = iter 172 102214395809 := by
  decide +kernel
/-- Cell 13 at j = 2406: u = 3235 + 2406*16384 = 39423139, B = 22707728146, arrivals 136/190. -/
theorem cell13_arrivals :
    iter 136 22707728146 = 1 ∧ iter 190 204369553313 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22707728146 ↔ P 204369553313 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 189, value 2. -/
theorem cell13_meet : iter 189 22707728146 = iter 189 204369553313 := by
  decide +kernel
/-- Cell 14 at j = 2406: u = 11427 + 2406*32768 = 78851235, B = 45418311442, arrivals 221/202. -/
theorem cell14_arrivals :
    iter 221 45418311442 = 1 ∧ iter 202 408764802977 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 45418311442 ↔ P 408764802977 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 45418311442 ≠ iter k 408764802977 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2406: u = 27811 + 2406*131072 = 315387043, B = 181662936850, arrivals 139/239. -/
theorem cell16_arrivals :
    iter 139 181662936850 = 1 ∧ iter 239 1634966431649 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 181662936850 ↔ P 1634966431649 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 238, value 2. -/
theorem cell16_meet : iter 238 181662936850 = iter 238 1634966431649 := by
  decide +kernel
/-- Cell 17 at j = 2406: u = 224419 + 2406*262144 = 630942883, B = 363423100690, arrivals 178/316. -/
theorem cell17_arrivals :
    iter 178 363423100690 = 1 ∧ iter 316 3270807906209 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 363423100690 ↔ P 3270807906209 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 315, value 2. -/
theorem cell17_meet : iter 315 363423100690 = iter 315 3270807906209 := by
  decide +kernel
/-- Cell 18 at j = 2406: u = 93347 + 2406*524288 = 1261530275, B = 726641438482, arrivals 125/241. -/
theorem cell18_arrivals :
    iter 125 726641438482 = 1 ∧ iter 241 6539772946337 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 726641438482 ↔ P 6539772946337 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 240, value 2. -/
theorem cell18_meet : iter 240 726641438482 = iter 240 6539772946337 := by
  decide +kernel
/-- Cell 28 at j = 2406: u = 409824419 + 2406*452984832 = 1090291330211, B = 628007806201618, arrivals 184/322. -/
theorem cell28_arrivals :
    iter 184 628007806201618 = 1 ∧ iter 322 5652070255814561 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 628007806201618 ↔ P 5652070255814561 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 321, value 2. -/
theorem cell28_meet : iter 321 628007806201618 = iter 321 5652070255814561 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 2406: [1, 2, 3, 6, 7, 11, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 5544082 ≠ iter k 49896737 ∧
    iter k 11090962 ≠ iter k 99818657 ∧
    iter k 22180114 ≠ iter k 199621025 ∧
    iter k 177446674 ≠ iter k 1597020065 ∧
    iter k 354799378 ≠ iter k 3193194401 ∧
    iter k 5677149970 ≠ iter k 51094349729 ∧
    iter k 45418311442 ≠ iter k 408764802977 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell6_never_meet k, cell7_never_meet k, cell11_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ2406
