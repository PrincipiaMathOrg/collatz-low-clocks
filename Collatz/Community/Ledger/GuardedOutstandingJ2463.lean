set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2463.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2463, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2463 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2463.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2463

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










/-- Cell 0 at j = 2463: u = 0 + 2463*2 = 4926, B = 2837458, arrivals 101/158. -/
theorem cell0_arrivals :
    iter 101 2837458 = 1 ∧ iter 158 25537121 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2837458 ↔ P 25537121 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2837458 ≠ iter k 25537121 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2463: u = 1 + 2463*4 = 9853, B = 5675410, arrivals 113/159. -/
theorem cell1_arrivals :
    iter 113 5675410 = 1 ∧ iter 159 51078689 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5675410 ↔ P 51078689 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 158, value 2. -/
theorem cell1_meet : iter 158 5675410 = iter 158 51078689 := by
  decide +kernel
/-- Cell 2 at j = 2463: u = 7 + 2463*8 = 19711, B = 11353618, arrivals 76/76. -/
theorem cell2_arrivals :
    iter 76 11353618 = 1 ∧ iter 76 102182561 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11353618 ↔ P 102182561 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 36, value 64010. -/
theorem cell2_meet : iter 36 11353618 = iter 36 102182561 := by
  decide +kernel
/-- Cell 3 at j = 2463: u = 11 + 2463*16 = 39419, B = 22705426, arrivals 180/104. -/
theorem cell3_arrivals :
    iter 180 22705426 = 1 ∧ iter 104 204348833 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22705426 ↔ P 204348833 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 179, value 2. -/
theorem cell3_meet : iter 179 22705426 = iter 179 204348833 := by
  decide +kernel
/-- Cell 4 at j = 2463: u = 19 + 2463*32 = 78835, B = 45409042, arrivals 135/135. -/
theorem cell4_arrivals :
    iter 135 45409042 = 1 ∧ iter 135 408681377 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 45409042 ↔ P 408681377 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 75, value 182. -/
theorem cell4_meet : iter 75 45409042 = iter 75 408681377 := by
  decide +kernel
/-- Cell 5 at j = 2463: u = 3 + 2463*64 = 157635, B = 90797842, arrivals 106/106. -/
theorem cell5_arrivals :
    iter 106 90797842 = 1 ∧ iter 106 817180577 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 90797842 ↔ P 817180577 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 68, value 15392. -/
theorem cell5_meet : iter 68 90797842 = iter 68 817180577 := by
  decide +kernel
/-- Cell 6 at j = 2463: u = 99 + 2463*128 = 315363, B = 181649170, arrivals 183/137. -/
theorem cell6_arrivals :
    iter 183 181649170 = 1 ∧ iter 137 1634842529 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 181649170 ↔ P 1634842529 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 182, value 2. -/
theorem cell6_meet : iter 182 181649170 = iter 182 1634842529 := by
  decide +kernel
/-- Cell 7 at j = 2463: u = 35 + 2463*256 = 630563, B = 363204370, arrivals 111/111. -/
theorem cell7_arrivals :
    iter 111 363204370 = 1 ∧ iter 111 3268839329 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 363204370 ↔ P 3268839329 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 81813260. -/
theorem cell7_meet : iter 18 363204370 = iter 18 3268839329 := by
  decide +kernel
/-- Cell 8 at j = 2463: u = 419 + 2463*512 = 1261475, B = 726609682, arrivals 185/109. -/
theorem cell8_arrivals :
    iter 185 726609682 = 1 ∧ iter 109 6539487137 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 726609682 ↔ P 6539487137 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 184, value 2. -/
theorem cell8_meet : iter 184 726609682 = iter 184 6539487137 := by
  decide +kernel
/-- Cell 9 at j = 2463: u = 675 + 2463*1024 = 2522787, B = 1453125394, arrivals 140/140. -/
theorem cell9_arrivals :
    iter 140 1453125394 = 1 ∧ iter 140 13078128545 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1453125394 ↔ P 13078128545 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 29, value 4315286. -/
theorem cell9_meet : iter 29 1453125394 = iter 29 13078128545 := by
  decide +kernel
/-- Cell 10 at j = 2463: u = 163 + 2463*2048 = 5044387, B = 2905566994, arrivals 233/233. -/
theorem cell10_arrivals :
    iter 233 2905566994 = 1 ∧ iter 233 26150102945 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2905566994 ↔ P 26150102945 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 49, value 1457711. -/
theorem cell10_meet : iter 49 2905566994 = iter 49 26150102945 := by
  decide +kernel
/-- Cell 11 at j = 2463: u = 1187 + 2463*4096 = 10089635, B = 5811629842, arrivals 169/142. -/
theorem cell11_arrivals :
    iter 169 5811629842 = 1 ∧ iter 142 52304668577 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5811629842 ↔ P 52304668577 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 5811629842 ≠ iter k 52304668577 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2463: u = 7331 + 2463*8192 = 20184227, B = 11626114834, arrivals 113/227. -/
theorem cell12_arrivals :
    iter 113 11626114834 = 1 ∧ iter 227 104635033505 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11626114834 ↔ P 104635033505 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 226, value 2. -/
theorem cell12_meet : iter 226 11626114834 = iter 226 104635033505 := by
  decide +kernel
/-- Cell 13 at j = 2463: u = 3235 + 2463*16384 = 40357027, B = 23245647634, arrivals 114/171. -/
theorem cell13_arrivals :
    iter 114 23245647634 = 1 ∧ iter 171 209210828705 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23245647634 ↔ P 209210828705 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 23245647634 ≠ iter k 209210828705 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2463: u = 11427 + 2463*32768 = 80719011, B = 46494150418, arrivals 210/191. -/
theorem cell14_arrivals :
    iter 210 46494150418 = 1 ∧ iter 191 418447353761 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 46494150418 ↔ P 418447353761 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 46494150418 ≠ iter k 418447353761 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2463: u = 27811 + 2463*131072 = 322858147, B = 185966292754, arrivals 155/120. -/
theorem cell16_arrivals :
    iter 155 185966292754 = 1 ∧ iter 120 1673696634785 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 185966292754 ↔ P 1673696634785 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 185966292754 ≠ iter k 1673696634785 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2463: u = 224419 + 2463*262144 = 645885091, B = 372029812498, arrivals 194/194. -/
theorem cell17_arrivals :
    iter 194 372029812498 = 1 ∧ iter 194 3348268312481 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 372029812498 ↔ P 3348268312481 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 128, value 47. -/
theorem cell17_meet : iter 128 372029812498 = iter 128 3348268312481 := by
  decide +kernel
/-- Cell 18 at j = 2463: u = 93347 + 2463*524288 = 1291414691, B = 743854862098, arrivals 195/171. -/
theorem cell18_arrivals :
    iter 195 743854862098 = 1 ∧ iter 171 6694693758881 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 743854862098 ↔ P 6694693758881 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 194, value 2. -/
theorem cell18_meet : iter 194 743854862098 = iter 194 6694693758881 := by
  decide +kernel
/-- Cell 28 at j = 2463: u = 409824419 + 2463*452984832 = 1116111465635, B = 642880204205842, arrivals 246/246. -/
theorem cell28_arrivals :
    iter 246 642880204205842 = 1 ∧ iter 246 5785921837852577 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 642880204205842 ↔ P 5785921837852577 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 64, value 21526291991. -/
theorem cell28_meet : iter 64 642880204205842 = iter 64 5785921837852577 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 2463: [0, 11, 13, 14, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2837458 ≠ iter k 25537121 ∧
    iter k 5811629842 ≠ iter k 52304668577 ∧
    iter k 23245647634 ≠ iter k 209210828705 ∧
    iter k 46494150418 ≠ iter k 418447353761 ∧
    iter k 185966292754 ≠ iter k 1673696634785 :=
  ⟨cell0_never_meet k, cell11_never_meet k, cell13_never_meet k, cell14_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ2463
