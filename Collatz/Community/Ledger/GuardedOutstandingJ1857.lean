set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1857.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1857, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1857 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1857.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1857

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










/-- Cell 0 at j = 1857: u = 0 + 1857*2 = 3714, B = 2139346, arrivals 67/129. -/
theorem cell0_arrivals :
    iter 67 2139346 = 1 ∧ iter 129 19254113 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2139346 ↔ P 19254113 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 128, value 2. -/
theorem cell0_meet : iter 128 2139346 = iter 128 19254113 := by
  decide +kernel
/-- Cell 1 at j = 1857: u = 1 + 1857*4 = 7429, B = 4279186, arrivals 84/100. -/
theorem cell1_arrivals :
    iter 84 4279186 = 1 ∧ iter 100 38512673 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4279186 ↔ P 38512673 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 99, value 2. -/
theorem cell1_meet : iter 99 4279186 = iter 99 38512673 := by
  decide +kernel
/-- Cell 2 at j = 1857: u = 7 + 1857*8 = 14863, B = 8561170, arrivals 158/101. -/
theorem cell2_arrivals :
    iter 158 8561170 = 1 ∧ iter 101 77050529 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8561170 ↔ P 77050529 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 8561170 ≠ iter k 77050529 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1857: u = 11 + 1857*16 = 29723, B = 17120530, arrivals 75/102. -/
theorem cell3_arrivals :
    iter 75 17120530 = 1 ∧ iter 102 154084769 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17120530 ↔ P 154084769 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 17120530 ≠ iter k 154084769 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1857: u = 19 + 1857*32 = 59443, B = 34239250, arrivals 198/187. -/
theorem cell4_arrivals :
    iter 198 34239250 = 1 ∧ iter 187 308153249 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34239250 ↔ P 308153249 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 34239250 ≠ iter k 308153249 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1857: u = 3 + 1857*64 = 118851, B = 68458258, arrivals 88/88. -/
theorem cell5_arrivals :
    iter 88 68458258 = 1 ∧ iter 88 616124321 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 68458258 ↔ P 616124321 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 55, value 391214. -/
theorem cell5_meet : iter 55 68458258 = iter 55 616124321 := by
  decide +kernel
/-- Cell 6 at j = 1857: u = 99 + 1857*128 = 237795, B = 136970002, arrivals 143/143. -/
theorem cell6_arrivals :
    iter 143 136970002 = 1 ∧ iter 143 1232730017 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 136970002 ↔ P 1232730017 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 65, value 20639. -/
theorem cell6_meet : iter 65 136970002 = iter 65 1232730017 := by
  decide +kernel
/-- Cell 7 at j = 1857: u = 35 + 1857*256 = 475427, B = 273846034, arrivals 106/106. -/
theorem cell7_arrivals :
    iter 106 273846034 = 1 ∧ iter 106 2464614305 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 273846034 ↔ P 2464614305 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 41123288. -/
theorem cell7_meet : iter 17 273846034 = iter 17 2464614305 := by
  decide +kernel
/-- Cell 8 at j = 1857: u = 419 + 1857*512 = 951203, B = 547893010, arrivals 137/137. -/
theorem cell8_arrivals :
    iter 137 547893010 = 1 ∧ iter 137 4931037089 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 547893010 ↔ P 4931037089 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 23, value 104131514. -/
theorem cell8_meet : iter 23 547893010 = iter 23 4931037089 := by
  decide +kernel
/-- Cell 9 at j = 1857: u = 675 + 1857*1024 = 1902243, B = 1095692050, arrivals 192/192. -/
theorem cell9_arrivals :
    iter 192 1095692050 = 1 ∧ iter 192 9861228449 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1095692050 ↔ P 9861228449 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 29, value 790680872. -/
theorem cell9_meet : iter 29 1095692050 = iter 29 9861228449 := by
  decide +kernel
/-- Cell 10 at j = 1857: u = 163 + 1857*2048 = 3803299, B = 2190700306, arrivals 128/147. -/
theorem cell10_arrivals :
    iter 128 2190700306 = 1 ∧ iter 147 19716302753 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2190700306 ↔ P 19716302753 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2190700306 ≠ iter k 19716302753 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1857: u = 1187 + 1857*4096 = 7607459, B = 4381896466, arrivals 78/194. -/
theorem cell11_arrivals :
    iter 78 4381896466 = 1 ∧ iter 194 39437068193 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4381896466 ↔ P 39437068193 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 193, value 2. -/
theorem cell11_meet : iter 193 4381896466 = iter 193 39437068193 := by
  decide +kernel
/-- Cell 12 at j = 1857: u = 7331 + 1857*8192 = 15219875, B = 8766648082, arrivals 168/187. -/
theorem cell12_arrivals :
    iter 168 8766648082 = 1 ∧ iter 187 78899832737 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8766648082 ↔ P 78899832737 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 8766648082 ≠ iter k 78899832737 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1857: u = 3235 + 1857*16384 = 30428323, B = 17526714130, arrivals 80/169. -/
theorem cell13_arrivals :
    iter 80 17526714130 = 1 ∧ iter 169 157740427169 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17526714130 ↔ P 157740427169 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 17526714130 ≠ iter k 157740427169 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1857: u = 11427 + 1857*32768 = 60861603, B = 35056283410, arrivals 81/132. -/
theorem cell14_arrivals :
    iter 81 35056283410 = 1 ∧ iter 132 315506550689 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35056283410 ↔ P 315506550689 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 35056283410 ≠ iter k 315506550689 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1857: u = 27811 + 1857*131072 = 243428515, B = 140214824722, arrivals 115/172. -/
theorem cell16_arrivals :
    iter 115 140214824722 = 1 ∧ iter 172 1261933422497 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 140214824722 ↔ P 1261933422497 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 140214824722 ≠ iter k 1261933422497 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1857: u = 224419 + 1857*262144 = 487025827, B = 280526876434, arrivals 173/192. -/
theorem cell17_arrivals :
    iter 173 280526876434 = 1 ∧ iter 192 2524741887905 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 280526876434 ↔ P 2524741887905 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 280526876434 ≠ iter k 2524741887905 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1857: u = 93347 + 1857*524288 = 973696163, B = 560848989970, arrivals 136/136. -/
theorem cell18_arrivals :
    iter 136 560848989970 = 1 ∧ iter 136 5047640909729 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 560848989970 ↔ P 5047640909729 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 40, value 197619002. -/
theorem cell18_meet : iter 40 560848989970 = iter 40 5047640909729 := by
  decide +kernel
/-- Cell 28 at j = 1857: u = 409824419 + 1857*452984832 = 841602657443, B = 484763130687250, arrivals 263/160. -/
theorem cell28_arrivals :
    iter 263 484763130687250 = 1 ∧ iter 160 4362868176185249 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 484763130687250 ↔ P 4362868176185249 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 484763130687250 ≠ iter k 4362868176185249 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 10 opposite-parity cells at j = 1857: [2, 3, 4, 10, 12, 13, 14, 16, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 8561170 ≠ iter k 77050529 ∧
    iter k 17120530 ≠ iter k 154084769 ∧
    iter k 34239250 ≠ iter k 308153249 ∧
    iter k 2190700306 ≠ iter k 19716302753 ∧
    iter k 8766648082 ≠ iter k 78899832737 ∧
    iter k 17526714130 ≠ iter k 157740427169 ∧
    iter k 35056283410 ≠ iter k 315506550689 ∧
    iter k 140214824722 ≠ iter k 1261933422497 ∧
    iter k 280526876434 ≠ iter k 2524741887905 ∧
    iter k 484763130687250 ≠ iter k 4362868176185249 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell10_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k, cell16_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1857
