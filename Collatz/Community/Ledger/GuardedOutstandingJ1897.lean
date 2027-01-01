set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1897.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1897, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1897 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1897.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1897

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










/-- Cell 0 at j = 1897: u = 0 + 1897*2 = 3794, B = 2185426, arrivals 183/129. -/
theorem cell0_arrivals :
    iter 183 2185426 = 1 ∧ iter 129 19668833 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2185426 ↔ P 19668833 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 182, value 2. -/
theorem cell0_meet : iter 182 2185426 = iter 182 19668833 := by
  decide +kernel
/-- Cell 1 at j = 1897: u = 1 + 1897*4 = 7589, B = 4371346, arrivals 65/138. -/
theorem cell1_arrivals :
    iter 65 4371346 = 1 ∧ iter 138 39342113 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4371346 ↔ P 39342113 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 4371346 ≠ iter k 39342113 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1897: u = 7 + 1897*8 = 15183, B = 8745490, arrivals 139/139. -/
theorem cell2_arrivals :
    iter 139 8745490 = 1 ∧ iter 139 78709409 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8745490 ↔ P 78709409 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 50, value 19745. -/
theorem cell2_meet : iter 50 8745490 = iter 50 78709409 := by
  decide +kernel
/-- Cell 3 at j = 1897: u = 11 + 1897*16 = 30363, B = 17489170, arrivals 197/216. -/
theorem cell3_arrivals :
    iter 197 17489170 = 1 ∧ iter 216 157402529 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17489170 ↔ P 157402529 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 17489170 ≠ iter k 157402529 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1897: u = 19 + 1897*32 = 60723, B = 34976530, arrivals 103/187. -/
theorem cell4_arrivals :
    iter 103 34976530 = 1 ∧ iter 187 314788769 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34976530 ↔ P 314788769 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 186, value 2. -/
theorem cell4_meet : iter 186 34976530 = iter 186 314788769 := by
  decide +kernel
/-- Cell 5 at j = 1897: u = 3 + 1897*64 = 121411, B = 69932818, arrivals 104/142. -/
theorem cell5_arrivals :
    iter 104 69932818 = 1 ∧ iter 142 629395361 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 69932818 ↔ P 629395361 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 141, value 2. -/
theorem cell5_meet : iter 141 69932818 = iter 141 629395361 := by
  decide +kernel
/-- Cell 6 at j = 1897: u = 99 + 1897*128 = 242915, B = 139919122, arrivals 151/151. -/
theorem cell6_arrivals :
    iter 151 139919122 = 1 ∧ iter 151 1259272097 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 139919122 ↔ P 1259272097 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 23, value 79778297. -/
theorem cell6_meet : iter 23 139919122 = iter 23 1259272097 := by
  decide +kernel
/-- Cell 7 at j = 1897: u = 35 + 1897*256 = 485667, B = 279744274, arrivals 220/220. -/
theorem cell7_arrivals :
    iter 220 279744274 = 1 ∧ iter 220 2517698465 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 279744274 ↔ P 2517698465 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 42009023. -/
theorem cell7_meet : iter 17 279744274 = iter 17 2517698465 := by
  decide +kernel
/-- Cell 8 at j = 1897: u = 419 + 1897*512 = 971683, B = 559689490, arrivals 72/72. -/
theorem cell8_arrivals :
    iter 72 559689490 = 1 ∧ iter 72 5037205409 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 559689490 ↔ P 5037205409 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 31518083. -/
theorem cell8_meet : iter 20 559689490 = iter 20 5037205409 := by
  decide +kernel
/-- Cell 9 at j = 1897: u = 675 + 1897*1024 = 1943203, B = 1119285010, arrivals 108/108. -/
theorem cell9_arrivals :
    iter 108 1119285010 = 1 ∧ iter 108 10073565089 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1119285010 ↔ P 10073565089 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 21, value 31515437. -/
theorem cell9_meet : iter 21 1119285010 = iter 21 10073565089 := by
  decide +kernel
/-- Cell 10 at j = 1897: u = 163 + 1897*2048 = 3885219, B = 2237886226, arrivals 123/123. -/
theorem cell10_arrivals :
    iter 123 2237886226 = 1 ∧ iter 123 20140976033 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2237886226 ↔ P 20140976033 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 30, value 9968636. -/
theorem cell10_meet : iter 30 2237886226 = iter 30 20140976033 := by
  decide +kernel
/-- Cell 11 at j = 1897: u = 1187 + 1897*4096 = 7771299, B = 4476268306, arrivals 102/140. -/
theorem cell11_arrivals :
    iter 102 4476268306 = 1 ∧ iter 140 40286414753 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4476268306 ↔ P 40286414753 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 139, value 2. -/
theorem cell11_meet : iter 139 4476268306 = iter 139 40286414753 := by
  decide +kernel
/-- Cell 12 at j = 1897: u = 7331 + 1897*8192 = 15547555, B = 8955391762, arrivals 125/157. -/
theorem cell12_arrivals :
    iter 125 8955391762 = 1 ∧ iter 157 80598525857 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8955391762 ↔ P 80598525857 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 156, value 2. -/
theorem cell12_meet : iter 156 8955391762 = iter 156 80598525857 := by
  decide +kernel
/-- Cell 13 at j = 1897: u = 3235 + 1897*16384 = 31083683, B = 17904201490, arrivals 150/234. -/
theorem cell13_arrivals :
    iter 150 17904201490 = 1 ∧ iter 234 161137813409 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17904201490 ↔ P 161137813409 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 233, value 2. -/
theorem cell13_meet : iter 233 17904201490 = iter 233 161137813409 := by
  decide +kernel
/-- Cell 14 at j = 1897: u = 11427 + 1897*32768 = 62172323, B = 35811258130, arrivals 105/151. -/
theorem cell14_arrivals :
    iter 105 35811258130 = 1 ∧ iter 151 322301323169 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35811258130 ↔ P 322301323169 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 150, value 2. -/
theorem cell14_meet : iter 150 35811258130 = iter 150 322301323169 := by
  decide +kernel
/-- Cell 16 at j = 1897: u = 27811 + 1897*131072 = 248671395, B = 143234723602, arrivals 199/218. -/
theorem cell16_arrivals :
    iter 199 143234723602 = 1 ∧ iter 218 1289112512417 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 143234723602 ↔ P 1289112512417 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 143234723602 ≠ iter k 1289112512417 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1897: u = 224419 + 1897*262144 = 497511587, B = 286566674194, arrivals 146/200. -/
theorem cell17_arrivals :
    iter 146 286566674194 = 1 ∧ iter 200 2579100067745 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 286566674194 ↔ P 2579100067745 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 199, value 2. -/
theorem cell17_meet : iter 199 286566674194 = iter 199 2579100067745 := by
  decide +kernel
/-- Cell 18 at j = 1897: u = 93347 + 1897*524288 = 994667683, B = 572928585490, arrivals 136/147. -/
theorem cell18_arrivals :
    iter 136 572928585490 = 1 ∧ iter 147 5156357269409 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 572928585490 ↔ P 5156357269409 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 572928585490 ≠ iter k 5156357269409 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1897: u = 409824419 + 1897*452984832 = 859722050723, B = 495199901216530, arrivals 179/179. -/
theorem cell28_arrivals :
    iter 179 495199901216530 = 1 ∧ iter 179 4456799110948769 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 495199901216530 ↔ P 4456799110948769 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 43, value 21810886652. -/
theorem cell28_meet : iter 43 495199901216530 = iter 43 4456799110948769 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 1897: [1, 3, 16, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4371346 ≠ iter k 39342113 ∧
    iter k 17489170 ≠ iter k 157402529 ∧
    iter k 143234723602 ≠ iter k 1289112512417 ∧
    iter k 572928585490 ≠ iter k 5156357269409 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell16_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1897
