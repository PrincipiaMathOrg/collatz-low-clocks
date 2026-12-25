set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2264.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2264, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2264 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2264.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2264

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










/-- Cell 0 at j = 2264: u = 0 + 2264*2 = 4528, B = 2608210, arrivals 104/104. -/
theorem cell0_arrivals :
    iter 104 2608210 = 1 ∧ iter 104 23473889 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2608210 ↔ P 23473889 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 89, value 38. -/
theorem cell0_meet : iter 89 2608210 = iter 89 23473889 := by
  decide +kernel
/-- Cell 1 at j = 2264: u = 1 + 2264*4 = 9057, B = 5216914, arrivals 105/116. -/
theorem cell1_arrivals :
    iter 105 5216914 = 1 ∧ iter 116 46952225 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5216914 ↔ P 46952225 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 5216914 ≠ iter k 46952225 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2264: u = 7 + 2264*8 = 18119, B = 10436626, arrivals 106/163. -/
theorem cell2_arrivals :
    iter 106 10436626 = 1 ∧ iter 163 93929633 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10436626 ↔ P 93929633 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 10436626 ≠ iter k 93929633 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2264: u = 11 + 2264*16 = 36235, B = 20871442, arrivals 256/145. -/
theorem cell3_arrivals :
    iter 256 20871442 = 1 ∧ iter 145 187842977 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20871442 ↔ P 187842977 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 20871442 ≠ iter k 187842977 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2264: u = 19 + 2264*32 = 72467, B = 41741074, arrivals 165/154. -/
theorem cell4_arrivals :
    iter 165 41741074 = 1 ∧ iter 154 375669665 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 41741074 ↔ P 375669665 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 41741074 ≠ iter k 375669665 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2264: u = 3 + 2264*64 = 144899, B = 83461906, arrivals 139/128. -/
theorem cell5_arrivals :
    iter 139 83461906 = 1 ∧ iter 128 751157153 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 83461906 ↔ P 751157153 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 83461906 ≠ iter k 751157153 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2264: u = 99 + 2264*128 = 289891, B = 166977298, arrivals 167/167. -/
theorem cell6_arrivals :
    iter 167 166977298 = 1 ∧ iter 167 1502795681 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 166977298 ↔ P 1502795681 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 90, value 1196. -/
theorem cell6_meet : iter 90 166977298 = iter 90 1502795681 := by
  decide +kernel
/-- Cell 7 at j = 2264: u = 35 + 2264*256 = 579619, B = 333860626, arrivals 130/130. -/
theorem cell7_arrivals :
    iter 130 333860626 = 1 ∧ iter 130 3004745633 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 333860626 ↔ P 3004745633 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 33423761. -/
theorem cell7_meet : iter 16 333860626 = iter 16 3004745633 := by
  decide +kernel
/-- Cell 8 at j = 2264: u = 419 + 2264*512 = 1159587, B = 667922194, arrivals 131/131. -/
theorem cell8_arrivals :
    iter 131 667922194 = 1 ∧ iter 131 6011299745 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 667922194 ↔ P 6011299745 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 50150729. -/
theorem cell8_meet : iter 18 667922194 = iter 18 6011299745 := by
  decide +kernel
/-- Cell 9 at j = 2264: u = 675 + 2264*1024 = 2319011, B = 1335750418, arrivals 113/113. -/
theorem cell9_arrivals :
    iter 113 1335750418 = 1 ∧ iter 113 12021753761 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1335750418 ↔ P 12021753761 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 56, value 15707. -/
theorem cell9_meet : iter 56 1335750418 = iter 56 12021753761 := by
  decide +kernel
/-- Cell 10 at j = 2264: u = 163 + 2264*2048 = 4636835, B = 2670817042, arrivals 114/171. -/
theorem cell10_arrivals :
    iter 114 2670817042 = 1 ∧ iter 171 24037353377 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2670817042 ↔ P 24037353377 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2670817042 ≠ iter k 24037353377 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2264: u = 1187 + 2264*4096 = 9274531, B = 5342129938, arrivals 210/210. -/
theorem cell11_arrivals :
    iter 210 5342129938 = 1 ∧ iter 210 48079169441 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5342129938 ↔ P 48079169441 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 33, value 26771006. -/
theorem cell11_meet : iter 33 5342129938 = iter 33 48079169441 := by
  decide +kernel
/-- Cell 12 at j = 2264: u = 7331 + 2264*8192 = 18554019, B = 10687115026, arrivals 78/192. -/
theorem cell12_arrivals :
    iter 78 10687115026 = 1 ∧ iter 192 96184035233 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10687115026 ↔ P 96184035233 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 191, value 2. -/
theorem cell12_meet : iter 191 10687115026 = iter 191 96184035233 := by
  decide +kernel
/-- Cell 13 at j = 2264: u = 3235 + 2264*16384 = 37096611, B = 21367648018, arrivals 166/174. -/
theorem cell13_arrivals :
    iter 166 21367648018 = 1 ∧ iter 174 192308832161 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21367648018 ↔ P 192308832161 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 173, value 2. -/
theorem cell13_meet : iter 173 21367648018 = iter 173 192308832161 := by
  decide +kernel
/-- Cell 14 at j = 2264: u = 11427 + 2264*32768 = 74198179, B = 42738151186, arrivals 202/164. -/
theorem cell14_arrivals :
    iter 202 42738151186 = 1 ∧ iter 164 384643360673 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 42738151186 ↔ P 384643360673 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 201, value 2. -/
theorem cell14_meet : iter 201 42738151186 = iter 201 384643360673 := by
  decide +kernel
/-- Cell 16 at j = 2264: u = 27811 + 2264*131072 = 296774819, B = 170942295826, arrivals 242/177. -/
theorem cell16_arrivals :
    iter 242 170942295826 = 1 ∧ iter 177 1538480662433 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 170942295826 ↔ P 1538480662433 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 170942295826 ≠ iter k 1538480662433 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2264: u = 224419 + 2264*262144 = 593718435, B = 341981818642, arrivals 121/167. -/
theorem cell17_arrivals :
    iter 121 341981818642 = 1 ∧ iter 167 3077836367777 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 341981818642 ↔ P 3077836367777 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 166, value 2. -/
theorem cell17_meet : iter 166 341981818642 = iter 166 3077836367777 := by
  decide +kernel
/-- Cell 18 at j = 2264: u = 93347 + 2264*524288 = 1187081379, B = 683758874386, arrivals 206/122. -/
theorem cell18_arrivals :
    iter 206 683758874386 = 1 ∧ iter 122 6153829869473 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 683758874386 ↔ P 6153829869473 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 205, value 2. -/
theorem cell18_meet : iter 205 683758874386 = iter 205 6153829869473 := by
  decide +kernel
/-- Cell 28 at j = 2264: u = 409824419 + 2264*452984832 = 1025967484067, B = 590957270822674, arrivals 230/230. -/
theorem cell28_arrivals :
    iter 230 590957270822674 = 1 ∧ iter 230 5318615437404065 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 590957270822674 ↔ P 5318615437404065 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 42, value 468512688161. -/
theorem cell28_meet : iter 42 590957270822674 = iter 42 5318615437404065 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 2264: [1, 2, 3, 4, 5, 10, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 5216914 ≠ iter k 46952225 ∧
    iter k 10436626 ≠ iter k 93929633 ∧
    iter k 20871442 ≠ iter k 187842977 ∧
    iter k 41741074 ≠ iter k 375669665 ∧
    iter k 83461906 ≠ iter k 751157153 ∧
    iter k 2670817042 ≠ iter k 24037353377 ∧
    iter k 170942295826 ≠ iter k 1538480662433 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell10_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ2264
