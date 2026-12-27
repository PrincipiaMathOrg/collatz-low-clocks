set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2838.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2838, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2838 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2838.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2838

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










/-- Cell 0 at j = 2838: u = 0 + 2838*2 = 5676, B = 3269458, arrivals 109/212. -/
theorem cell0_arrivals :
    iter 109 3269458 = 1 ∧ iter 212 29425121 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3269458 ↔ P 29425121 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3269458 ≠ iter k 29425121 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2838: u = 1 + 2838*4 = 11353, B = 6539410, arrivals 110/110. -/
theorem cell1_arrivals :
    iter 110 6539410 = 1 ∧ iter 110 58854689 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6539410 ↔ P 58854689 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 16, value 654680. -/
theorem cell1_meet : iter 16 6539410 = iter 16 58854689 := by
  decide +kernel
/-- Cell 2 at j = 2838: u = 7 + 2838*8 = 22711, B = 13081618, arrivals 111/176. -/
theorem cell2_arrivals :
    iter 111 13081618 = 1 ∧ iter 176 117734561 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13081618 ↔ P 117734561 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 13081618 ≠ iter k 117734561 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2838: u = 11 + 2838*16 = 45419, B = 26161426, arrivals 223/177. -/
theorem cell3_arrivals :
    iter 223 26161426 = 1 ∧ iter 177 235452833 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26161426 ↔ P 235452833 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 222, value 2. -/
theorem cell3_meet : iter 222 26161426 = iter 222 235452833 := by
  decide +kernel
/-- Cell 4 at j = 2838: u = 19 + 2838*32 = 90835, B = 52321042, arrivals 121/178. -/
theorem cell4_arrivals :
    iter 121 52321042 = 1 ∧ iter 178 470889377 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 52321042 ↔ P 470889377 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 52321042 ≠ iter k 470889377 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2838: u = 3 + 2838*64 = 181635, B = 104621842, arrivals 103/217. -/
theorem cell5_arrivals :
    iter 103 104621842 = 1 ∧ iter 217 941596577 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 104621842 ↔ P 941596577 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 216, value 2. -/
theorem cell5_meet : iter 216 104621842 = iter 216 941596577 := by
  decide +kernel
/-- Cell 6 at j = 2838: u = 99 + 2838*128 = 363363, B = 209297170, arrivals 104/202. -/
theorem cell6_arrivals :
    iter 104 209297170 = 1 ∧ iter 202 1883674529 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 209297170 ↔ P 1883674529 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 201, value 2. -/
theorem cell6_meet : iter 201 209297170 = iter 201 1883674529 := by
  decide +kernel
/-- Cell 7 at j = 2838: u = 35 + 2838*256 = 726563, B = 418500370, arrivals 105/78. -/
theorem cell7_arrivals :
    iter 105 418500370 = 1 ∧ iter 78 3766503329 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 418500370 ↔ P 3766503329 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 418500370 ≠ iter k 3766503329 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 2838: u = 419 + 2838*512 = 1453475, B = 837201682, arrivals 209/228. -/
theorem cell8_arrivals :
    iter 209 837201682 = 1 ∧ iter 228 7534815137 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 837201682 ↔ P 7534815137 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 837201682 ≠ iter k 7534815137 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2838: u = 675 + 2838*1024 = 2906787, B = 1674309394, arrivals 153/107. -/
theorem cell9_arrivals :
    iter 153 1674309394 = 1 ∧ iter 107 15068784545 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1674309394 ↔ P 15068784545 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 152, value 2. -/
theorem cell9_meet : iter 152 1674309394 = iter 152 15068784545 := by
  decide +kernel
/-- Cell 10 at j = 2838: u = 163 + 2838*2048 = 5812387, B = 3347934994, arrivals 222/127. -/
theorem cell10_arrivals :
    iter 222 3347934994 = 1 ∧ iter 127 30131414945 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3347934994 ↔ P 30131414945 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3347934994 ≠ iter k 30131414945 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2838: u = 1187 + 2838*4096 = 11625635, B = 6696365842, arrivals 212/212. -/
theorem cell11_arrivals :
    iter 212 6696365842 = 1 ∧ iter 212 60267292577 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6696365842 ↔ P 60267292577 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 31, value 44743313. -/
theorem cell11_meet : iter 31 6696365842 = iter 31 60267292577 := by
  decide +kernel
/-- Cell 12 at j = 2838: u = 7331 + 2838*8192 = 23256227, B = 13395586834, arrivals 129/186. -/
theorem cell12_arrivals :
    iter 129 13395586834 = 1 ∧ iter 186 120560281505 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13395586834 ↔ P 120560281505 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 13395586834 ≠ iter k 120560281505 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2838: u = 3235 + 2838*16384 = 46501027, B = 26784591634, arrivals 130/157. -/
theorem cell13_arrivals :
    iter 130 26784591634 = 1 ∧ iter 157 241061324705 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26784591634 ↔ P 241061324705 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 26784591634 ≠ iter k 241061324705 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2838: u = 11427 + 2838*32768 = 93007011, B = 53572038418, arrivals 215/161. -/
theorem cell14_arrivals :
    iter 215 53572038418 = 1 ∧ iter 161 482148345761 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 53572038418 ↔ P 482148345761 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 214, value 2. -/
theorem cell14_meet : iter 214 53572038418 = iter 214 482148345761 := by
  decide +kernel
/-- Cell 16 at j = 2838: u = 27811 + 2838*131072 = 372010147, B = 214277844754, arrivals 209/217. -/
theorem cell16_arrivals :
    iter 209 214277844754 = 1 ∧ iter 217 1928500602785 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 214277844754 ↔ P 1928500602785 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 216, value 2. -/
theorem cell16_meet : iter 216 214277844754 = iter 216 1928500602785 := by
  decide +kernel
/-- Cell 17 at j = 2838: u = 224419 + 2838*262144 = 744189091, B = 428652916498, arrivals 99/191. -/
theorem cell17_arrivals :
    iter 99 428652916498 = 1 ∧ iter 191 3857876248481 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 428652916498 ↔ P 3857876248481 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 190, value 2. -/
theorem cell17_meet : iter 190 428652916498 = iter 190 3857876248481 := by
  decide +kernel
/-- Cell 18 at j = 2838: u = 93347 + 2838*524288 = 1488022691, B = 857101070098, arrivals 154/165. -/
theorem cell18_arrivals :
    iter 154 857101070098 = 1 ∧ iter 165 7713909630881 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 857101070098 ↔ P 7713909630881 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 857101070098 ≠ iter k 7713909630881 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2838: u = 409824419 + 2838*452984832 = 1285980777635, B = 740724927917842, arrivals 167/167. -/
theorem cell28_arrivals :
    iter 167 740724927917842 = 1 ∧ iter 167 6666524351260577 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 740724927917842 ↔ P 6666524351260577 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 79, value 183929960. -/
theorem cell28_meet : iter 79 740724927917842 = iter 79 6666524351260577 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 2838: [0, 2, 4, 7, 8, 10, 12, 13, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3269458 ≠ iter k 29425121 ∧
    iter k 13081618 ≠ iter k 117734561 ∧
    iter k 52321042 ≠ iter k 470889377 ∧
    iter k 418500370 ≠ iter k 3766503329 ∧
    iter k 837201682 ≠ iter k 7534815137 ∧
    iter k 3347934994 ≠ iter k 30131414945 ∧
    iter k 13395586834 ≠ iter k 120560281505 ∧
    iter k 26784591634 ≠ iter k 241061324705 ∧
    iter k 857101070098 ≠ iter k 7713909630881 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell4_never_meet k, cell7_never_meet k, cell8_never_meet k, cell10_never_meet k, cell12_never_meet k, cell13_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2838
