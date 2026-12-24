set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2001.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2001, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2001 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2001.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2001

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










/-- Cell 0 at j = 2001: u = 0 + 2001*2 = 4002, B = 2305234, arrivals 118/164. -/
theorem cell0_arrivals :
    iter 118 2305234 = 1 ∧ iter 164 20747105 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2305234 ↔ P 20747105 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 163, value 2. -/
theorem cell0_meet : iter 163 2305234 = iter 163 20747105 := by
  decide +kernel
/-- Cell 1 at j = 2001: u = 1 + 2001*4 = 8005, B = 4610962, arrivals 127/127. -/
theorem cell1_arrivals :
    iter 127 4610962 = 1 ∧ iter 127 41498657 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4610962 ↔ P 41498657 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 30, value 20540. -/
theorem cell1_meet : iter 30 4610962 = iter 30 41498657 := by
  decide +kernel
/-- Cell 2 at j = 2001: u = 7 + 2001*8 = 16015, B = 9224722, arrivals 139/139. -/
theorem cell2_arrivals :
    iter 139 9224722 = 1 ∧ iter 139 83022497 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9224722 ↔ P 83022497 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 53, value 70289. -/
theorem cell2_meet : iter 53 9224722 = iter 53 83022497 := by
  decide +kernel
/-- Cell 3 at j = 2001: u = 11 + 2001*16 = 32027, B = 18447634, arrivals 140/148. -/
theorem cell3_arrivals :
    iter 140 18447634 = 1 ∧ iter 148 166028705 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18447634 ↔ P 166028705 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 147, value 2. -/
theorem cell3_meet : iter 147 18447634 = iter 147 166028705 := by
  decide +kernel
/-- Cell 4 at j = 2001: u = 19 + 2001*32 = 64051, B = 36893458, arrivals 168/168. -/
theorem cell4_arrivals :
    iter 168 36893458 = 1 ∧ iter 168 332041121 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36893458 ↔ P 332041121 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 83, value 1253. -/
theorem cell4_meet : iter 83 36893458 = iter 83 332041121 := by
  decide +kernel
/-- Cell 5 at j = 2001: u = 3 + 2001*64 = 128067, B = 73766674, arrivals 126/112. -/
theorem cell5_arrivals :
    iter 126 73766674 = 1 ∧ iter 112 663900065 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 73766674 ↔ P 663900065 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 125, value 2. -/
theorem cell5_meet : iter 125 73766674 = iter 125 663900065 := by
  decide +kernel
/-- Cell 6 at j = 2001: u = 99 + 2001*128 = 256227, B = 147586834, arrivals 235/235. -/
theorem cell6_arrivals :
    iter 235 147586834 = 1 ∧ iter 235 1328281505 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 147586834 ↔ P 1328281505 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 23, value 28050077. -/
theorem cell6_meet : iter 23 147586834 = iter 23 1328281505 := by
  decide +kernel
/-- Cell 7 at j = 2001: u = 35 + 2001*256 = 512291, B = 295079698, arrivals 266/266. -/
theorem cell7_arrivals :
    iter 266 295079698 = 1 ∧ iter 266 2655717281 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 295079698 ↔ P 2655717281 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 44311934. -/
theorem cell7_meet : iter 17 295079698 = iter 17 2655717281 := by
  decide +kernel
/-- Cell 8 at j = 2001: u = 419 + 2001*512 = 1024931, B = 590360338, arrivals 172/218. -/
theorem cell8_arrivals :
    iter 172 590360338 = 1 ∧ iter 218 5313243041 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 590360338 ↔ P 5313243041 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 217, value 2. -/
theorem cell8_meet : iter 217 590360338 = iter 217 5313243041 := by
  decide +kernel
/-- Cell 9 at j = 2001: u = 675 + 2001*1024 = 2049699, B = 1180626706, arrivals 127/127. -/
theorem cell9_arrivals :
    iter 127 1180626706 = 1 ∧ iter 127 10625640353 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1180626706 ↔ P 10625640353 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 32, value 35498837. -/
theorem cell9_meet : iter 32 1180626706 = iter 32 10625640353 := by
  decide +kernel
/-- Cell 10 at j = 2001: u = 163 + 2001*2048 = 4098211, B = 2360569618, arrivals 128/174. -/
theorem cell10_arrivals :
    iter 128 2360569618 = 1 ∧ iter 174 21245126561 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2360569618 ↔ P 21245126561 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 173, value 2. -/
theorem cell10_meet : iter 173 2360569618 = iter 173 21245126561 := by
  decide +kernel
/-- Cell 11 at j = 2001: u = 1187 + 2001*4096 = 8197283, B = 4721635090, arrivals 175/202. -/
theorem cell11_arrivals :
    iter 175 4721635090 = 1 ∧ iter 202 42494715809 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4721635090 ↔ P 42494715809 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 4721635090 ≠ iter k 42494715809 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2001: u = 7331 + 2001*8192 = 16399523, B = 9446125330, arrivals 149/133. -/
theorem cell12_arrivals :
    iter 149 9446125330 = 1 ∧ iter 133 85015127969 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9446125330 ↔ P 85015127969 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 148, value 2. -/
theorem cell12_meet : iter 148 9446125330 = iter 148 85015127969 := by
  decide +kernel
/-- Cell 13 at j = 2001: u = 3235 + 2001*16384 = 32787619, B = 18885668626, arrivals 177/196. -/
theorem cell13_arrivals :
    iter 177 18885668626 = 1 ∧ iter 196 169971017633 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18885668626 ↔ P 169971017633 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 18885668626 ≠ iter k 169971017633 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2001: u = 11427 + 2001*32768 = 65580195, B = 37774192402, arrivals 197/135. -/
theorem cell14_arrivals :
    iter 197 37774192402 = 1 ∧ iter 135 339967731617 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37774192402 ↔ P 339967731617 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 196, value 2. -/
theorem cell14_meet : iter 196 37774192402 = iter 196 339967731617 := by
  decide +kernel
/-- Cell 16 at j = 2001: u = 27811 + 2001*131072 = 262302883, B = 151086460690, arrivals 153/153. -/
theorem cell16_arrivals :
    iter 153 151086460690 = 1 ∧ iter 153 1359778146209 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 151086460690 ↔ P 1359778146209 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 35, value 189284816. -/
theorem cell16_meet : iter 35 151086460690 = iter 35 1359778146209 := by
  decide +kernel
/-- Cell 17 at j = 2001: u = 224419 + 2001*262144 = 524774563, B = 302270148370, arrivals 227/227. -/
theorem cell17_arrivals :
    iter 227 302270148370 = 1 ∧ iter 227 2720431335329 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 302270148370 ↔ P 2720431335329 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 55, value 2369495. -/
theorem cell17_meet : iter 55 302270148370 = iter 55 2720431335329 := by
  decide +kernel
/-- Cell 18 at j = 2001: u = 93347 + 2001*524288 = 1049193635, B = 604335533842, arrivals 155/136. -/
theorem cell18_arrivals :
    iter 155 604335533842 = 1 ∧ iter 136 5439019804577 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 604335533842 ↔ P 5439019804577 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 604335533842 ≠ iter k 5439019804577 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2001: u = 409824419 + 2001*452984832 = 906832473251, B = 522335504592658, arrivals 144/195. -/
theorem cell28_arrivals :
    iter 144 522335504592658 = 1 ∧ iter 195 4701019541333921 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 522335504592658 ↔ P 4701019541333921 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 522335504592658 ≠ iter k 4701019541333921 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 4 opposite-parity cells at j = 2001: [11, 13, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4721635090 ≠ iter k 42494715809 ∧
    iter k 18885668626 ≠ iter k 169971017633 ∧
    iter k 604335533842 ≠ iter k 5439019804577 ∧
    iter k 522335504592658 ≠ iter k 4701019541333921 :=
  ⟨cell11_never_meet k, cell13_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2001
