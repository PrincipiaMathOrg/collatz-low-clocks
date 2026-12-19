set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 238.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 238, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 238 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 238.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ238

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










/-- Cell 0 at j = 238: u = 0 + 238*2 = 476, B = 274258, arrivals 96/77. -/
theorem cell0_arrivals :
    iter 96 274258 = 1 ∧ iter 77 2468321 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 274258 ↔ P 2468321 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 274258 ≠ iter k 2468321 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 238: u = 1 + 238*4 = 953, B = 549010, arrivals 81/116. -/
theorem cell1_arrivals :
    iter 81 549010 = 1 ∧ iter 116 4941089 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 549010 ↔ P 4941089 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 549010 ≠ iter k 4941089 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 238: u = 7 + 238*8 = 1911, B = 1100818, arrivals 155/136. -/
theorem cell2_arrivals :
    iter 155 1100818 = 1 ∧ iter 136 9907361 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1100818 ↔ P 9907361 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 1100818 ≠ iter k 9907361 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 238: u = 11 + 238*16 = 3819, B = 2199826, arrivals 64/99. -/
theorem cell3_arrivals :
    iter 64 2199826 = 1 ∧ iter 99 19798433 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2199826 ↔ P 19798433 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 2199826 ≠ iter k 19798433 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 238: u = 19 + 238*32 = 7635, B = 4397842, arrivals 138/119. -/
theorem cell4_arrivals :
    iter 138 4397842 = 1 ∧ iter 119 39580577 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4397842 ↔ P 39580577 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 4397842 ≠ iter k 39580577 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 238: u = 3 + 238*64 = 15235, B = 8775442, arrivals 82/139. -/
theorem cell5_arrivals :
    iter 82 8775442 = 1 ∧ iter 139 78978977 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8775442 ↔ P 78978977 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 8775442 ≠ iter k 78978977 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 238: u = 99 + 238*128 = 30563, B = 17604370, arrivals 159/159. -/
theorem cell6_arrivals :
    iter 159 17604370 = 1 ∧ iter 159 158439329 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17604370 ↔ P 158439329 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 99, value 182. -/
theorem cell6_meet : iter 99 17604370 = iter 99 158439329 := by
  decide +kernel
/-- Cell 7 at j = 238: u = 35 + 238*256 = 60963, B = 35114770, arrivals 122/68. -/
theorem cell7_arrivals :
    iter 122 35114770 = 1 ∧ iter 68 316032929 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35114770 ↔ P 316032929 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 121, value 2. -/
theorem cell7_meet : iter 121 35114770 = iter 121 316032929 := by
  decide +kernel
/-- Cell 8 at j = 238: u = 419 + 238*512 = 122275, B = 70430482, arrivals 142/142. -/
theorem cell8_arrivals :
    iter 142 70430482 = 1 ∧ iter 142 633874337 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 70430482 ↔ P 633874337 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 7932377. -/
theorem cell8_meet : iter 19 70430482 = iter 19 633874337 := by
  decide +kernel
/-- Cell 9 at j = 238: u = 675 + 238*1024 = 244387, B = 140766994, arrivals 132/208. -/
theorem cell9_arrivals :
    iter 132 140766994 = 1 ∧ iter 208 1266902945 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 140766994 ↔ P 1266902945 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 207, value 2. -/
theorem cell9_meet : iter 207 140766994 = iter 207 1266902945 := by
  decide +kernel
/-- Cell 10 at j = 238: u = 163 + 238*2048 = 487587, B = 280850194, arrivals 106/182. -/
theorem cell10_arrivals :
    iter 106 280850194 = 1 ∧ iter 182 2527651745 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 280850194 ↔ P 2527651745 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 181, value 2. -/
theorem cell10_meet : iter 181 280850194 = iter 181 2527651745 := by
  decide +kernel
/-- Cell 11 at j = 238: u = 1187 + 238*4096 = 976035, B = 562196242, arrivals 121/153. -/
theorem cell11_arrivals :
    iter 121 562196242 = 1 ∧ iter 153 5059766177 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 562196242 ↔ P 5059766177 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 152, value 2. -/
theorem cell11_meet : iter 152 562196242 = iter 152 5059766177 := by
  decide +kernel
/-- Cell 12 at j = 238: u = 7331 + 238*8192 = 1957027, B = 1127247634, arrivals 108/108. -/
theorem cell12_arrivals :
    iter 108 1127247634 = 1 ∧ iter 108 10145228705 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1127247634 ↔ P 10145228705 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 38, value 58844. -/
theorem cell12_meet : iter 38 1127247634 = iter 38 10145228705 := by
  decide +kernel
/-- Cell 13 at j = 238: u = 3235 + 238*16384 = 3902627, B = 2247913234, arrivals 109/109. -/
theorem cell13_arrivals :
    iter 109 2247913234 = 1 ∧ iter 109 20231219105 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2247913234 ↔ P 20231219105 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 85, value 236. -/
theorem cell13_meet : iter 85 2247913234 = iter 85 20231219105 := by
  decide +kernel
/-- Cell 14 at j = 238: u = 11427 + 238*32768 = 7810211, B = 4498681618, arrivals 140/194. -/
theorem cell14_arrivals :
    iter 140 4498681618 = 1 ∧ iter 194 40488134561 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4498681618 ↔ P 40488134561 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 193, value 2. -/
theorem cell14_meet : iter 193 4498681618 = iter 193 40488134561 := by
  decide +kernel
/-- Cell 16 at j = 238: u = 27811 + 238*131072 = 31222947, B = 17984417554, arrivals 234/226. -/
theorem cell16_arrivals :
    iter 234 17984417554 = 1 ∧ iter 226 161859757985 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17984417554 ↔ P 161859757985 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 233, value 2. -/
theorem cell16_meet : iter 233 17984417554 = iter 233 161859757985 := by
  decide +kernel
/-- Cell 17 at j = 238: u = 224419 + 238*262144 = 62614691, B = 36066062098, arrivals 124/170. -/
theorem cell17_arrivals :
    iter 124 36066062098 = 1 ∧ iter 170 324594558881 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36066062098 ↔ P 324594558881 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 169, value 2. -/
theorem cell17_meet : iter 169 36066062098 = iter 169 324594558881 := by
  decide +kernel
/-- Cell 18 at j = 238: u = 93347 + 238*524288 = 124873891, B = 71927361298, arrivals 95/217. -/
theorem cell18_arrivals :
    iter 95 71927361298 = 1 ∧ iter 217 647346251681 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 71927361298 ↔ P 647346251681 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 216, value 2. -/
theorem cell18_meet : iter 216 71927361298 = iter 216 647346251681 := by
  decide +kernel
/-- Cell 28 at j = 238: u = 409824419 + 238*452984832 = 108220214435, B = 62334843514642, arrivals 203/230. -/
theorem cell28_arrivals :
    iter 203 62334843514642 = 1 ∧ iter 230 561013591631777 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 62334843514642 ↔ P 561013591631777 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 62334843514642 ≠ iter k 561013591631777 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 238: [0, 1, 2, 3, 4, 5, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 274258 ≠ iter k 2468321 ∧
    iter k 549010 ≠ iter k 4941089 ∧
    iter k 1100818 ≠ iter k 9907361 ∧
    iter k 2199826 ≠ iter k 19798433 ∧
    iter k 4397842 ≠ iter k 39580577 ∧
    iter k 8775442 ≠ iter k 78978977 ∧
    iter k 62334843514642 ≠ iter k 561013591631777 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ238
