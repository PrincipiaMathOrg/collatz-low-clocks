set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1863.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1863, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1863 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1863.  For the 11 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1863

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










/-- Cell 0 at j = 1863: u = 0 + 1863*2 = 3726, B = 2146258, arrivals 91/91. -/
theorem cell0_arrivals :
    iter 91 2146258 = 1 ∧ iter 91 19316321 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2146258 ↔ P 19316321 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 50, value 14537. -/
theorem cell0_meet : iter 50 2146258 = iter 50 19316321 := by
  decide +kernel
/-- Cell 1 at j = 1863: u = 1 + 1863*4 = 7453, B = 4293010, arrivals 38/157. -/
theorem cell1_arrivals :
    iter 38 4293010 = 1 ∧ iter 157 38637089 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4293010 ↔ P 38637089 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 4293010 ≠ iter k 38637089 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1863: u = 7 + 1863*8 = 14911, B = 8588818, arrivals 158/158. -/
theorem cell2_arrivals :
    iter 158 8588818 = 1 ∧ iter 158 77299361 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8588818 ↔ P 77299361 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 152, value 20. -/
theorem cell2_meet : iter 152 8588818 = iter 152 77299361 := by
  decide +kernel
/-- Cell 3 at j = 1863: u = 11 + 1863*16 = 29819, B = 17175826, arrivals 86/159. -/
theorem cell3_arrivals :
    iter 86 17175826 = 1 ∧ iter 159 154582433 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17175826 ↔ P 154582433 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 17175826 ≠ iter k 154582433 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1863: u = 19 + 1863*32 = 59635, B = 34349842, arrivals 95/106. -/
theorem cell4_arrivals :
    iter 95 34349842 = 1 ∧ iter 106 309148577 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34349842 ↔ P 309148577 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 34349842 ≠ iter k 309148577 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1863: u = 3 + 1863*64 = 119235, B = 68679442, arrivals 123/123. -/
theorem cell5_arrivals :
    iter 123 68679442 = 1 ∧ iter 123 618114977 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 68679442 ↔ P 618114977 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 30, value 8260157. -/
theorem cell5_meet : iter 30 68679442 = iter 30 618114977 := by
  decide +kernel
/-- Cell 6 at j = 1863: u = 99 + 1863*128 = 238563, B = 137412370, arrivals 143/200. -/
theorem cell6_arrivals :
    iter 143 137412370 = 1 ∧ iter 200 1236711329 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 137412370 ↔ P 1236711329 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 137412370 ≠ iter k 1236711329 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1863: u = 35 + 1863*256 = 476963, B = 274730770, arrivals 144/109. -/
theorem cell7_arrivals :
    iter 144 274730770 = 1 ∧ iter 109 2472576929 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 274730770 ↔ P 2472576929 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 274730770 ≠ iter k 2472576929 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 1863: u = 419 + 1863*512 = 954275, B = 549662482, arrivals 164/137. -/
theorem cell8_arrivals :
    iter 164 549662482 = 1 ∧ iter 137 4946962337 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 549662482 ↔ P 4946962337 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 549662482 ≠ iter k 4946962337 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1863: u = 675 + 1863*1024 = 1908387, B = 1099230994, arrivals 211/211. -/
theorem cell9_arrivals :
    iter 211 1099230994 = 1 ∧ iter 211 9893078945 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1099230994 ↔ P 9893078945 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 50, value 67004759. -/
theorem cell9_meet : iter 50 1099230994 = iter 50 9893078945 := by
  decide +kernel
/-- Cell 10 at j = 1863: u = 163 + 1863*2048 = 3815587, B = 2197778194, arrivals 147/150. -/
theorem cell10_arrivals :
    iter 147 2197778194 = 1 ∧ iter 150 19780003745 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2197778194 ↔ P 19780003745 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2197778194 ≠ iter k 19780003745 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1863: u = 1187 + 1863*4096 = 7632035, B = 4396052242, arrivals 94/186. -/
theorem cell11_arrivals :
    iter 94 4396052242 = 1 ∧ iter 186 39564470177 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4396052242 ↔ P 39564470177 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 185, value 2. -/
theorem cell11_meet : iter 185 4396052242 = iter 185 39564470177 := by
  decide +kernel
/-- Cell 12 at j = 1863: u = 7331 + 1863*8192 = 15269027, B = 8794959634, arrivals 206/225. -/
theorem cell12_arrivals :
    iter 206 8794959634 = 1 ∧ iter 225 79154636705 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8794959634 ↔ P 79154636705 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 8794959634 ≠ iter k 79154636705 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1863: u = 3235 + 1863*16384 = 30526627, B = 17583337234, arrivals 161/161. -/
theorem cell13_arrivals :
    iter 161 17583337234 = 1 ∧ iter 161 158250035105 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17583337234 ↔ P 158250035105 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 95, value 3935. -/
theorem cell13_meet : iter 95 17583337234 = iter 95 158250035105 := by
  decide +kernel
/-- Cell 14 at j = 1863: u = 11427 + 1863*32768 = 61058211, B = 35169529618, arrivals 113/151. -/
theorem cell14_arrivals :
    iter 113 35169529618 = 1 ∧ iter 151 316525766561 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35169529618 ↔ P 316525766561 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 150, value 2. -/
theorem cell14_meet : iter 150 35169529618 = iter 150 316525766561 := by
  decide +kernel
/-- Cell 16 at j = 1863: u = 27811 + 1863*131072 = 244214947, B = 140667809554, arrivals 237/164. -/
theorem cell16_arrivals :
    iter 237 140667809554 = 1 ∧ iter 164 1266010285985 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 140667809554 ↔ P 1266010285985 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 140667809554 ≠ iter k 1266010285985 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1863: u = 224419 + 1863*262144 = 488598691, B = 281432846098, arrivals 154/219. -/
theorem cell17_arrivals :
    iter 154 281432846098 = 1 ∧ iter 219 2532895614881 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 281432846098 ↔ P 2532895614881 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 281432846098 ≠ iter k 2532895614881 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1863: u = 93347 + 1863*524288 = 976841891, B = 562660929298, arrivals 212/117. -/
theorem cell18_arrivals :
    iter 212 562660929298 = 1 ∧ iter 117 5063948363681 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 562660929298 ↔ P 5063948363681 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 562660929298 ≠ iter k 5063948363681 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1863: u = 409824419 + 1863*452984832 = 844320566435, B = 486328646266642, arrivals 152/244. -/
theorem cell28_arrivals :
    iter 152 486328646266642 = 1 ∧ iter 244 4376957816399777 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 486328646266642 ↔ P 4376957816399777 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 243, value 2. -/
theorem cell28_meet : iter 243 486328646266642 = iter 243 4376957816399777 := by
  decide +kernel
/-- The 11 opposite-parity cells at j = 1863: [1, 3, 4, 6, 7, 8, 10, 12, 16, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4293010 ≠ iter k 38637089 ∧
    iter k 17175826 ≠ iter k 154582433 ∧
    iter k 34349842 ≠ iter k 309148577 ∧
    iter k 137412370 ≠ iter k 1236711329 ∧
    iter k 274730770 ≠ iter k 2472576929 ∧
    iter k 549662482 ≠ iter k 4946962337 ∧
    iter k 2197778194 ≠ iter k 19780003745 ∧
    iter k 8794959634 ≠ iter k 79154636705 ∧
    iter k 140667809554 ≠ iter k 1266010285985 ∧
    iter k 281432846098 ≠ iter k 2532895614881 ∧
    iter k 562660929298 ≠ iter k 5063948363681 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell4_never_meet k, cell6_never_meet k, cell7_never_meet k, cell8_never_meet k, cell10_never_meet k, cell12_never_meet k, cell16_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1863
