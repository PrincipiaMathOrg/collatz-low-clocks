set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 4169.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 4169, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 4169 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 4169.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ4169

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










/-- Cell 0 at j = 4169: u = 0 + 4169*2 = 8338, B = 4802770, arrivals 81/97. -/
theorem cell0_arrivals :
    iter 81 4802770 = 1 ∧ iter 97 43224929 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4802770 ↔ P 43224929 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 96, value 2. -/
theorem cell0_meet : iter 96 4802770 = iter 96 43224929 := by
  decide +kernel
/-- Cell 1 at j = 4169: u = 1 + 4169*4 = 16677, B = 9606034, arrivals 66/82. -/
theorem cell1_arrivals :
    iter 66 9606034 = 1 ∧ iter 82 86454305 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9606034 ↔ P 86454305 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 81, value 2. -/
theorem cell1_meet : iter 81 9606034 = iter 81 86454305 := by
  decide +kernel
/-- Cell 2 at j = 4169: u = 7 + 4169*8 = 33359, B = 19214866, arrivals 67/156. -/
theorem cell2_arrivals :
    iter 67 19214866 = 1 ∧ iter 156 172933793 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19214866 ↔ P 172933793 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 19214866 ≠ iter k 172933793 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 4169: u = 11 + 4169*16 = 66715, B = 38427922, arrivals 138/103. -/
theorem cell3_arrivals :
    iter 138 38427922 = 1 ∧ iter 103 345851297 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38427922 ↔ P 345851297 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 38427922 ≠ iter k 345851297 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 4169: u = 19 + 4169*32 = 133427, B = 76854034, arrivals 177/177. -/
theorem cell4_arrivals :
    iter 177 76854034 = 1 ∧ iter 177 691686305 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 76854034 ↔ P 691686305 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 24, value 7303367. -/
theorem cell4_meet : iter 24 76854034 = iter 24 691686305 := by
  decide +kernel
/-- Cell 5 at j = 4169: u = 3 + 4169*64 = 266819, B = 153687826, arrivals 102/140. -/
theorem cell5_arrivals :
    iter 102 153687826 = 1 ∧ iter 140 1383190433 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 153687826 ↔ P 1383190433 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 139, value 2. -/
theorem cell5_meet : iter 139 153687826 = iter 139 1383190433 := by
  decide +kernel
/-- Cell 6 at j = 4169: u = 99 + 4169*128 = 533731, B = 307429138, arrivals 160/160. -/
theorem cell6_arrivals :
    iter 160 307429138 = 1 ∧ iter 160 2766862241 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 307429138 ↔ P 2766862241 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 20, value 51937247. -/
theorem cell6_meet : iter 20 307429138 = iter 20 2766862241 := by
  decide +kernel
/-- Cell 7 at j = 4169: u = 35 + 4169*256 = 1067299, B = 614764306, arrivals 156/156. -/
theorem cell7_arrivals :
    iter 156 614764306 = 1 ∧ iter 156 5532878753 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 614764306 ↔ P 5532878753 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 92318771. -/
theorem cell7_meet : iter 17 614764306 = iter 17 5532878753 := by
  decide +kernel
/-- Cell 8 at j = 4169: u = 419 + 4169*512 = 2134947, B = 1229729554, arrivals 108/108. -/
theorem cell8_arrivals :
    iter 108 1229729554 = 1 ∧ iter 108 11067565985 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1229729554 ↔ P 11067565985 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 69250394. -/
theorem cell8_meet : iter 20 1229729554 = iter 20 11067565985 := by
  decide +kernel
/-- Cell 9 at j = 4169: u = 675 + 4169*1024 = 4269731, B = 2459365138, arrivals 144/144. -/
theorem cell9_arrivals :
    iter 144 2459365138 = 1 ∧ iter 144 22134286241 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2459365138 ↔ P 22134286241 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 21, value 69247748. -/
theorem cell9_meet : iter 21 2459365138 = iter 21 22134286241 := by
  decide +kernel
/-- Cell 10 at j = 4169: u = 163 + 4169*2048 = 8538275, B = 4918046482, arrivals 107/107. -/
theorem cell10_arrivals :
    iter 107 4918046482 = 1 ∧ iter 107 44262418337 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4918046482 ↔ P 44262418337 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 53, value 1387892. -/
theorem cell10_meet : iter 53 4918046482 = iter 53 44262418337 := by
  decide +kernel
/-- Cell 11 at j = 4169: u = 1187 + 4169*4096 = 17077411, B = 9836588818, arrivals 127/146. -/
theorem cell11_arrivals :
    iter 127 9836588818 = 1 ∧ iter 146 88529299361 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9836588818 ↔ P 88529299361 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 9836588818 ≠ iter k 88529299361 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 4169: u = 7331 + 4169*8192 = 34159779, B = 19676032786, arrivals 185/166. -/
theorem cell12_arrivals :
    iter 185 19676032786 = 1 ∧ iter 166 177084295073 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19676032786 ↔ P 177084295073 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 19676032786 ≠ iter k 177084295073 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 4169: u = 3235 + 4169*16384 = 68308131, B = 39345483538, arrivals 186/162. -/
theorem cell13_arrivals :
    iter 186 39345483538 = 1 ∧ iter 162 354109351841 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39345483538 ↔ P 354109351841 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 185, value 2. -/
theorem cell13_meet : iter 185 39345483538 = iter 185 354109351841 := by
  decide +kernel
/-- Cell 14 at j = 4169: u = 11427 + 4169*32768 = 136621219, B = 78693822226, arrivals 195/149. -/
theorem cell14_arrivals :
    iter 195 78693822226 = 1 ∧ iter 149 708244400033 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 78693822226 ↔ P 708244400033 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 194, value 2. -/
theorem cell14_meet : iter 194 78693822226 = iter 194 708244400033 := by
  decide +kernel
/-- Cell 16 at j = 4169: u = 27811 + 4169*131072 = 546466979, B = 314764979986, arrivals 181/151. -/
theorem cell16_arrivals :
    iter 181 314764979986 = 1 ∧ iter 151 2832884819873 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 314764979986 ↔ P 2832884819873 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 180, value 2. -/
theorem cell16_meet : iter 180 314764979986 = iter 180 2832884819873 := by
  decide +kernel
/-- Cell 17 at j = 4169: u = 224419 + 4169*262144 = 1093102755, B = 629627186962, arrivals 82/117. -/
theorem cell17_arrivals :
    iter 82 629627186962 = 1 ∧ iter 117 5666644682657 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 629627186962 ↔ P 5666644682657 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 629627186962 ≠ iter k 5666644682657 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 4169: u = 93347 + 4169*524288 = 2185850019, B = 1259049611026, arrivals 199/199. -/
theorem cell18_arrivals :
    iter 199 1259049611026 = 1 ∧ iter 199 11331446499233 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1259049611026 ↔ P 11331446499233 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 161, value 1721. -/
theorem cell18_meet : iter 161 1259049611026 = iter 161 11331446499233 := by
  decide +kernel
/-- Cell 28 at j = 4169: u = 409824419 + 4169*452984832 = 1888903589027, B = 1088008467279634, arrivals 307/307. -/
theorem cell28_arrivals :
    iter 307 1088008467279634 = 1 ∧ iter 307 9792076205516705 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1088008467279634 ↔ P 9792076205516705 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 41, value 1725152720555. -/
theorem cell28_meet : iter 41 1088008467279634 = iter 41 9792076205516705 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 4169: [2, 3, 11, 12, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 19214866 ≠ iter k 172933793 ∧
    iter k 38427922 ≠ iter k 345851297 ∧
    iter k 9836588818 ≠ iter k 88529299361 ∧
    iter k 19676032786 ≠ iter k 177084295073 ∧
    iter k 629627186962 ≠ iter k 5666644682657 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell11_never_meet k, cell12_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ4169
