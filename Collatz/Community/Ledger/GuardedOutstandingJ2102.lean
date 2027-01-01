set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2102.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2102, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2102 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2102.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2102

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










/-- Cell 0 at j = 2102: u = 0 + 2102*2 = 4204, B = 2421586, arrivals 77/115. -/
theorem cell0_arrivals :
    iter 77 2421586 = 1 ∧ iter 115 21794273 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2421586 ↔ P 21794273 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 114, value 2. -/
theorem cell0_meet : iter 114 2421586 = iter 114 21794273 := by
  decide +kernel
/-- Cell 1 at j = 2102: u = 1 + 2102*4 = 8409, B = 4843666, arrivals 78/200. -/
theorem cell1_arrivals :
    iter 78 4843666 = 1 ∧ iter 200 43592993 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4843666 ↔ P 43592993 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 199, value 2. -/
theorem cell1_meet : iter 199 4843666 = iter 199 43592993 := by
  decide +kernel
/-- Cell 2 at j = 2102: u = 7 + 2102*8 = 16823, B = 9690130, arrivals 136/136. -/
theorem cell2_arrivals :
    iter 136 9690130 = 1 ∧ iter 136 87211169 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9690130 ↔ P 87211169 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 130, value 20. -/
theorem cell2_meet : iter 130 9690130 = iter 130 87211169 := by
  decide +kernel
/-- Cell 3 at j = 2102: u = 11 + 2102*16 = 33643, B = 19378450, arrivals 137/110. -/
theorem cell3_arrivals :
    iter 137 19378450 = 1 ∧ iter 110 174406049 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19378450 ↔ P 174406049 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 19378450 ≠ iter k 174406049 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2102: u = 19 + 2102*32 = 67283, B = 38755090, arrivals 157/195. -/
theorem cell4_arrivals :
    iter 157 38755090 = 1 ∧ iter 195 348795809 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38755090 ↔ P 348795809 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 194, value 2. -/
theorem cell4_meet : iter 194 38755090 = iter 194 348795809 := by
  decide +kernel
/-- Cell 5 at j = 2102: u = 3 + 2102*64 = 134531, B = 77489938, arrivals 150/196. -/
theorem cell5_arrivals :
    iter 150 77489938 = 1 ∧ iter 196 697409441 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 77489938 ↔ P 697409441 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 195, value 2. -/
theorem cell5_meet : iter 195 77489938 = iter 195 697409441 := by
  decide +kernel
/-- Cell 6 at j = 2102: u = 99 + 2102*128 = 269155, B = 155033362, arrivals 113/121. -/
theorem cell6_arrivals :
    iter 113 155033362 = 1 ∧ iter 121 1395300257 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 155033362 ↔ P 1395300257 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 120, value 2. -/
theorem cell6_meet : iter 120 155033362 = iter 120 1395300257 := by
  decide +kernel
/-- Cell 7 at j = 2102: u = 35 + 2102*256 = 538147, B = 309972754, arrivals 225/198. -/
theorem cell7_arrivals :
    iter 225 309972754 = 1 ∧ iter 198 2789754785 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 309972754 ↔ P 2789754785 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 309972754 ≠ iter k 2789754785 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 2102: u = 419 + 2102*512 = 1076643, B = 620146450, arrivals 137/226. -/
theorem cell8_arrivals :
    iter 137 620146450 = 1 ∧ iter 226 5581318049 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 620146450 ↔ P 5581318049 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 620146450 ≠ iter k 5581318049 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2102: u = 675 + 2102*1024 = 2153123, B = 1240198930, arrivals 200/200. -/
theorem cell9_arrivals :
    iter 200 1240198930 = 1 ∧ iter 200 11161790369 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1240198930 ↔ P 11161790369 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 105, value 16001. -/
theorem cell9_meet : iter 105 1240198930 = iter 105 11161790369 := by
  decide +kernel
/-- Cell 10 at j = 2102: u = 163 + 2102*2048 = 4305059, B = 2479714066, arrivals 163/98. -/
theorem cell10_arrivals :
    iter 163 2479714066 = 1 ∧ iter 98 22317426593 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2479714066 ↔ P 22317426593 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2479714066 ≠ iter k 22317426593 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2102: u = 1187 + 2102*4096 = 8610979, B = 4959923986, arrivals 137/202. -/
theorem cell11_arrivals :
    iter 137 4959923986 = 1 ∧ iter 202 44639315873 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4959923986 ↔ P 44639315873 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 4959923986 ≠ iter k 44639315873 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2102: u = 7331 + 2102*8192 = 17226915, B = 9922703122, arrivals 146/157. -/
theorem cell12_arrivals :
    iter 146 9922703122 = 1 ∧ iter 157 89304328097 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9922703122 ↔ P 89304328097 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 9922703122 ≠ iter k 89304328097 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2102: u = 3235 + 2102*16384 = 34442403, B = 19838824210, arrivals 231/158. -/
theorem cell13_arrivals :
    iter 231 19838824210 = 1 ∧ iter 158 178549417889 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19838824210 ↔ P 178549417889 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 19838824210 ≠ iter k 178549417889 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2102: u = 11427 + 2102*32768 = 68889763, B = 39680503570, arrivals 129/205. -/
theorem cell14_arrivals :
    iter 129 39680503570 = 1 ∧ iter 205 357124532129 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39680503570 ↔ P 357124532129 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 204, value 2. -/
theorem cell14_meet : iter 204 39680503570 = iter 204 357124532129 := by
  decide +kernel
/-- Cell 16 at j = 2102: u = 27811 + 2102*131072 = 275541155, B = 158711705362, arrivals 177/177. -/
theorem cell16_arrivals :
    iter 177 158711705362 = 1 ∧ iter 177 1428405348257 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 158711705362 ↔ P 1428405348257 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 58, value 1020350459. -/
theorem cell16_meet : iter 58 158711705362 = iter 58 1428405348257 := by
  decide +kernel
/-- Cell 17 at j = 2102: u = 224419 + 2102*262144 = 551251107, B = 317520637714, arrivals 162/208. -/
theorem cell17_arrivals :
    iter 162 317520637714 = 1 ∧ iter 208 2857685739425 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 317520637714 ↔ P 2857685739425 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 207, value 2. -/
theorem cell17_meet : iter 207 317520637714 = iter 207 2857685739425 := by
  decide +kernel
/-- Cell 18 at j = 2102: u = 93347 + 2102*524288 = 1102146723, B = 634836512530, arrivals 133/217. -/
theorem cell18_arrivals :
    iter 133 634836512530 = 1 ∧ iter 217 5713528612769 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 634836512530 ↔ P 5713528612769 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 216, value 2. -/
theorem cell18_meet : iter 216 634836512530 = iter 216 5713528612769 := by
  decide +kernel
/-- Cell 28 at j = 2102: u = 409824419 + 2102*452984832 = 952583941283, B = 548688350179090, arrivals 320/279. -/
theorem cell28_arrivals :
    iter 320 548688350179090 = 1 ∧ iter 279 4938195151611809 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 548688350179090 ↔ P 4938195151611809 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 548688350179090 ≠ iter k 4938195151611809 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 2102: [3, 7, 8, 10, 11, 12, 13, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 19378450 ≠ iter k 174406049 ∧
    iter k 309972754 ≠ iter k 2789754785 ∧
    iter k 620146450 ≠ iter k 5581318049 ∧
    iter k 2479714066 ≠ iter k 22317426593 ∧
    iter k 4959923986 ≠ iter k 44639315873 ∧
    iter k 9922703122 ≠ iter k 89304328097 ∧
    iter k 19838824210 ≠ iter k 178549417889 ∧
    iter k 548688350179090 ≠ iter k 4938195151611809 :=
  ⟨cell3_never_meet k, cell7_never_meet k, cell8_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2102
