set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2215.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2215, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2215 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2215.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2215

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










/-- Cell 0 at j = 2215: u = 0 + 2215*2 = 4430, B = 2551762, arrivals 85/85. -/
theorem cell0_arrivals :
    iter 85 2551762 = 1 ∧ iter 85 22965857 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2551762 ↔ P 22965857 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 22, value 969968. -/
theorem cell0_meet : iter 22 2551762 = iter 22 22965857 := by
  decide +kernel
/-- Cell 1 at j = 2215: u = 1 + 2215*4 = 8861, B = 5104018, arrivals 59/59. -/
theorem cell1_arrivals :
    iter 59 5104018 = 1 ∧ iter 59 45936161 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5104018 ↔ P 45936161 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 44, value 38. -/
theorem cell1_meet : iter 44 5104018 = iter 44 45936161 := by
  decide +kernel
/-- Cell 2 at j = 2215: u = 7 + 2215*8 = 17727, B = 10210834, arrivals 163/144. -/
theorem cell2_arrivals :
    iter 163 10210834 = 1 ∧ iter 144 91897505 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10210834 ↔ P 91897505 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 10210834 ≠ iter k 91897505 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2215: u = 11 + 2215*16 = 35451, B = 20419858, arrivals 145/145. -/
theorem cell3_arrivals :
    iter 145 20419858 = 1 ∧ iter 145 183778721 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20419858 ↔ P 183778721 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 27, value 242561. -/
theorem cell3_meet : iter 27 20419858 = iter 27 183778721 := by
  decide +kernel
/-- Cell 4 at j = 2215: u = 19 + 2215*32 = 70899, B = 40837906, arrivals 146/165. -/
theorem cell4_arrivals :
    iter 146 40837906 = 1 ∧ iter 165 367541153 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 40837906 ↔ P 367541153 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 40837906 ≠ iter k 367541153 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2215: u = 3 + 2215*64 = 141763, B = 81655570, arrivals 166/166. -/
theorem cell5_arrivals :
    iter 166 81655570 = 1 ∧ iter 166 734900129 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 81655570 ↔ P 734900129 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 75, value 974. -/
theorem cell5_meet : iter 75 81655570 = iter 75 734900129 := by
  decide +kernel
/-- Cell 6 at j = 2215: u = 99 + 2215*128 = 283619, B = 163364626, arrivals 121/148. -/
theorem cell6_arrivals :
    iter 121 163364626 = 1 ∧ iter 148 1470281633 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 163364626 ↔ P 1470281633 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 163364626 ≠ iter k 1470281633 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2215: u = 35 + 2215*256 = 567075, B = 326635282, arrivals 179/206. -/
theorem cell7_arrivals :
    iter 179 326635282 = 1 ∧ iter 206 2939717537 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 326635282 ↔ P 2939717537 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 326635282 ≠ iter k 2939717537 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 2215: u = 419 + 2215*512 = 1134499, B = 653471506, arrivals 131/150. -/
theorem cell8_arrivals :
    iter 131 653471506 = 1 ∧ iter 150 5881243553 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 653471506 ↔ P 5881243553 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 653471506 ≠ iter k 5881243553 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2215: u = 675 + 2215*1024 = 2268835, B = 1306849042, arrivals 170/132. -/
theorem cell9_arrivals :
    iter 170 1306849042 = 1 ∧ iter 132 11761641377 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1306849042 ↔ P 11761641377 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 169, value 2. -/
theorem cell9_meet : iter 169 1306849042 = iter 169 11761641377 := by
  decide +kernel
/-- Cell 10 at j = 2215: u = 163 + 2215*2048 = 4536483, B = 2613014290, arrivals 95/255. -/
theorem cell10_arrivals :
    iter 95 2613014290 = 1 ∧ iter 255 23517128609 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2613014290 ↔ P 23517128609 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 254, value 2. -/
theorem cell10_meet : iter 254 2613014290 = iter 254 23517128609 := by
  decide +kernel
/-- Cell 11 at j = 2215: u = 1187 + 2215*4096 = 9073827, B = 5226524434, arrivals 210/210. -/
theorem cell11_arrivals :
    iter 210 5226524434 = 1 ∧ iter 210 47038719905 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5226524434 ↔ P 47038719905 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 30, value 69844457. -/
theorem cell11_meet : iter 30 5226524434 = iter 30 47038719905 := by
  decide +kernel
/-- Cell 12 at j = 2215: u = 7331 + 2215*8192 = 18152611, B = 10455904018, arrivals 230/230. -/
theorem cell12_arrivals :
    iter 230 10455904018 = 1 ∧ iter 230 94103136161 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10455904018 ↔ P 94103136161 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 108, value 1365842. -/
theorem cell12_meet : iter 108 10455904018 = iter 108 94103136161 := by
  decide +kernel
/-- Cell 13 at j = 2215: u = 3235 + 2215*16384 = 36293795, B = 20905226002, arrivals 174/128. -/
theorem cell13_arrivals :
    iter 174 20905226002 = 1 ∧ iter 128 188147034017 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20905226002 ↔ P 188147034017 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 173, value 2. -/
theorem cell13_meet : iter 173 20905226002 = iter 173 188147034017 := by
  decide +kernel
/-- Cell 14 at j = 2215: u = 11427 + 2215*32768 = 72592547, B = 41813307154, arrivals 183/183. -/
theorem cell14_arrivals :
    iter 183 41813307154 = 1 ∧ iter 183 376319764385 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 41813307154 ↔ P 376319764385 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 61, value 302417867. -/
theorem cell14_meet : iter 61 41813307154 = iter 61 376319764385 := by
  decide +kernel
/-- Cell 16 at j = 2215: u = 27811 + 2215*131072 = 290352291, B = 167242919698, arrivals 177/177. -/
theorem cell16_arrivals :
    iter 177 167242919698 = 1 ∧ iter 177 1505186277281 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 167242919698 ↔ P 1505186277281 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 30, value 248327138. -/
theorem cell16_meet : iter 30 167242919698 = iter 30 1505186277281 := by
  decide +kernel
/-- Cell 17 at j = 2215: u = 224419 + 2215*262144 = 580873379, B = 334583066386, arrivals 170/224. -/
theorem cell17_arrivals :
    iter 170 334583066386 = 1 ∧ iter 224 3011247597473 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 334583066386 ↔ P 3011247597473 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 223, value 2. -/
theorem cell17_meet : iter 223 334583066386 = iter 223 3011247597473 := by
  decide +kernel
/-- Cell 18 at j = 2215: u = 93347 + 2215*524288 = 1161391267, B = 668961369874, arrivals 217/179. -/
theorem cell18_arrivals :
    iter 217 668961369874 = 1 ∧ iter 179 6020652328865 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 668961369874 ↔ P 6020652328865 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 216, value 2. -/
theorem cell18_meet : iter 216 668961369874 = iter 216 6020652328865 := by
  decide +kernel
/-- Cell 28 at j = 2215: u = 409824419 + 2215*452984832 = 1003771227299, B = 578172226924306, arrivals 146/352. -/
theorem cell28_arrivals :
    iter 146 578172226924306 = 1 ∧ iter 352 5203550042318753 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 578172226924306 ↔ P 5203550042318753 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 351, value 2. -/
theorem cell28_meet : iter 351 578172226924306 = iter 351 5203550042318753 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 2215: [2, 4, 6, 7, 8]. -/
theorem never_meet_cells (k : Nat) :
    iter k 10210834 ≠ iter k 91897505 ∧
    iter k 40837906 ≠ iter k 367541153 ∧
    iter k 163364626 ≠ iter k 1470281633 ∧
    iter k 326635282 ≠ iter k 2939717537 ∧
    iter k 653471506 ≠ iter k 5881243553 :=
  ⟨cell2_never_meet k, cell4_never_meet k, cell6_never_meet k, cell7_never_meet k, cell8_never_meet k⟩

end GuardedOutstandingJ2215
