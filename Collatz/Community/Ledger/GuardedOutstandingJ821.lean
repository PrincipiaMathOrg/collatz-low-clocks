set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 821.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 821, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 821 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 821.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ821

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










/-- Cell 0 at j = 821: u = 0 + 821*2 = 1642, B = 945874, arrivals 85/158. -/
theorem cell0_arrivals :
    iter 85 945874 = 1 ∧ iter 158 8512865 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 945874 ↔ P 8512865 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 945874 ≠ iter k 8512865 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 821: u = 1 + 821*4 = 3285, B = 1892242, arrivals 102/154. -/
theorem cell1_arrivals :
    iter 102 1892242 = 1 ∧ iter 154 17030177 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1892242 ↔ P 17030177 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 153, value 2. -/
theorem cell1_meet : iter 153 1892242 = iter 153 17030177 := by
  decide +kernel
/-- Cell 2 at j = 821: u = 7 + 821*8 = 6575, B = 3787282, arrivals 95/160. -/
theorem cell2_arrivals :
    iter 95 3787282 = 1 ∧ iter 160 34085537 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3787282 ↔ P 34085537 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 3787282 ≠ iter k 34085537 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 821: u = 11 + 821*16 = 13147, B = 7572754, arrivals 88/88. -/
theorem cell3_arrivals :
    iter 88 7572754 = 1 ∧ iter 88 68154785 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7572754 ↔ P 68154785 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 82, value 20. -/
theorem cell3_meet : iter 82 7572754 = iter 82 68154785 := by
  decide +kernel
/-- Cell 4 at j = 821: u = 19 + 821*32 = 26291, B = 15143698, arrivals 73/200. -/
theorem cell4_arrivals :
    iter 73 15143698 = 1 ∧ iter 200 136293281 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15143698 ↔ P 136293281 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 15143698 ≠ iter k 136293281 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 821: u = 3 + 821*64 = 52547, B = 30267154, arrivals 201/163. -/
theorem cell5_arrivals :
    iter 201 30267154 = 1 ∧ iter 163 272404385 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30267154 ↔ P 272404385 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 200, value 2. -/
theorem cell5_meet : iter 200 30267154 = iter 200 272404385 := by
  decide +kernel
/-- Cell 6 at j = 821: u = 99 + 821*128 = 105187, B = 60587794, arrivals 175/183. -/
theorem cell6_arrivals :
    iter 175 60587794 = 1 ∧ iter 183 545290145 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 60587794 ↔ P 545290145 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 182, value 2. -/
theorem cell6_meet : iter 182 60587794 = iter 182 545290145 := by
  decide +kernel
/-- Cell 7 at j = 821: u = 35 + 821*256 = 210211, B = 121081618, arrivals 184/138. -/
theorem cell7_arrivals :
    iter 184 121081618 = 1 ∧ iter 138 1089734561 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 121081618 ↔ P 1089734561 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 183, value 2. -/
theorem cell7_meet : iter 183 121081618 = iter 183 1089734561 := by
  decide +kernel
/-- Cell 8 at j = 821: u = 419 + 821*512 = 420771, B = 242364178, arrivals 185/185. -/
theorem cell8_arrivals :
    iter 185 242364178 = 1 ∧ iter 185 2181277601 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 242364178 ↔ P 2181277601 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 24, value 23031641. -/
theorem cell8_meet : iter 24 242364178 = iter 24 2181277601 := by
  decide +kernel
/-- Cell 9 at j = 821: u = 675 + 821*1024 = 841379, B = 484634386, arrivals 167/167. -/
theorem cell9_arrivals :
    iter 167 484634386 = 1 ∧ iter 167 4361709473 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 484634386 ↔ P 4361709473 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 86, value 686. -/
theorem cell9_meet : iter 86 484634386 = iter 86 4361709473 := by
  decide +kernel
/-- Cell 10 at j = 821: u = 163 + 821*2048 = 1681571, B = 968584978, arrivals 168/114. -/
theorem cell10_arrivals :
    iter 168 968584978 = 1 ∧ iter 114 8717264801 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 968584978 ↔ P 8717264801 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 167, value 2. -/
theorem cell10_meet : iter 167 968584978 = iter 167 8717264801 := by
  decide +kernel
/-- Cell 11 at j = 821: u = 1187 + 821*4096 = 3364003, B = 1937665810, arrivals 188/161. -/
theorem cell11_arrivals :
    iter 188 1937665810 = 1 ∧ iter 161 17438992289 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1937665810 ↔ P 17438992289 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 1937665810 ≠ iter k 17438992289 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 821: u = 7331 + 821*8192 = 6732963, B = 3878186770, arrivals 143/197. -/
theorem cell12_arrivals :
    iter 143 3878186770 = 1 ∧ iter 197 34903680929 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3878186770 ↔ P 34903680929 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 196, value 2. -/
theorem cell12_meet : iter 196 3878186770 = iter 196 34903680929 := by
  decide +kernel
/-- Cell 13 at j = 821: u = 3235 + 821*16384 = 13454499, B = 7749791506, arrivals 87/171. -/
theorem cell13_arrivals :
    iter 87 7749791506 = 1 ∧ iter 171 69748123553 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7749791506 ↔ P 69748123553 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 170, value 2. -/
theorem cell13_meet : iter 170 7749791506 = iter 170 69748123553 := by
  decide +kernel
/-- Cell 14 at j = 821: u = 11427 + 821*32768 = 26913955, B = 15502438162, arrivals 145/145. -/
theorem cell14_arrivals :
    iter 145 15502438162 = 1 ∧ iter 145 139521943457 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15502438162 ↔ P 139521943457 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 46, value 20740016. -/
theorem cell14_meet : iter 46 15502438162 = iter 46 139521943457 := by
  decide +kernel
/-- Cell 16 at j = 821: u = 27811 + 821*131072 = 107637923, B = 61999443730, arrivals 212/212. -/
theorem cell16_arrivals :
    iter 212 61999443730 = 1 ∧ iter 212 557994993569 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 61999443730 ↔ P 557994993569 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 130, value 470. -/
theorem cell16_meet : iter 130 61999443730 = iter 130 557994993569 := by
  decide +kernel
/-- Cell 17 at j = 821: u = 224419 + 821*262144 = 215444643, B = 124096114450, arrivals 91/240. -/
theorem cell17_arrivals :
    iter 91 124096114450 = 1 ∧ iter 240 1116865030049 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 124096114450 ↔ P 1116865030049 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 124096114450 ≠ iter k 1116865030049 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 821: u = 93347 + 821*524288 = 430533795, B = 247987466002, arrivals 119/195. -/
theorem cell18_arrivals :
    iter 119 247987466002 = 1 ∧ iter 195 2231887194017 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 247987466002 ↔ P 2231887194017 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 194, value 2. -/
theorem cell18_meet : iter 194 247987466002 = iter 194 2231887194017 := by
  decide +kernel
/-- Cell 28 at j = 821: u = 409824419 + 821*452984832 = 372310371491, B = 214450773978898, arrivals 176/219. -/
theorem cell28_arrivals :
    iter 176 214450773978898 = 1 ∧ iter 219 1930056965810081 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 214450773978898 ↔ P 1930056965810081 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 214450773978898 ≠ iter k 1930056965810081 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 6 opposite-parity cells at j = 821: [0, 2, 4, 11, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 945874 ≠ iter k 8512865 ∧
    iter k 3787282 ≠ iter k 34085537 ∧
    iter k 15143698 ≠ iter k 136293281 ∧
    iter k 1937665810 ≠ iter k 17438992289 ∧
    iter k 124096114450 ≠ iter k 1116865030049 ∧
    iter k 214450773978898 ≠ iter k 1930056965810081 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell4_never_meet k, cell11_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ821
