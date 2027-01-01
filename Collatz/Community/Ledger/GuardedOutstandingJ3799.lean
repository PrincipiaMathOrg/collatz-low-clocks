set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3799.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3799, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3799 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3799.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3799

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










/-- Cell 0 at j = 3799: u = 0 + 3799*2 = 7598, B = 4376530, arrivals 119/119. -/
theorem cell0_arrivals :
    iter 119 4376530 = 1 ∧ iter 119 39388769 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4376530 ↔ P 39388769 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 18, value 985832. -/
theorem cell0_meet : iter 18 4376530 = iter 18 39388769 := by
  decide +kernel
/-- Cell 1 at j = 3799: u = 1 + 3799*4 = 15197, B = 8753554, arrivals 120/101. -/
theorem cell1_arrivals :
    iter 120 8753554 = 1 ∧ iter 101 78781985 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8753554 ↔ P 78781985 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 8753554 ≠ iter k 78781985 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3799: u = 7 + 3799*8 = 30399, B = 17509906, arrivals 159/132. -/
theorem cell2_arrivals :
    iter 159 17509906 = 1 ∧ iter 132 157589153 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17509906 ↔ P 157589153 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 17509906 ≠ iter k 157589153 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3799: u = 11 + 3799*16 = 60795, B = 35018002, arrivals 133/133. -/
theorem cell3_arrivals :
    iter 133 35018002 = 1 ∧ iter 133 315162017 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35018002 ↔ P 315162017 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 88, value 335. -/
theorem cell3_meet : iter 88 35018002 = iter 88 315162017 := by
  decide +kernel
/-- Cell 4 at j = 3799: u = 19 + 3799*32 = 121587, B = 70034194, arrivals 69/226. -/
theorem cell4_arrivals :
    iter 69 70034194 = 1 ∧ iter 226 630307745 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 70034194 ↔ P 630307745 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 70034194 ≠ iter k 630307745 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3799: u = 3 + 3799*64 = 243139, B = 140048146, arrivals 162/151. -/
theorem cell5_arrivals :
    iter 162 140048146 = 1 ∧ iter 151 1260433313 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 140048146 ↔ P 1260433313 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 140048146 ≠ iter k 1260433313 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3799: u = 99 + 3799*128 = 486371, B = 280149778, arrivals 136/209. -/
theorem cell6_arrivals :
    iter 136 280149778 = 1 ∧ iter 209 2521348001 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 280149778 ↔ P 2521348001 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 280149778 ≠ iter k 2521348001 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3799: u = 35 + 3799*256 = 972579, B = 560205586, arrivals 183/121. -/
theorem cell7_arrivals :
    iter 183 560205586 = 1 ∧ iter 121 5041850273 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 560205586 ↔ P 5041850273 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 182, value 2. -/
theorem cell7_meet : iter 182 560205586 = iter 182 5041850273 := by
  decide +kernel
/-- Cell 8 at j = 3799: u = 419 + 3799*512 = 1945507, B = 1120612114, arrivals 138/230. -/
theorem cell8_arrivals :
    iter 138 1120612114 = 1 ∧ iter 230 10085509025 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1120612114 ↔ P 10085509025 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 229, value 2. -/
theorem cell8_meet : iter 229 1120612114 = iter 229 10085509025 := by
  decide +kernel
/-- Cell 9 at j = 3799: u = 675 + 3799*1024 = 3890851, B = 2241130258, arrivals 139/155. -/
theorem cell9_arrivals :
    iter 139 2241130258 = 1 ∧ iter 155 20170172321 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2241130258 ↔ P 20170172321 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 154, value 2. -/
theorem cell9_meet : iter 154 2241130258 = iter 154 20170172321 := by
  decide +kernel
/-- Cell 10 at j = 3799: u = 163 + 3799*2048 = 7780515, B = 4481576722, arrivals 167/140. -/
theorem cell10_arrivals :
    iter 167 4481576722 = 1 ∧ iter 140 40334190497 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4481576722 ↔ P 40334190497 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4481576722 ≠ iter k 40334190497 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3799: u = 1187 + 3799*4096 = 15561891, B = 8963649298, arrivals 125/195. -/
theorem cell11_arrivals :
    iter 125 8963649298 = 1 ∧ iter 195 80672843681 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8963649298 ↔ P 80672843681 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 194, value 2. -/
theorem cell11_meet : iter 194 8963649298 = iter 194 80672843681 := by
  decide +kernel
/-- Cell 12 at j = 3799: u = 7331 + 3799*8192 = 31128739, B = 17930153746, arrivals 196/142. -/
theorem cell12_arrivals :
    iter 196 17930153746 = 1 ∧ iter 142 161371383713 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17930153746 ↔ P 161371383713 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 195, value 2. -/
theorem cell12_meet : iter 195 17930153746 = iter 195 161371383713 := by
  decide +kernel
/-- Cell 13 at j = 3799: u = 3235 + 3799*16384 = 62246051, B = 35853725458, arrivals 197/235. -/
theorem cell13_arrivals :
    iter 197 35853725458 = 1 ∧ iter 235 322683529121 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35853725458 ↔ P 322683529121 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 234, value 2. -/
theorem cell13_meet : iter 234 35853725458 = iter 234 322683529121 := by
  decide +kernel
/-- Cell 14 at j = 3799: u = 11427 + 3799*32768 = 124497059, B = 71710306066, arrivals 217/128. -/
theorem cell14_arrivals :
    iter 217 71710306066 = 1 ∧ iter 128 645392754593 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 71710306066 ↔ P 645392754593 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 71710306066 ≠ iter k 645392754593 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3799: u = 27811 + 3799*131072 = 497970339, B = 286830915346, arrivals 173/165. -/
theorem cell16_arrivals :
    iter 173 286830915346 = 1 ∧ iter 165 2581478238113 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 286830915346 ↔ P 2581478238113 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 172, value 2. -/
theorem cell16_meet : iter 172 286830915346 = iter 172 2581478238113 := by
  decide +kernel
/-- Cell 17 at j = 3799: u = 224419 + 3799*262144 = 996109475, B = 573759057682, arrivals 147/220. -/
theorem cell17_arrivals :
    iter 147 573759057682 = 1 ∧ iter 220 5163831519137 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 573759057682 ↔ P 5163831519137 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 573759057682 ≠ iter k 5163831519137 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3799: u = 93347 + 3799*524288 = 1991863459, B = 1147313352466, arrivals 167/167. -/
theorem cell18_arrivals :
    iter 167 1147313352466 = 1 ∧ iter 167 10325820172193 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1147313352466 ↔ P 10325820172193 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 66, value 3201401. -/
theorem cell18_meet : iter 66 1147313352466 = iter 66 10325820172193 := by
  decide +kernel
/-- Cell 28 at j = 3799: u = 409824419 + 3799*452984832 = 1721299201187, B = 991468339883794, arrivals 356/356. -/
theorem cell28_arrivals :
    iter 356 991468339883794 = 1 ∧ iter 356 8923215058954145 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 991468339883794 ↔ P 8923215058954145 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 39, value 232900461965. -/
theorem cell28_meet : iter 39 991468339883794 = iter 39 8923215058954145 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 3799: [1, 2, 4, 5, 6, 10, 14, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 8753554 ≠ iter k 78781985 ∧
    iter k 17509906 ≠ iter k 157589153 ∧
    iter k 70034194 ≠ iter k 630307745 ∧
    iter k 140048146 ≠ iter k 1260433313 ∧
    iter k 280149778 ≠ iter k 2521348001 ∧
    iter k 4481576722 ≠ iter k 40334190497 ∧
    iter k 71710306066 ≠ iter k 645392754593 ∧
    iter k 573759057682 ≠ iter k 5163831519137 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell4_never_meet k, cell5_never_meet k, cell6_never_meet k, cell10_never_meet k, cell14_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ3799
