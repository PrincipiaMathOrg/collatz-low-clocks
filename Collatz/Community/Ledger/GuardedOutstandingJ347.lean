set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 347.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 347, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 347 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 347.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ347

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










/-- Cell 0 at j = 347: u = 0 + 347*2 = 694, B = 399826, arrivals 95/68. -/
theorem cell0_arrivals :
    iter 95 399826 = 1 ∧ iter 68 3598433 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 399826 ↔ P 3598433 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 399826 ≠ iter k 3598433 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 347: u = 1 + 347*4 = 1389, B = 800146, arrivals 64/107. -/
theorem cell1_arrivals :
    iter 64 800146 = 1 ∧ iter 107 7201313 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 800146 ↔ P 7201313 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 800146 ≠ iter k 7201313 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 347: u = 7 + 347*8 = 2783, B = 1603090, arrivals 51/119. -/
theorem cell2_arrivals :
    iter 51 1603090 = 1 ∧ iter 119 14427809 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1603090 ↔ P 14427809 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 118, value 2. -/
theorem cell2_meet : iter 118 1603090 = iter 118 14427809 := by
  decide +kernel
/-- Cell 3 at j = 347: u = 11 + 347*16 = 5563, B = 3204370, arrivals 71/71. -/
theorem cell3_arrivals :
    iter 71 3204370 = 1 ∧ iter 71 28839329 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3204370 ↔ P 28839329 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 33, value 144524. -/
theorem cell3_meet : iter 33 3204370 = iter 33 28839329 := by
  decide +kernel
/-- Cell 4 at j = 347: u = 19 + 347*32 = 11123, B = 6406930, arrivals 156/156. -/
theorem cell4_arrivals :
    iter 156 6406930 = 1 ∧ iter 156 57662369 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6406930 ↔ P 57662369 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 36, value 108362. -/
theorem cell4_meet : iter 36 6406930 = iter 36 57662369 := by
  decide +kernel
/-- Cell 5 at j = 347: u = 3 + 347*64 = 22211, B = 12793618, arrivals 84/84. -/
theorem cell5_arrivals :
    iter 84 12793618 = 1 ∧ iter 84 115142561 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12793618 ↔ P 115142561 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 43, value 1232354. -/
theorem cell5_meet : iter 43 12793618 = iter 43 115142561 := by
  decide +kernel
/-- Cell 6 at j = 347: u = 99 + 347*128 = 44515, B = 25640722, arrivals 123/123. -/
theorem cell6_arrivals :
    iter 123 25640722 = 1 ∧ iter 123 230766497 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25640722 ↔ P 230766497 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 66, value 156473. -/
theorem cell6_meet : iter 66 25640722 = iter 66 230766497 := by
  decide +kernel
/-- Cell 7 at j = 347: u = 35 + 347*256 = 88867, B = 51187474, arrivals 121/154. -/
theorem cell7_arrivals :
    iter 121 51187474 = 1 ∧ iter 154 460687265 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 51187474 ↔ P 460687265 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 51187474 ≠ iter k 460687265 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 347: u = 419 + 347*512 = 178083, B = 102575890, arrivals 187/187. -/
theorem cell8_arrivals :
    iter 187 102575890 = 1 ∧ iter 187 923183009 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 102575890 ↔ P 923183009 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 34, value 771059. -/
theorem cell8_meet : iter 34 102575890 = iter 34 923183009 := by
  decide +kernel
/-- Cell 9 at j = 347: u = 675 + 347*1024 = 356003, B = 205057810, arrivals 161/226. -/
theorem cell9_arrivals :
    iter 161 205057810 = 1 ∧ iter 226 1845520289 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 205057810 ↔ P 1845520289 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 205057810 ≠ iter k 1845520289 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 347: u = 163 + 347*2048 = 710819, B = 409431826, arrivals 73/311. -/
theorem cell10_arrivals :
    iter 73 409431826 = 1 ∧ iter 311 3684886433 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 409431826 ↔ P 3684886433 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 310, value 2. -/
theorem cell10_meet : iter 310 409431826 = iter 310 3684886433 := by
  decide +kernel
/-- Cell 11 at j = 347: u = 1187 + 347*4096 = 1422499, B = 819359506, arrivals 74/163. -/
theorem cell11_arrivals :
    iter 74 819359506 = 1 ∧ iter 163 7374235553 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 819359506 ↔ P 7374235553 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 819359506 ≠ iter k 7374235553 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 347: u = 7331 + 347*8192 = 2849955, B = 1641574162, arrivals 164/129. -/
theorem cell12_arrivals :
    iter 164 1641574162 = 1 ∧ iter 129 14774167457 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1641574162 ↔ P 14774167457 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 1641574162 ≠ iter k 14774167457 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 347: u = 3235 + 347*16384 = 5688483, B = 3276566290, arrivals 184/157. -/
theorem cell13_arrivals :
    iter 184 3276566290 = 1 ∧ iter 157 29489096609 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3276566290 ↔ P 29489096609 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 3276566290 ≠ iter k 29489096609 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 347: u = 11427 + 347*32768 = 11381923, B = 6555987730, arrivals 185/147. -/
theorem cell14_arrivals :
    iter 185 6555987730 = 1 ∧ iter 147 59003889569 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6555987730 ↔ P 59003889569 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 184, value 2. -/
theorem cell14_meet : iter 184 6555987730 = iter 184 59003889569 := by
  decide +kernel
/-- Cell 16 at j = 347: u = 27811 + 347*131072 = 45509795, B = 26213642002, arrivals 179/179. -/
theorem cell16_arrivals :
    iter 179 26213642002 = 1 ∧ iter 179 235922778017 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26213642002 ↔ P 235922778017 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 28, value 51897035. -/
theorem cell16_meet : iter 28 26213642002 = iter 28 235922778017 := by
  decide +kernel
/-- Cell 17 at j = 347: u = 224419 + 347*262144 = 91188387, B = 52524510994, arrivals 150/218. -/
theorem cell17_arrivals :
    iter 150 52524510994 = 1 ∧ iter 218 472720598945 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 52524510994 ↔ P 472720598945 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 217, value 2. -/
theorem cell17_meet : iter 217 52524510994 = iter 217 472720598945 := by
  decide +kernel
/-- Cell 18 at j = 347: u = 93347 + 347*524288 = 182021283, B = 104844259090, arrivals 165/197. -/
theorem cell18_arrivals :
    iter 165 104844259090 = 1 ∧ iter 197 943598331809 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 104844259090 ↔ P 943598331809 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 196, value 2. -/
theorem cell18_meet : iter 196 104844259090 = iter 196 943598331809 := by
  decide +kernel
/-- Cell 28 at j = 347: u = 409824419 + 347*452984832 = 157595561123, B = 90775043206930, arrivals 202/381. -/
theorem cell28_arrivals :
    iter 202 90775043206930 = 1 ∧ iter 381 816975388862369 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 90775043206930 ↔ P 816975388862369 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 90775043206930 ≠ iter k 816975388862369 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 347: [0, 1, 7, 9, 11, 12, 13, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 399826 ≠ iter k 3598433 ∧
    iter k 800146 ≠ iter k 7201313 ∧
    iter k 51187474 ≠ iter k 460687265 ∧
    iter k 205057810 ≠ iter k 1845520289 ∧
    iter k 819359506 ≠ iter k 7374235553 ∧
    iter k 1641574162 ≠ iter k 14774167457 ∧
    iter k 3276566290 ≠ iter k 29489096609 ∧
    iter k 90775043206930 ≠ iter k 816975388862369 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell7_never_meet k, cell9_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ347
