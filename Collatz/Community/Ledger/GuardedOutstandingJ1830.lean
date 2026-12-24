set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1830.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1830, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1830 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1830.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1830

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










/-- Cell 0 at j = 1830: u = 0 + 1830*2 = 3660, B = 2108242, arrivals 72/118. -/
theorem cell0_arrivals :
    iter 72 2108242 = 1 ∧ iter 118 18974177 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2108242 ↔ P 18974177 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 117, value 2. -/
theorem cell0_meet : iter 117 2108242 = iter 117 18974177 := by
  decide +kernel
/-- Cell 1 at j = 1830: u = 1 + 1830*4 = 7321, B = 4216978, arrivals 103/103. -/
theorem cell1_arrivals :
    iter 103 4216978 = 1 ∧ iter 103 37952801 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4216978 ↔ P 37952801 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 23, value 267158. -/
theorem cell1_meet : iter 23 4216978 = iter 23 37952801 := by
  decide +kernel
/-- Cell 2 at j = 1830: u = 7 + 1830*8 = 14647, B = 8436754, arrivals 74/177. -/
theorem cell2_arrivals :
    iter 74 8436754 = 1 ∧ iter 177 75930785 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8436754 ↔ P 75930785 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 8436754 ≠ iter k 75930785 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1830: u = 11 + 1830*16 = 29291, B = 16871698, arrivals 75/105. -/
theorem cell3_arrivals :
    iter 75 16871698 = 1 ∧ iter 105 151845281 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16871698 ↔ P 151845281 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 104, value 2. -/
theorem cell3_meet : iter 104 16871698 = iter 104 151845281 := by
  decide +kernel
/-- Cell 4 at j = 1830: u = 19 + 1830*32 = 58579, B = 33741586, arrivals 76/206. -/
theorem cell4_arrivals :
    iter 76 33741586 = 1 ∧ iter 206 303674273 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33741586 ↔ P 303674273 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 205, value 2. -/
theorem cell4_meet : iter 205 33741586 = iter 205 303674273 := by
  decide +kernel
/-- Cell 5 at j = 1830: u = 3 + 1830*64 = 117123, B = 67462930, arrivals 107/107. -/
theorem cell5_arrivals :
    iter 107 67462930 = 1 ∧ iter 107 607166369 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 67462930 ↔ P 607166369 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 21, value 5698613. -/
theorem cell5_meet : iter 21 67462930 = iter 21 607166369 := by
  decide +kernel
/-- Cell 6 at j = 1830: u = 99 + 1830*128 = 234339, B = 134979346, arrivals 181/124. -/
theorem cell6_arrivals :
    iter 181 134979346 = 1 ∧ iter 124 1214814113 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 134979346 ↔ P 1214814113 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 134979346 ≠ iter k 1214814113 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1830: u = 35 + 1830*256 = 468515, B = 269864722, arrivals 163/79. -/
theorem cell7_arrivals :
    iter 163 269864722 = 1 ∧ iter 79 2428782497 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 269864722 ↔ P 2428782497 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 162, value 2. -/
theorem cell7_meet : iter 162 269864722 = iter 162 2428782497 := by
  decide +kernel
/-- Cell 8 at j = 1830: u = 419 + 1830*512 = 937379, B = 539930386, arrivals 175/183. -/
theorem cell8_arrivals :
    iter 175 539930386 = 1 ∧ iter 183 4859373473 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 539930386 ↔ P 4859373473 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 182, value 2. -/
theorem cell8_meet : iter 182 539930386 = iter 182 4859373473 := by
  decide +kernel
/-- Cell 9 at j = 1830: u = 675 + 1830*1024 = 1874595, B = 1079766802, arrivals 111/111. -/
theorem cell9_arrivals :
    iter 111 1079766802 = 1 ∧ iter 111 9717901217 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1079766802 ↔ P 9717901217 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 71, value 617744. -/
theorem cell9_meet : iter 71 1079766802 = iter 71 9717901217 := by
  decide +kernel
/-- Cell 10 at j = 1830: u = 163 + 1830*2048 = 3748003, B = 2158849810, arrivals 128/85. -/
theorem cell10_arrivals :
    iter 128 2158849810 = 1 ∧ iter 85 19429648289 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2158849810 ↔ P 19429648289 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2158849810 ≠ iter k 19429648289 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1830: u = 1187 + 1830*4096 = 7496867, B = 4318195474, arrivals 197/270. -/
theorem cell11_arrivals :
    iter 197 4318195474 = 1 ∧ iter 270 38863759265 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4318195474 ↔ P 38863759265 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 4318195474 ≠ iter k 38863759265 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1830: u = 7331 + 1830*8192 = 14998691, B = 8639246098, arrivals 98/98. -/
theorem cell12_arrivals :
    iter 98 8639246098 = 1 ∧ iter 98 77753214881 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8639246098 ↔ P 77753214881 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 44, value 1712306. -/
theorem cell12_meet : iter 44 8639246098 = iter 44 77753214881 := by
  decide +kernel
/-- Cell 13 at j = 1830: u = 3235 + 1830*16384 = 29985955, B = 17271910162, arrivals 134/123. -/
theorem cell13_arrivals :
    iter 134 17271910162 = 1 ∧ iter 123 155447191457 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17271910162 ↔ P 155447191457 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 17271910162 ≠ iter k 155447191457 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1830: u = 11427 + 1830*32768 = 59976867, B = 34546675474, arrivals 132/154. -/
theorem cell14_arrivals :
    iter 132 34546675474 = 1 ∧ iter 154 310920079265 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34546675474 ↔ P 310920079265 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 153, value 2. -/
theorem cell14_meet : iter 153 34546675474 = iter 153 310920079265 := by
  decide +kernel
/-- Cell 16 at j = 1830: u = 27811 + 1830*131072 = 239889571, B = 138176392978, arrivals 134/191. -/
theorem cell16_arrivals :
    iter 134 138176392978 = 1 ∧ iter 191 1243587536801 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 138176392978 ↔ P 1243587536801 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 138176392978 ≠ iter k 1243587536801 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1830: u = 224419 + 1830*262144 = 479947939, B = 276450012946, arrivals 89/187. -/
theorem cell17_arrivals :
    iter 89 276450012946 = 1 ∧ iter 187 2488050116513 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 276450012946 ↔ P 2488050116513 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 186, value 2. -/
theorem cell17_meet : iter 186 276450012946 = iter 186 2488050116513 := by
  decide +kernel
/-- Cell 18 at j = 1830: u = 93347 + 1830*524288 = 959540387, B = 552695262994, arrivals 120/220. -/
theorem cell18_arrivals :
    iter 120 552695262994 = 1 ∧ iter 220 4974257366945 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 552695262994 ↔ P 4974257366945 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 219, value 2. -/
theorem cell18_meet : iter 219 552695262994 = iter 219 4974257366945 := by
  decide +kernel
/-- Cell 28 at j = 1830: u = 409824419 + 1830*452984832 = 829372066979, B = 477718310579986, arrivals 320/209. -/
theorem cell28_arrivals :
    iter 320 477718310579986 = 1 ∧ iter 209 4299464795219873 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 477718310579986 ↔ P 4299464795219873 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 477718310579986 ≠ iter k 4299464795219873 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 1830: [2, 6, 10, 11, 13, 16, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 8436754 ≠ iter k 75930785 ∧
    iter k 134979346 ≠ iter k 1214814113 ∧
    iter k 2158849810 ≠ iter k 19429648289 ∧
    iter k 4318195474 ≠ iter k 38863759265 ∧
    iter k 17271910162 ≠ iter k 155447191457 ∧
    iter k 138176392978 ≠ iter k 1243587536801 ∧
    iter k 477718310579986 ≠ iter k 4299464795219873 :=
  ⟨cell2_never_meet k, cell6_never_meet k, cell10_never_meet k, cell11_never_meet k, cell13_never_meet k, cell16_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1830
