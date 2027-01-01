set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3671.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3671, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3671 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3671.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3671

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










/-- Cell 0 at j = 3671: u = 0 + 3671*2 = 7342, B = 4229074, arrivals 279/100. -/
theorem cell0_arrivals :
    iter 279 4229074 = 1 ∧ iter 100 38061665 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4229074 ↔ P 38061665 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4229074 ≠ iter k 38061665 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3671: u = 1 + 3671*4 = 14685, B = 8458642, arrivals 112/120. -/
theorem cell1_arrivals :
    iter 112 8458642 = 1 ∧ iter 120 76127777 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8458642 ↔ P 76127777 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 119, value 2. -/
theorem cell1_meet : iter 119 8458642 = iter 119 76127777 := by
  decide +kernel
/-- Cell 2 at j = 3671: u = 7 + 3671*8 = 29375, B = 16920082, arrivals 94/94. -/
theorem cell2_arrivals :
    iter 94 16920082 = 1 ∧ iter 94 152280737 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16920082 ↔ P 152280737 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 48, value 50933. -/
theorem cell2_meet : iter 48 16920082 = iter 48 152280737 := by
  decide +kernel
/-- Cell 3 at j = 3671: u = 11 + 3671*16 = 58747, B = 33838354, arrivals 141/141. -/
theorem cell3_arrivals :
    iter 141 33838354 = 1 ∧ iter 141 304545185 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33838354 ↔ P 304545185 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 53, value 28649. -/
theorem cell3_meet : iter 53 33838354 = iter 53 304545185 := by
  decide +kernel
/-- Cell 4 at j = 3671: u = 19 + 3671*32 = 117491, B = 67674898, arrivals 104/161. -/
theorem cell4_arrivals :
    iter 104 67674898 = 1 ∧ iter 161 609074081 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 67674898 ↔ P 609074081 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 67674898 ≠ iter k 609074081 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3671: u = 3 + 3671*64 = 234947, B = 135329554, arrivals 154/78. -/
theorem cell5_arrivals :
    iter 154 135329554 = 1 ∧ iter 78 1217965985 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 135329554 ↔ P 1217965985 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 153, value 2. -/
theorem cell5_meet : iter 153 135329554 = iter 153 1217965985 := by
  decide +kernel
/-- Cell 6 at j = 3671: u = 99 + 3671*128 = 469987, B = 270712594, arrivals 209/93. -/
theorem cell6_arrivals :
    iter 209 270712594 = 1 ∧ iter 93 2436413345 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 270712594 ↔ P 2436413345 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 208, value 2. -/
theorem cell6_meet : iter 208 270712594 = iter 208 2436413345 := by
  decide +kernel
/-- Cell 7 at j = 3671: u = 35 + 3671*256 = 939811, B = 541331218, arrivals 175/145. -/
theorem cell7_arrivals :
    iter 175 541331218 = 1 ∧ iter 145 4871980961 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 541331218 ↔ P 4871980961 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 174, value 2. -/
theorem cell7_meet : iter 174 541331218 = iter 174 4871980961 := by
  decide +kernel
/-- Cell 8 at j = 3671: u = 419 + 3671*512 = 1879971, B = 1082863378, arrivals 100/100. -/
theorem cell8_arrivals :
    iter 100 1082863378 = 1 ∧ iter 100 9745770401 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1082863378 ↔ P 9745770401 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 37, value 1017479. -/
theorem cell8_meet : iter 37 1082863378 = iter 37 9745770401 := by
  decide +kernel
/-- Cell 9 at j = 3671: u = 675 + 3671*1024 = 3759779, B = 2165632786, arrivals 82/82. -/
theorem cell9_arrivals :
    iter 82 2165632786 = 1 ∧ iter 82 19490695073 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2165632786 ↔ P 19490695073 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 27, value 25724756. -/
theorem cell9_meet : iter 27 2165632786 = iter 27 19490695073 := by
  decide +kernel
/-- Cell 10 at j = 3671: u = 163 + 3671*2048 = 7518371, B = 4330581778, arrivals 159/159. -/
theorem cell10_arrivals :
    iter 159 4330581778 = 1 ∧ iter 159 38975236001 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4330581778 ↔ P 38975236001 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 57, value 2062307. -/
theorem cell10_meet : iter 57 4330581778 = iter 57 38975236001 := by
  decide +kernel
/-- Cell 11 at j = 3671: u = 1187 + 3671*4096 = 15037603, B = 8661659410, arrivals 187/187. -/
theorem cell11_arrivals :
    iter 187 8661659410 = 1 ∧ iter 187 77954934689 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8661659410 ↔ P 77954934689 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 33, value 43406156. -/
theorem cell11_meet : iter 33 8661659410 = iter 33 77954934689 := by
  decide +kernel
/-- Cell 12 at j = 3671: u = 7331 + 3671*8192 = 30080163, B = 17326173970, arrivals 207/218. -/
theorem cell12_arrivals :
    iter 207 17326173970 = 1 ∧ iter 218 155935565729 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17326173970 ↔ P 155935565729 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 17326173970 ≠ iter k 155935565729 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3671: u = 3235 + 3671*16384 = 60148899, B = 34645765906, arrivals 208/208. -/
theorem cell13_arrivals :
    iter 208 34645765906 = 1 ∧ iter 208 311811893153 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34645765906 ↔ P 311811893153 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 105, value 5519. -/
theorem cell13_meet : iter 105 34645765906 = iter 105 311811893153 := by
  decide +kernel
/-- Cell 14 at j = 3671: u = 11427 + 3671*32768 = 120302755, B = 69294386962, arrivals 217/163. -/
theorem cell14_arrivals :
    iter 217 69294386962 = 1 ∧ iter 163 623649482657 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 69294386962 ↔ P 623649482657 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 216, value 2. -/
theorem cell14_meet : iter 216 69294386962 = iter 216 623649482657 := by
  decide +kernel
/-- Cell 16 at j = 3671: u = 27811 + 3671*131072 = 481193123, B = 277167238930, arrivals 192/192. -/
theorem cell16_arrivals :
    iter 192 277167238930 = 1 ∧ iter 192 2494505150369 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 277167238930 ↔ P 2494505150369 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 91, value 12251. -/
theorem cell16_meet : iter 91 277167238930 = iter 91 2494505150369 := by
  decide +kernel
/-- Cell 17 at j = 3671: u = 224419 + 3671*262144 = 962555043, B = 554431704850, arrivals 201/212. -/
theorem cell17_arrivals :
    iter 201 554431704850 = 1 ∧ iter 212 4989885343649 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 554431704850 ↔ P 4989885343649 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 554431704850 ≠ iter k 4989885343649 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3671: u = 93347 + 3671*524288 = 1924754595, B = 1108658646802, arrivals 121/205. -/
theorem cell18_arrivals :
    iter 121 1108658646802 = 1 ∧ iter 205 9977927821217 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1108658646802 ↔ P 9977927821217 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 204, value 2. -/
theorem cell18_meet : iter 204 1108658646802 = iter 204 9977927821217 := by
  decide +kernel
/-- Cell 28 at j = 3671: u = 409824419 + 3671*452984832 = 1663317142691, B = 958070674190098, arrivals 191/180. -/
theorem cell28_arrivals :
    iter 191 958070674190098 = 1 ∧ iter 180 8622636067710881 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 958070674190098 ↔ P 8622636067710881 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 958070674190098 ≠ iter k 8622636067710881 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 5 opposite-parity cells at j = 3671: [0, 4, 12, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4229074 ≠ iter k 38061665 ∧
    iter k 67674898 ≠ iter k 609074081 ∧
    iter k 17326173970 ≠ iter k 155935565729 ∧
    iter k 554431704850 ≠ iter k 4989885343649 ∧
    iter k 958070674190098 ≠ iter k 8622636067710881 :=
  ⟨cell0_never_meet k, cell4_never_meet k, cell12_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3671
