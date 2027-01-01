set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1137.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1137, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1137 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1137.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1137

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










/-- Cell 0 at j = 1137: u = 0 + 1137*2 = 2274, B = 1309906, arrivals 187/84. -/
theorem cell0_arrivals :
    iter 187 1309906 = 1 ∧ iter 84 11789153 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1309906 ↔ P 11789153 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1309906 ≠ iter k 11789153 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1137: u = 1 + 1137*4 = 4549, B = 2620306, arrivals 96/69. -/
theorem cell1_arrivals :
    iter 96 2620306 = 1 ∧ iter 69 23582753 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2620306 ↔ P 23582753 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 2620306 ≠ iter k 23582753 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1137: u = 7 + 1137*8 = 9103, B = 5243410, arrivals 162/162. -/
theorem cell2_arrivals :
    iter 162 5243410 = 1 ∧ iter 162 47190689 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5243410 ↔ P 47190689 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 39, value 33257. -/
theorem cell2_meet : iter 39 5243410 = iter 39 47190689 := by
  decide +kernel
/-- Cell 3 at j = 1137: u = 11 + 1137*16 = 18203, B = 10485010, arrivals 125/209. -/
theorem cell3_arrivals :
    iter 125 10485010 = 1 ∧ iter 209 94365089 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10485010 ↔ P 94365089 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 208, value 2. -/
theorem cell3_meet : iter 208 10485010 = iter 208 94365089 := by
  decide +kernel
/-- Cell 4 at j = 1137: u = 19 + 1137*32 = 36403, B = 20968210, arrivals 210/172. -/
theorem cell4_arrivals :
    iter 210 20968210 = 1 ∧ iter 172 188713889 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20968210 ↔ P 188713889 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 209, value 2. -/
theorem cell4_meet : iter 209 20968210 = iter 209 188713889 := by
  decide +kernel
/-- Cell 5 at j = 1137: u = 3 + 1137*64 = 72771, B = 41916178, arrivals 127/127. -/
theorem cell5_arrivals :
    iter 127 41916178 = 1 ∧ iter 127 377245601 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 41916178 ↔ P 377245601 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 82, value 2846. -/
theorem cell5_meet : iter 82 41916178 = iter 82 377245601 := by
  decide +kernel
/-- Cell 6 at j = 1137: u = 99 + 1137*128 = 145635, B = 83885842, arrivals 120/193. -/
theorem cell6_arrivals :
    iter 120 83885842 = 1 ∧ iter 193 754972577 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 83885842 ↔ P 754972577 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 83885842 ≠ iter k 754972577 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1137: u = 35 + 1137*256 = 291107, B = 167677714, arrivals 148/148. -/
theorem cell7_arrivals :
    iter 148 167677714 = 1 ∧ iter 148 1509099425 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 167677714 ↔ P 1509099425 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 25180058. -/
theorem cell7_meet : iter 17 167677714 = iter 17 1509099425 := by
  decide +kernel
/-- Cell 8 at j = 1137: u = 419 + 1137*512 = 582563, B = 335556370, arrivals 138/138. -/
theorem cell8_arrivals :
    iter 138 335556370 = 1 ∧ iter 138 3020007329 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 335556370 ↔ P 3020007329 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 21, value 28344539. -/
theorem cell8_meet : iter 21 335556370 = iter 21 3020007329 := by
  decide +kernel
/-- Cell 9 at j = 1137: u = 675 + 1137*1024 = 1164963, B = 671018770, arrivals 169/169. -/
theorem cell9_arrivals :
    iter 169 671018770 = 1 ∧ iter 169 6039168929 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 671018770 ↔ P 6039168929 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 22, value 28340570. -/
theorem cell9_meet : iter 22 671018770 = iter 22 6039168929 := by
  decide +kernel
/-- Cell 10 at j = 1137: u = 163 + 1137*2048 = 2328739, B = 1341353746, arrivals 132/113. -/
theorem cell10_arrivals :
    iter 132 1341353746 = 1 ∧ iter 113 12072183713 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1341353746 ↔ P 12072183713 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1341353746 ≠ iter k 12072183713 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1137: u = 1187 + 1137*4096 = 4658339, B = 2683203346, arrivals 133/217. -/
theorem cell11_arrivals :
    iter 133 2683203346 = 1 ∧ iter 217 24148830113 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2683203346 ↔ P 24148830113 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 216, value 2. -/
theorem cell11_meet : iter 216 2683203346 = iter 216 24148830113 := by
  decide +kernel
/-- Cell 12 at j = 1137: u = 7331 + 1137*8192 = 9321635, B = 5369261842, arrivals 172/194. -/
theorem cell12_arrivals :
    iter 172 5369261842 = 1 ∧ iter 194 48323356577 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5369261842 ↔ P 48323356577 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 193, value 2. -/
theorem cell12_meet : iter 193 5369261842 = iter 193 48323356577 := by
  decide +kernel
/-- Cell 13 at j = 1137: u = 3235 + 1137*16384 = 18631843, B = 10731941650, arrivals 143/265. -/
theorem cell13_arrivals :
    iter 143 10731941650 = 1 ∧ iter 265 96587474849 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10731941650 ↔ P 96587474849 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 264, value 2. -/
theorem cell13_meet : iter 264 10731941650 = iter 264 96587474849 := by
  decide +kernel
/-- Cell 14 at j = 1137: u = 11427 + 1137*32768 = 37268643, B = 21466738450, arrivals 117/117. -/
theorem cell14_arrivals :
    iter 117 21466738450 = 1 ∧ iter 117 193200646049 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21466738450 ↔ P 193200646049 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 76, value 42644. -/
theorem cell14_meet : iter 76 21466738450 = iter 76 193200646049 := by
  decide +kernel
/-- Cell 16 at j = 1137: u = 27811 + 1137*131072 = 149056675, B = 85856644882, arrivals 119/119. -/
theorem cell16_arrivals :
    iter 119 85856644882 = 1 ∧ iter 119 772709803937 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 85856644882 ↔ P 772709803937 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 43, value 3781523. -/
theorem cell16_meet : iter 43 85856644882 = iter 43 772709803937 := by
  decide +kernel
/-- Cell 17 at j = 1137: u = 224419 + 1137*262144 = 298282147, B = 171810516754, arrivals 139/242. -/
theorem cell17_arrivals :
    iter 139 171810516754 = 1 ∧ iter 242 1546294650785 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 171810516754 ↔ P 1546294650785 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 171810516754 ≠ iter k 1546294650785 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1137: u = 93347 + 1137*524288 = 596208803, B = 343416270610, arrivals 151/224. -/
theorem cell18_arrivals :
    iter 151 343416270610 = 1 ∧ iter 224 3090746435489 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 343416270610 ↔ P 3090746435489 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 343416270610 ≠ iter k 3090746435489 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1137: u = 409824419 + 1137*452984832 = 515453578403, B = 296901261160210, arrivals 248/248. -/
theorem cell28_arrivals :
    iter 248 296901261160210 = 1 ∧ iter 248 2672111350441889 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 296901261160210 ↔ P 2672111350441889 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 38, value 46495645634. -/
theorem cell28_meet : iter 38 296901261160210 = iter 38 2672111350441889 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 1137: [0, 1, 6, 10, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1309906 ≠ iter k 11789153 ∧
    iter k 2620306 ≠ iter k 23582753 ∧
    iter k 83885842 ≠ iter k 754972577 ∧
    iter k 1341353746 ≠ iter k 12072183713 ∧
    iter k 171810516754 ≠ iter k 1546294650785 ∧
    iter k 343416270610 ≠ iter k 3090746435489 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell6_never_meet k, cell10_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1137
