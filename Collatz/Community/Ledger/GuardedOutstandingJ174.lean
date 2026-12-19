set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 174.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 174, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 174 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 174.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ174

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










/-- Cell 0 at j = 174: u = 0 + 174*2 = 348, B = 200530, arrivals 113/78. -/
theorem cell0_arrivals :
    iter 113 200530 = 1 ∧ iter 78 1804769 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 200530 ↔ P 1804769 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 200530 ≠ iter k 1804769 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 174: u = 1 + 174*4 = 697, B = 401554, arrivals 79/95. -/
theorem cell1_arrivals :
    iter 79 401554 = 1 ∧ iter 95 3613985 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 401554 ↔ P 3613985 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 94, value 2. -/
theorem cell1_meet : iter 94 401554 = iter 94 3613985 := by
  decide +kernel
/-- Cell 2 at j = 174: u = 7 + 174*8 = 1399, B = 805906, arrivals 50/88. -/
theorem cell2_arrivals :
    iter 50 805906 = 1 ∧ iter 88 7253153 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 805906 ↔ P 7253153 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 87, value 2. -/
theorem cell2_meet : iter 87 805906 = iter 87 7253153 := by
  decide +kernel
/-- Cell 3 at j = 174: u = 11 + 174*16 = 2795, B = 1610002, arrivals 81/146. -/
theorem cell3_arrivals :
    iter 81 1610002 = 1 ∧ iter 146 14490017 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1610002 ↔ P 14490017 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 1610002 ≠ iter k 14490017 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 174: u = 19 + 174*32 = 5587, B = 3218194, arrivals 82/155. -/
theorem cell4_arrivals :
    iter 82 3218194 = 1 ∧ iter 155 28963745 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3218194 ↔ P 28963745 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 3218194 ≠ iter k 28963745 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 174: u = 3 + 174*64 = 11139, B = 6416146, arrivals 156/156. -/
theorem cell5_arrivals :
    iter 156 6416146 = 1 ∧ iter 156 57745313 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6416146 ↔ P 57745313 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 36, value 36173. -/
theorem cell5_meet : iter 36 6416146 = iter 36 57745313 := by
  decide +kernel
/-- Cell 6 at j = 174: u = 99 + 174*128 = 22371, B = 12885778, arrivals 103/103. -/
theorem cell6_arrivals :
    iter 103 12885778 = 1 ∧ iter 103 115972001 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12885778 ↔ P 115972001 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 91, value 416. -/
theorem cell6_meet : iter 91 12885778 = iter 91 115972001 := by
  decide +kernel
/-- Cell 7 at j = 174: u = 35 + 174*256 = 44579, B = 25677586, arrivals 166/166. -/
theorem cell7_arrivals :
    iter 166 25677586 = 1 ∧ iter 166 231098273 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25677586 ↔ P 231098273 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 26, value 610031. -/
theorem cell7_meet : iter 26 25677586 = iter 26 231098273 := by
  decide +kernel
/-- Cell 8 at j = 174: u = 419 + 174*512 = 89507, B = 51556114, arrivals 86/86. -/
theorem cell8_arrivals :
    iter 86 51556114 = 1 ∧ iter 86 464005025 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 51556114 ↔ P 464005025 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 5806613. -/
theorem cell8_meet : iter 19 51556114 = iter 19 464005025 := by
  decide +kernel
/-- Cell 9 at j = 174: u = 675 + 174*1024 = 178851, B = 103018258, arrivals 198/198. -/
theorem cell9_arrivals :
    iter 198 103018258 = 1 ∧ iter 198 927164321 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 103018258 ↔ P 927164321 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 40, value 2940239. -/
theorem cell9_meet : iter 40 103018258 = iter 40 927164321 := by
  decide +kernel
/-- Cell 10 at j = 174: u = 163 + 174*2048 = 356515, B = 205352722, arrivals 72/199. -/
theorem cell10_arrivals :
    iter 72 205352722 = 1 ∧ iter 199 1848174497 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 205352722 ↔ P 1848174497 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 205352722 ≠ iter k 1848174497 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 174: u = 1187 + 174*4096 = 713891, B = 411201298, arrivals 73/238. -/
theorem cell11_arrivals :
    iter 73 411201298 = 1 ∧ iter 238 3700811681 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 411201298 ↔ P 3700811681 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 411201298 ≠ iter k 3700811681 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 174: u = 7331 + 174*8192 = 1432739, B = 825257746, arrivals 98/163. -/
theorem cell12_arrivals :
    iter 98 825257746 = 1 ∧ iter 163 7427319713 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 825257746 ↔ P 7427319713 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 825257746 ≠ iter k 7427319713 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 174: u = 3235 + 174*16384 = 2854051, B = 1643933458, arrivals 145/145. -/
theorem cell13_arrivals :
    iter 145 1643933458 = 1 ∧ iter 145 14795401121 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1643933458 ↔ P 14795401121 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 66, value 13763. -/
theorem cell13_meet : iter 66 1643933458 = iter 66 14795401121 := by
  decide +kernel
/-- Cell 14 at j = 174: u = 11427 + 174*32768 = 5713059, B = 3290722066, arrivals 176/146. -/
theorem cell14_arrivals :
    iter 176 3290722066 = 1 ∧ iter 146 29616498593 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3290722066 ↔ P 29616498593 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 175, value 2. -/
theorem cell14_meet : iter 175 3290722066 = iter 175 29616498593 := by
  decide +kernel
/-- Cell 16 at j = 174: u = 27811 + 174*131072 = 22834339, B = 13152579346, arrivals 148/167. -/
theorem cell16_arrivals :
    iter 148 13152579346 = 1 ∧ iter 167 118373214113 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13152579346 ↔ P 118373214113 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 13152579346 ≠ iter k 118373214113 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 174: u = 224419 + 174*262144 = 45837475, B = 26402385682, arrivals 111/114. -/
theorem cell17_arrivals :
    iter 111 26402385682 = 1 ∧ iter 114 237621471137 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26402385682 ↔ P 237621471137 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 26402385682 ≠ iter k 237621471137 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 174: u = 93347 + 174*524288 = 91319459, B = 52600008466, arrivals 169/207. -/
theorem cell18_arrivals :
    iter 169 52600008466 = 1 ∧ iter 207 473400076193 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 52600008466 ↔ P 473400076193 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 206, value 2. -/
theorem cell18_meet : iter 206 52600008466 = iter 206 473400076193 := by
  decide +kernel
/-- Cell 28 at j = 174: u = 409824419 + 174*452984832 = 79229185187, B = 45636010667794, arrivals 220/201. -/
theorem cell28_arrivals :
    iter 220 45636010667794 = 1 ∧ iter 201 410724096010145 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 45636010667794 ↔ P 410724096010145 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 45636010667794 ≠ iter k 410724096010145 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 9 opposite-parity cells at j = 174: [0, 3, 4, 10, 11, 12, 16, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 200530 ≠ iter k 1804769 ∧
    iter k 1610002 ≠ iter k 14490017 ∧
    iter k 3218194 ≠ iter k 28963745 ∧
    iter k 205352722 ≠ iter k 1848174497 ∧
    iter k 411201298 ≠ iter k 3700811681 ∧
    iter k 825257746 ≠ iter k 7427319713 ∧
    iter k 13152579346 ≠ iter k 118373214113 ∧
    iter k 26402385682 ≠ iter k 237621471137 ∧
    iter k 45636010667794 ≠ iter k 410724096010145 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell4_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell16_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ174
