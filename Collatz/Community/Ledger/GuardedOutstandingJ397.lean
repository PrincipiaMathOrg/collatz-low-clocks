set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 397.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 397, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 397 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 397.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ397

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










/-- Cell 0 at j = 397: u = 0 + 397*2 = 794, B = 457426, arrivals 103/92. -/
theorem cell0_arrivals :
    iter 103 457426 = 1 ∧ iter 92 4116833 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 457426 ↔ P 4116833 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 457426 ≠ iter k 4116833 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 397: u = 1 + 397*4 = 1589, B = 915346, arrivals 112/131. -/
theorem cell1_arrivals :
    iter 112 915346 = 1 ∧ iter 131 8238113 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 915346 ↔ P 8238113 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 915346 ≠ iter k 8238113 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 397: u = 7 + 397*8 = 3183, B = 1833490, arrivals 43/75. -/
theorem cell2_arrivals :
    iter 43 1833490 = 1 ∧ iter 75 16501409 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1833490 ↔ P 16501409 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 74, value 2. -/
theorem cell2_meet : iter 74 1833490 = iter 74 16501409 := by
  decide +kernel
/-- Cell 3 at j = 397: u = 11 + 397*16 = 6363, B = 3665170, arrivals 152/152. -/
theorem cell3_arrivals :
    iter 152 3665170 = 1 ∧ iter 152 32986529 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3665170 ↔ P 32986529 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 28, value 587756. -/
theorem cell3_meet : iter 28 3665170 = iter 28 32986529 := by
  decide +kernel
/-- Cell 4 at j = 397: u = 19 + 397*32 = 12723, B = 7328530, arrivals 69/145. -/
theorem cell4_arrivals :
    iter 69 7328530 = 1 ∧ iter 145 65956769 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7328530 ↔ P 65956769 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 144, value 2. -/
theorem cell4_meet : iter 144 7328530 = iter 144 65956769 := by
  decide +kernel
/-- Cell 5 at j = 397: u = 3 + 397*64 = 25411, B = 14636818, arrivals 97/97. -/
theorem cell5_arrivals :
    iter 97 14636818 = 1 ∧ iter 97 131731361 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14636818 ↔ P 131731361 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 41, value 1879868. -/
theorem cell5_meet : iter 41 14636818 = iter 41 131731361 := by
  decide +kernel
/-- Cell 6 at j = 397: u = 99 + 397*128 = 50915, B = 29327122, arrivals 117/155. -/
theorem cell6_arrivals :
    iter 117 29327122 = 1 ∧ iter 155 263944097 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29327122 ↔ P 263944097 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 154, value 2. -/
theorem cell6_meet : iter 154 29327122 = iter 154 263944097 := by
  decide +kernel
/-- Cell 7 at j = 397: u = 35 + 397*256 = 101667, B = 58560274, arrivals 137/156. -/
theorem cell7_arrivals :
    iter 137 58560274 = 1 ∧ iter 156 527042465 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 58560274 ↔ P 527042465 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 58560274 ≠ iter k 527042465 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 397: u = 419 + 397*512 = 203683, B = 117321490, arrivals 130/81. -/
theorem cell8_arrivals :
    iter 130 117321490 = 1 ∧ iter 81 1055893409 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 117321490 ↔ P 1055893409 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 117321490 ≠ iter k 1055893409 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 397: u = 675 + 397*1024 = 407203, B = 234549010, arrivals 74/177. -/
theorem cell9_arrivals :
    iter 74 234549010 = 1 ∧ iter 177 2110941089 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 234549010 ↔ P 2110941089 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 234549010 ≠ iter k 2110941089 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 397: u = 163 + 397*2048 = 813219, B = 468414226, arrivals 121/121. -/
theorem cell10_arrivals :
    iter 121 468414226 = 1 ∧ iter 121 4215728033 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 468414226 ↔ P 4215728033 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 41, value 247574. -/
theorem cell10_meet : iter 41 468414226 = iter 41 4215728033 := by
  decide +kernel
/-- Cell 11 at j = 397: u = 1187 + 397*4096 = 1627299, B = 937324306, arrivals 225/103. -/
theorem cell11_arrivals :
    iter 225 937324306 = 1 ∧ iter 103 8435918753 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 937324306 ↔ P 8435918753 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 224, value 2. -/
theorem cell11_meet : iter 224 937324306 = iter 224 8435918753 := by
  decide +kernel
/-- Cell 12 at j = 397: u = 7331 + 397*8192 = 3259555, B = 1877503762, arrivals 123/207. -/
theorem cell12_arrivals :
    iter 123 1877503762 = 1 ∧ iter 207 16897533857 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1877503762 ↔ P 16897533857 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 206, value 2. -/
theorem cell12_meet : iter 206 1877503762 = iter 206 16897533857 := by
  decide +kernel
/-- Cell 13 at j = 397: u = 3235 + 397*16384 = 6507683, B = 3748425490, arrivals 116/181. -/
theorem cell13_arrivals :
    iter 116 3748425490 = 1 ∧ iter 181 33735829409 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3748425490 ↔ P 33735829409 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 3748425490 ≠ iter k 33735829409 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 397: u = 11427 + 397*32768 = 13020323, B = 7499706130, arrivals 228/228. -/
theorem cell14_arrivals :
    iter 228 7499706130 = 1 ∧ iter 228 67497355169 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7499706130 ↔ P 67497355169 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 104, value 1741637. -/
theorem cell14_meet : iter 104 7499706130 = iter 104 67497355169 := by
  decide +kernel
/-- Cell 16 at j = 397: u = 27811 + 397*131072 = 52063395, B = 29988515602, arrivals 146/184. -/
theorem cell16_arrivals :
    iter 146 29988515602 = 1 ∧ iter 184 269896640417 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29988515602 ↔ P 269896640417 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 183, value 2. -/
theorem cell16_meet : iter 183 29988515602 = iter 183 269896640417 := by
  decide +kernel
/-- Cell 17 at j = 397: u = 224419 + 397*262144 = 104295587, B = 60074258194, arrivals 166/139. -/
theorem cell17_arrivals :
    iter 166 60074258194 = 1 ∧ iter 139 540668323745 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 60074258194 ↔ P 540668323745 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 60074258194 ≠ iter k 540668323745 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 397: u = 93347 + 397*524288 = 208235683, B = 119943753490, arrivals 175/175. -/
theorem cell18_arrivals :
    iter 175 119943753490 = 1 ∧ iter 175 1079493781409 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 119943753490 ↔ P 1079493781409 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 124, value 2153. -/
theorem cell18_meet : iter 124 119943753490 = iter 124 1079493781409 := by
  decide +kernel
/-- Cell 28 at j = 397: u = 409824419 + 397*452984832 = 180244802723, B = 103821006368530, arrivals 161/218. -/
theorem cell28_arrivals :
    iter 161 103821006368530 = 1 ∧ iter 218 934389057316769 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 103821006368530 ↔ P 934389057316769 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 103821006368530 ≠ iter k 934389057316769 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 397: [0, 1, 7, 8, 9, 13, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 457426 ≠ iter k 4116833 ∧
    iter k 915346 ≠ iter k 8238113 ∧
    iter k 58560274 ≠ iter k 527042465 ∧
    iter k 117321490 ≠ iter k 1055893409 ∧
    iter k 234549010 ≠ iter k 2110941089 ∧
    iter k 3748425490 ≠ iter k 33735829409 ∧
    iter k 60074258194 ≠ iter k 540668323745 ∧
    iter k 103821006368530 ≠ iter k 934389057316769 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell7_never_meet k, cell8_never_meet k, cell9_never_meet k, cell13_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ397
