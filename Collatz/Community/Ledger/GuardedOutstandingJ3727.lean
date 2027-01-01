set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3727.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3727, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3727 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3727.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3727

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










/-- Cell 0 at j = 3727: u = 0 + 3727*2 = 7454, B = 4293586, arrivals 81/92. -/
theorem cell0_arrivals :
    iter 81 4293586 = 1 ∧ iter 92 38642273 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4293586 ↔ P 38642273 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4293586 ≠ iter k 38642273 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3727: u = 1 + 3727*4 = 14909, B = 8587666, arrivals 85/139. -/
theorem cell1_arrivals :
    iter 85 8587666 = 1 ∧ iter 139 77288993 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8587666 ↔ P 77288993 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 138, value 2. -/
theorem cell1_meet : iter 138 8587666 = iter 138 77288993 := by
  decide +kernel
/-- Cell 2 at j = 3727: u = 7 + 3727*8 = 29823, B = 17178130, arrivals 140/102. -/
theorem cell2_arrivals :
    iter 140 17178130 = 1 ∧ iter 102 154603169 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17178130 ↔ P 154603169 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 139, value 2. -/
theorem cell2_meet : iter 139 17178130 = iter 139 154603169 := by
  decide +kernel
/-- Cell 3 at j = 3727: u = 11 + 3727*16 = 59643, B = 34354450, arrivals 76/122. -/
theorem cell3_arrivals :
    iter 76 34354450 = 1 ∧ iter 122 309190049 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34354450 ↔ P 309190049 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 121, value 2. -/
theorem cell3_meet : iter 121 34354450 = iter 121 309190049 := by
  decide +kernel
/-- Cell 4 at j = 3727: u = 19 + 3727*32 = 119283, B = 68707090, arrivals 115/142. -/
theorem cell4_arrivals :
    iter 115 68707090 = 1 ∧ iter 142 618363809 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 68707090 ↔ P 618363809 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 68707090 ≠ iter k 618363809 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3727: u = 3 + 3727*64 = 238531, B = 137393938, arrivals 227/124. -/
theorem cell5_arrivals :
    iter 227 137393938 = 1 ∧ iter 124 1236545441 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 137393938 ↔ P 1236545441 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 137393938 ≠ iter k 1236545441 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3727: u = 99 + 3727*128 = 477155, B = 274841362, arrivals 220/136. -/
theorem cell6_arrivals :
    iter 220 274841362 = 1 ∧ iter 136 2473572257 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 274841362 ↔ P 2473572257 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 219, value 2. -/
theorem cell6_meet : iter 219 274841362 = iter 219 2473572257 := by
  decide +kernel
/-- Cell 7 at j = 3727: u = 35 + 3727*256 = 954147, B = 549588754, arrivals 107/107. -/
theorem cell7_arrivals :
    iter 107 549588754 = 1 ∧ iter 107 4946298785 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 549588754 ↔ P 4946298785 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 123797099. -/
theorem cell7_meet : iter 18 549588754 = iter 18 4946298785 := by
  decide +kernel
/-- Cell 8 at j = 3727: u = 419 + 3727*512 = 1908643, B = 1099378450, arrivals 108/108. -/
theorem cell8_arrivals :
    iter 108 1099378450 = 1 ∧ iter 108 9894406049 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1099378450 ↔ P 9894406049 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 28, value 58766006. -/
theorem cell8_meet : iter 28 1099378450 = iter 28 9894406049 := by
  decide +kernel
/-- Cell 9 at j = 3727: u = 675 + 3727*1024 = 3817123, B = 2198662930, arrivals 166/150. -/
theorem cell9_arrivals :
    iter 166 2198662930 = 1 ∧ iter 150 19787966369 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2198662930 ↔ P 19787966369 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 165, value 2. -/
theorem cell9_meet : iter 165 2198662930 = iter 165 19787966369 := by
  decide +kernel
/-- Cell 10 at j = 3727: u = 163 + 3727*2048 = 7633059, B = 4396642066, arrivals 129/213. -/
theorem cell10_arrivals :
    iter 129 4396642066 = 1 ∧ iter 213 39569778593 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4396642066 ↔ P 39569778593 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 212, value 2. -/
theorem cell10_meet : iter 212 4396642066 = iter 212 39569778593 := by
  decide +kernel
/-- Cell 11 at j = 3727: u = 1187 + 3727*4096 = 15266979, B = 8793779986, arrivals 149/114. -/
theorem cell11_arrivals :
    iter 149 8793779986 = 1 ∧ iter 114 79144019873 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8793779986 ↔ P 79144019873 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 8793779986 ≠ iter k 79144019873 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3727: u = 7331 + 3727*8192 = 30538915, B = 17590415122, arrivals 142/150. -/
theorem cell12_arrivals :
    iter 142 17590415122 = 1 ∧ iter 150 158313736097 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17590415122 ↔ P 158313736097 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 149, value 2. -/
theorem cell12_meet : iter 149 17590415122 = iter 149 158313736097 := by
  decide +kernel
/-- Cell 13 at j = 3727: u = 3235 + 3727*16384 = 61066403, B = 35174248210, arrivals 170/151. -/
theorem cell13_arrivals :
    iter 170 35174248210 = 1 ∧ iter 151 316568233889 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35174248210 ↔ P 316568233889 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 35174248210 ≠ iter k 316568233889 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3727: u = 11427 + 3727*32768 = 122137763, B = 70351351570, arrivals 152/217. -/
theorem cell14_arrivals :
    iter 152 70351351570 = 1 ∧ iter 217 633162164129 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 70351351570 ↔ P 633162164129 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 70351351570 ≠ iter k 633162164129 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3727: u = 27811 + 3727*131072 = 488533155, B = 281395097362, arrivals 154/154. -/
theorem cell16_arrivals :
    iter 154 281395097362 = 1 ∧ iter 154 2532555876257 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 281395097362 ↔ P 2532555876257 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 39, value 22033667. -/
theorem cell16_meet : iter 39 281395097362 = iter 39 2532555876257 := by
  decide +kernel
/-- Cell 17 at j = 3727: u = 224419 + 3727*262144 = 977235107, B = 562887421714, arrivals 174/155. -/
theorem cell17_arrivals :
    iter 174 562887421714 = 1 ∧ iter 155 5065986795425 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 562887421714 ↔ P 5065986795425 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 562887421714 ≠ iter k 5065986795425 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3727: u = 93347 + 3727*524288 = 1954114723, B = 1125570080530, arrivals 259/156. -/
theorem cell18_arrivals :
    iter 259 1125570080530 = 1 ∧ iter 156 10130130724769 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1125570080530 ↔ P 10130130724769 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1125570080530 ≠ iter k 10130130724769 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3727: u = 409824419 + 3727*452984832 = 1688684293283, B = 972682152931090, arrivals 142/191. -/
theorem cell28_arrivals :
    iter 142 972682152931090 = 1 ∧ iter 191 8754139376379809 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 972682152931090 ↔ P 8754139376379809 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 972682152931090 ≠ iter k 8754139376379809 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 9 opposite-parity cells at j = 3727: [0, 4, 5, 11, 13, 14, 17, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4293586 ≠ iter k 38642273 ∧
    iter k 68707090 ≠ iter k 618363809 ∧
    iter k 137393938 ≠ iter k 1236545441 ∧
    iter k 8793779986 ≠ iter k 79144019873 ∧
    iter k 35174248210 ≠ iter k 316568233889 ∧
    iter k 70351351570 ≠ iter k 633162164129 ∧
    iter k 562887421714 ≠ iter k 5065986795425 ∧
    iter k 1125570080530 ≠ iter k 10130130724769 ∧
    iter k 972682152931090 ≠ iter k 8754139376379809 :=
  ⟨cell0_never_meet k, cell4_never_meet k, cell5_never_meet k, cell11_never_meet k, cell13_never_meet k, cell14_never_meet k, cell17_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3727
