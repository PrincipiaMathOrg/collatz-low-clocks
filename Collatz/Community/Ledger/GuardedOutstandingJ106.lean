set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 106.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 106, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 106 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 106.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ106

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










/-- Cell 0 at j = 106: u = 0 + 106*2 = 212, B = 122194, arrivals 117/125. -/
theorem cell0_arrivals :
    iter 117 122194 = 1 ∧ iter 125 1099745 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 122194 ↔ P 1099745 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 124, value 2. -/
theorem cell0_meet : iter 124 122194 = iter 124 1099745 := by
  decide +kernel
/-- Cell 1 at j = 106: u = 1 + 106*4 = 425, B = 244882, arrivals 118/145. -/
theorem cell1_arrivals :
    iter 118 244882 = 1 ∧ iter 145 2203937 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 244882 ↔ P 2203937 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 244882 ≠ iter k 2203937 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 106: u = 7 + 106*8 = 855, B = 492562, arrivals 138/95. -/
theorem cell2_arrivals :
    iter 138 492562 = 1 ∧ iter 95 4433057 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 492562 ↔ P 4433057 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 492562 ≠ iter k 4433057 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 106: u = 11 + 106*16 = 1707, B = 983314, arrivals 74/158. -/
theorem cell3_arrivals :
    iter 74 983314 = 1 ∧ iter 158 8849825 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 983314 ↔ P 8849825 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 157, value 2. -/
theorem cell3_meet : iter 157 983314 = iter 157 8849825 := by
  decide +kernel
/-- Cell 4 at j = 106: u = 19 + 106*32 = 3411, B = 1964818, arrivals 48/67. -/
theorem cell4_arrivals :
    iter 48 1964818 = 1 ∧ iter 67 17683361 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1964818 ↔ P 17683361 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 1964818 ≠ iter k 17683361 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 106: u = 3 + 106*64 = 6787, B = 3909394, arrivals 95/84. -/
theorem cell5_arrivals :
    iter 95 3909394 = 1 ∧ iter 84 35184545 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3909394 ↔ P 35184545 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 3909394 ≠ iter k 35184545 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 106: u = 99 + 106*128 = 13667, B = 7872274, arrivals 115/115. -/
theorem cell6_arrivals :
    iter 115 7872274 = 1 ∧ iter 115 70850465 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7872274 ↔ P 70850465 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 24, value 2244287. -/
theorem cell6_meet : iter 24 7872274 = iter 24 70850465 := by
  decide +kernel
/-- Cell 7 at j = 106: u = 35 + 106*256 = 27171, B = 15650578, arrivals 132/67. -/
theorem cell7_arrivals :
    iter 132 15650578 = 1 ∧ iter 67 140855201 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15650578 ↔ P 140855201 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 15650578 ≠ iter k 140855201 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 106: u = 419 + 106*512 = 54691, B = 31502098, arrivals 133/133. -/
theorem cell8_arrivals :
    iter 133 31502098 = 1 ∧ iter 133 283518881 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31502098 ↔ P 283518881 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 21, value 7982975. -/
theorem cell8_meet : iter 21 31502098 = iter 21 283518881 := by
  decide +kernel
/-- Cell 9 at j = 106: u = 675 + 106*1024 = 109219, B = 62910226, arrivals 118/118. -/
theorem cell9_arrivals :
    iter 118 62910226 = 1 ∧ iter 118 566192033 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 62910226 ↔ P 566192033 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 32, value 5674718. -/
theorem cell9_meet : iter 32 62910226 = iter 32 566192033 := by
  decide +kernel
/-- Cell 10 at j = 106: u = 163 + 106*2048 = 217251, B = 125136658, arrivals 135/108. -/
theorem cell10_arrivals :
    iter 135 125136658 = 1 ∧ iter 108 1126229921 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 125136658 ↔ P 1126229921 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 125136658 ≠ iter k 1126229921 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 106: u = 1187 + 106*4096 = 435363, B = 250769170, arrivals 155/155. -/
theorem cell11_arrivals :
    iter 155 250769170 = 1 ∧ iter 155 2256922529 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 250769170 ↔ P 2256922529 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 57, value 1074791. -/
theorem cell11_meet : iter 57 250769170 = iter 57 2256922529 := by
  decide +kernel
/-- Cell 12 at j = 106: u = 7331 + 106*8192 = 875683, B = 504393490, arrivals 105/205. -/
theorem cell12_arrivals :
    iter 105 504393490 = 1 ∧ iter 205 4539541409 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 504393490 ↔ P 4539541409 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 204, value 2. -/
theorem cell12_meet : iter 204 504393490 = iter 204 4539541409 := by
  decide +kernel
/-- Cell 13 at j = 106: u = 3235 + 106*16384 = 1739939, B = 1002204946, arrivals 111/138. -/
theorem cell13_arrivals :
    iter 111 1002204946 = 1 ∧ iter 138 9019844513 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1002204946 ↔ P 9019844513 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 1002204946 ≠ iter k 9019844513 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 106: u = 11427 + 106*32768 = 3484835, B = 2007265042, arrivals 139/123. -/
theorem cell14_arrivals :
    iter 139 2007265042 = 1 ∧ iter 123 18065385377 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2007265042 ↔ P 18065385377 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 138, value 2. -/
theorem cell14_meet : iter 138 2007265042 = iter 138 18065385377 := by
  decide +kernel
/-- Cell 16 at j = 106: u = 27811 + 106*131072 = 13921443, B = 8018751250, arrivals 144/125. -/
theorem cell16_arrivals :
    iter 144 8018751250 = 1 ∧ iter 125 72168761249 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8018751250 ↔ P 72168761249 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 8018751250 ≠ iter k 72168761249 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 106: u = 224419 + 106*262144 = 28011683, B = 16134729490, arrivals 134/142. -/
theorem cell17_arrivals :
    iter 134 16134729490 = 1 ∧ iter 142 145212565409 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16134729490 ↔ P 145212565409 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 141, value 2. -/
theorem cell17_meet : iter 141 16134729490 = iter 141 145212565409 := by
  decide +kernel
/-- Cell 18 at j = 106: u = 93347 + 106*524288 = 55667875, B = 32064696082, arrivals 165/165. -/
theorem cell18_arrivals :
    iter 165 32064696082 = 1 ∧ iter 165 288582264737 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32064696082 ↔ P 288582264737 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 126, value 104834. -/
theorem cell18_meet : iter 126 32064696082 = iter 126 288582264737 := by
  decide +kernel
/-- Cell 28 at j = 106: u = 409824419 + 106*452984832 = 48426216611, B = 27893500768018, arrivals 148/197. -/
theorem cell28_arrivals :
    iter 148 27893500768018 = 1 ∧ iter 197 251041506912161 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27893500768018 ↔ P 251041506912161 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 27893500768018 ≠ iter k 251041506912161 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 9 opposite-parity cells at j = 106: [1, 2, 4, 5, 7, 10, 13, 16, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 244882 ≠ iter k 2203937 ∧
    iter k 492562 ≠ iter k 4433057 ∧
    iter k 1964818 ≠ iter k 17683361 ∧
    iter k 3909394 ≠ iter k 35184545 ∧
    iter k 15650578 ≠ iter k 140855201 ∧
    iter k 125136658 ≠ iter k 1126229921 ∧
    iter k 1002204946 ≠ iter k 9019844513 ∧
    iter k 8018751250 ≠ iter k 72168761249 ∧
    iter k 27893500768018 ≠ iter k 251041506912161 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell4_never_meet k, cell5_never_meet k, cell7_never_meet k, cell10_never_meet k, cell13_never_meet k, cell16_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ106
