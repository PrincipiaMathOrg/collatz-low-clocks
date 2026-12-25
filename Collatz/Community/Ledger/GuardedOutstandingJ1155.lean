set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1155.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1155, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1155 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1155.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1155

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










/-- Cell 0 at j = 1155: u = 0 + 1155*2 = 2310, B = 1330642, arrivals 95/163. -/
theorem cell0_arrivals :
    iter 95 1330642 = 1 ∧ iter 163 11975777 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1330642 ↔ P 11975777 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 162, value 2. -/
theorem cell0_meet : iter 162 1330642 = iter 162 11975777 := by
  decide +kernel
/-- Cell 1 at j = 1155: u = 1 + 1155*4 = 4621, B = 2661778, arrivals 66/150. -/
theorem cell1_arrivals :
    iter 66 2661778 = 1 ∧ iter 150 23956001 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2661778 ↔ P 23956001 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 149, value 2. -/
theorem cell1_meet : iter 149 2661778 = iter 149 23956001 := by
  decide +kernel
/-- Cell 2 at j = 1155: u = 7 + 1155*8 = 9247, B = 5326354, arrivals 81/143. -/
theorem cell2_arrivals :
    iter 81 5326354 = 1 ∧ iter 143 47937185 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5326354 ↔ P 47937185 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 142, value 2. -/
theorem cell2_meet : iter 142 5326354 = iter 142 47937185 := by
  decide +kernel
/-- Cell 3 at j = 1155: u = 11 + 1155*16 = 18491, B = 10650898, arrivals 114/114. -/
theorem cell3_arrivals :
    iter 114 10650898 = 1 ∧ iter 114 95858081 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10650898 ↔ P 95858081 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 77, value 7715. -/
theorem cell3_meet : iter 77 10650898 = iter 77 95858081 := by
  decide +kernel
/-- Cell 4 at j = 1155: u = 19 + 1155*32 = 36979, B = 21299986, arrivals 88/83. -/
theorem cell4_arrivals :
    iter 88 21299986 = 1 ∧ iter 83 191699873 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21299986 ↔ P 191699873 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 21299986 ≠ iter k 191699873 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1155: u = 3 + 1155*64 = 73923, B = 42579730, arrivals 89/100. -/
theorem cell5_arrivals :
    iter 89 42579730 = 1 ∧ iter 100 383217569 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 42579730 ↔ P 383217569 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 42579730 ≠ iter k 383217569 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1155: u = 99 + 1155*128 = 147939, B = 85212946, arrivals 185/136. -/
theorem cell6_arrivals :
    iter 185 85212946 = 1 ∧ iter 136 766916513 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 85212946 ↔ P 766916513 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 85212946 ≠ iter k 766916513 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1155: u = 35 + 1155*256 = 295715, B = 170331922, arrivals 102/102. -/
theorem cell7_arrivals :
    iter 102 170331922 = 1 ∧ iter 102 1532987297 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 170331922 ↔ P 1532987297 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 28, value 9104897. -/
theorem cell7_meet : iter 28 170331922 = iter 28 1532987297 := by
  decide +kernel
/-- Cell 8 at j = 1155: u = 419 + 1155*512 = 591779, B = 340864786, arrivals 65/138. -/
theorem cell8_arrivals :
    iter 65 340864786 = 1 ∧ iter 138 3067783073 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 340864786 ↔ P 3067783073 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 340864786 ≠ iter k 3067783073 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1155: u = 675 + 1155*1024 = 1183395, B = 681635602, arrivals 120/120. -/
theorem cell9_arrivals :
    iter 120 681635602 = 1 ∧ iter 120 6134720417 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 681635602 ↔ P 6134720417 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 37, value 640478. -/
theorem cell9_meet : iter 37 681635602 = iter 37 6134720417 := by
  decide +kernel
/-- Cell 10 at j = 1155: u = 163 + 1155*2048 = 2365603, B = 1362587410, arrivals 105/105. -/
theorem cell10_arrivals :
    iter 105 1362587410 = 1 ∧ iter 105 12263286689 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1362587410 ↔ P 12263286689 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 33, value 2276111. -/
theorem cell10_meet : iter 33 1362587410 = iter 33 12263286689 := by
  decide +kernel
/-- Cell 11 at j = 1155: u = 1187 + 1155*4096 = 4732067, B = 2725670674, arrivals 122/255. -/
theorem cell11_arrivals :
    iter 122 2725670674 = 1 ∧ iter 255 24531036065 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2725670674 ↔ P 24531036065 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 2725670674 ≠ iter k 24531036065 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1155: u = 7331 + 1155*8192 = 9469091, B = 5454196498, arrivals 207/172. -/
theorem cell12_arrivals :
    iter 207 5454196498 = 1 ∧ iter 172 49087768481 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5454196498 ↔ P 49087768481 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 5454196498 ≠ iter k 49087768481 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1155: u = 3235 + 1155*16384 = 18926755, B = 10901810962, arrivals 108/108. -/
theorem cell13_arrivals :
    iter 108 10901810962 = 1 ∧ iter 108 98116298657 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10901810962 ↔ P 98116298657 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 40, value 34571954. -/
theorem cell13_meet : iter 40 10901810962 = iter 40 98116298657 := by
  decide +kernel
/-- Cell 14 at j = 1155: u = 11427 + 1155*32768 = 37858467, B = 21806477074, arrivals 93/182. -/
theorem cell14_arrivals :
    iter 93 21806477074 = 1 ∧ iter 182 196258293665 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21806477074 ↔ P 196258293665 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 21806477074 ≠ iter k 196258293665 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1155: u = 27811 + 1155*131072 = 151415971, B = 87215599378, arrivals 127/111. -/
theorem cell16_arrivals :
    iter 127 87215599378 = 1 ∧ iter 111 784940394401 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 87215599378 ↔ P 784940394401 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 126, value 2. -/
theorem cell16_meet : iter 126 87215599378 = iter 126 784940394401 := by
  decide +kernel
/-- Cell 17 at j = 1155: u = 224419 + 1155*262144 = 303000739, B = 174528425746, arrivals 96/96. -/
theorem cell17_arrivals :
    iter 96 174528425746 = 1 ∧ iter 96 1570755831713 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 174528425746 ↔ P 1570755831713 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 55, value 1368128. -/
theorem cell17_meet : iter 55 174528425746 = iter 55 1570755831713 := by
  decide +kernel
/-- Cell 18 at j = 1155: u = 93347 + 1155*524288 = 605645987, B = 348852088594, arrivals 186/140. -/
theorem cell18_arrivals :
    iter 186 348852088594 = 1 ∧ iter 140 3139668797345 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 348852088594 ↔ P 3139668797345 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 185, value 2. -/
theorem cell18_meet : iter 185 348852088594 = iter 185 3139668797345 := by
  decide +kernel
/-- Cell 28 at j = 1155: u = 409824419 + 1155*452984832 = 523607305379, B = 301597807898386, arrivals 202/202. -/
theorem cell28_arrivals :
    iter 202 301597807898386 = 1 ∧ iter 202 2714380271085473 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 301597807898386 ↔ P 2714380271085473 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 57, value 1773167636. -/
theorem cell28_meet : iter 57 301597807898386 = iter 57 2714380271085473 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 1155: [4, 5, 6, 8, 11, 12, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 21299986 ≠ iter k 191699873 ∧
    iter k 42579730 ≠ iter k 383217569 ∧
    iter k 85212946 ≠ iter k 766916513 ∧
    iter k 340864786 ≠ iter k 3067783073 ∧
    iter k 2725670674 ≠ iter k 24531036065 ∧
    iter k 5454196498 ≠ iter k 49087768481 ∧
    iter k 21806477074 ≠ iter k 196258293665 :=
  ⟨cell4_never_meet k, cell5_never_meet k, cell6_never_meet k, cell8_never_meet k, cell11_never_meet k, cell12_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ1155
