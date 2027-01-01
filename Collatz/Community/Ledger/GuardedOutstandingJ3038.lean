set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3038.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3038, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3038 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3038.  For the 2 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3038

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










/-- Cell 0 at j = 3038: u = 0 + 3038*2 = 6076, B = 3499858, arrivals 125/125. -/
theorem cell0_arrivals :
    iter 125 3499858 = 1 ∧ iter 125 31498721 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3499858 ↔ P 31498721 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 17, value 525572. -/
theorem cell0_meet : iter 17 3499858 = iter 17 31498721 := by
  decide +kernel
/-- Cell 1 at j = 3038: u = 1 + 3038*4 = 12153, B = 7000210, arrivals 118/118. -/
theorem cell1_arrivals :
    iter 118 7000210 = 1 ∧ iter 118 63001889 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7000210 ↔ P 63001889 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 29, value 15154634. -/
theorem cell1_meet : iter 29 7000210 = iter 29 63001889 := by
  decide +kernel
/-- Cell 2 at j = 3038: u = 7 + 3038*8 = 24311, B = 14003218, arrivals 127/119. -/
theorem cell2_arrivals :
    iter 127 14003218 = 1 ∧ iter 119 126028961 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14003218 ↔ P 126028961 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 126, value 2. -/
theorem cell2_meet : iter 126 14003218 = iter 126 126028961 := by
  decide +kernel
/-- Cell 3 at j = 3038: u = 11 + 3038*16 = 48619, B = 28004626, arrivals 104/120. -/
theorem cell3_arrivals :
    iter 104 28004626 = 1 ∧ iter 120 252041633 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28004626 ↔ P 252041633 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 119, value 2. -/
theorem cell3_meet : iter 119 28004626 = iter 119 252041633 := by
  decide +kernel
/-- Cell 4 at j = 3038: u = 19 + 3038*32 = 97235, B = 56007442, arrivals 105/129. -/
theorem cell4_arrivals :
    iter 105 56007442 = 1 ∧ iter 129 504066977 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 56007442 ↔ P 504066977 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 128, value 2. -/
theorem cell4_meet : iter 128 56007442 = iter 128 504066977 := by
  decide +kernel
/-- Cell 5 at j = 3038: u = 3 + 3038*64 = 194435, B = 111994642, arrivals 176/122. -/
theorem cell5_arrivals :
    iter 176 111994642 = 1 ∧ iter 122 1007951777 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 111994642 ↔ P 1007951777 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 175, value 2. -/
theorem cell5_meet : iter 175 111994642 = iter 175 1007951777 := by
  decide +kernel
/-- Cell 6 at j = 3038: u = 99 + 3038*128 = 388963, B = 224042770, arrivals 107/123. -/
theorem cell6_arrivals :
    iter 107 224042770 = 1 ∧ iter 123 2016384929 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 224042770 ↔ P 2016384929 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 122, value 2. -/
theorem cell6_meet : iter 122 224042770 = iter 122 2016384929 := by
  decide +kernel
/-- Cell 7 at j = 3038: u = 35 + 3038*256 = 777763, B = 447991570, arrivals 108/132. -/
theorem cell7_arrivals :
    iter 108 447991570 = 1 ∧ iter 132 4031924129 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 447991570 ↔ P 4031924129 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 131, value 2. -/
theorem cell7_meet : iter 131 447991570 = iter 131 4031924129 := by
  decide +kernel
/-- Cell 8 at j = 3038: u = 419 + 3038*512 = 1555875, B = 896184082, arrivals 179/179. -/
theorem cell8_arrivals :
    iter 179 896184082 = 1 ∧ iter 179 8065656737 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 896184082 ↔ P 8065656737 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 100934552. -/
theorem cell8_meet : iter 19 896184082 = iter 19 8065656737 := by
  decide +kernel
/-- Cell 9 at j = 3038: u = 675 + 3038*1024 = 3111587, B = 1792274194, arrivals 115/126. -/
theorem cell9_arrivals :
    iter 115 1792274194 = 1 ∧ iter 126 16130467745 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1792274194 ↔ P 16130467745 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1792274194 ≠ iter k 16130467745 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3038: u = 163 + 3038*2048 = 6221987, B = 3583864594, arrivals 143/211. -/
theorem cell10_arrivals :
    iter 143 3583864594 = 1 ∧ iter 211 32254781345 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3583864594 ↔ P 32254781345 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 210, value 2. -/
theorem cell10_meet : iter 210 3583864594 = iter 210 32254781345 := by
  decide +kernel
/-- Cell 11 at j = 3038: u = 1187 + 3038*4096 = 12444835, B = 7168225042, arrivals 112/128. -/
theorem cell11_arrivals :
    iter 112 7168225042 = 1 ∧ iter 128 64514025377 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7168225042 ↔ P 64514025377 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 127, value 2. -/
theorem cell11_meet : iter 127 7168225042 = iter 127 64514025377 := by
  decide +kernel
/-- Cell 12 at j = 3038: u = 7331 + 3038*8192 = 24894627, B = 14339305234, arrivals 129/213. -/
theorem cell12_arrivals :
    iter 129 14339305234 = 1 ∧ iter 213 129053747105 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14339305234 ↔ P 129053747105 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 212, value 2. -/
theorem cell12_meet : iter 212 14339305234 = iter 212 129053747105 := by
  decide +kernel
/-- Cell 13 at j = 3038: u = 3235 + 3038*16384 = 49777827, B = 28672028434, arrivals 130/130. -/
theorem cell13_arrivals :
    iter 130 28672028434 = 1 ∧ iter 130 258048255905 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28672028434 ↔ P 258048255905 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 62, value 34562099. -/
theorem cell13_meet : iter 62 28672028434 = iter 62 258048255905 := by
  decide +kernel
/-- Cell 14 at j = 3038: u = 11427 + 3038*32768 = 99560611, B = 57346912018, arrivals 147/147. -/
theorem cell14_arrivals :
    iter 147 57346912018 = 1 ∧ iter 147 516122208161 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 57346912018 ↔ P 516122208161 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 64, value 17281910. -/
theorem cell14_meet : iter 64 57346912018 = iter 64 516122208161 := by
  decide +kernel
/-- Cell 16 at j = 3038: u = 27811 + 3038*131072 = 398224547, B = 229377339154, arrivals 133/133. -/
theorem cell16_arrivals :
    iter 133 229377339154 = 1 ∧ iter 133 2064396052385 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 229377339154 ↔ P 2064396052385 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 44, value 409164839. -/
theorem cell16_meet : iter 44 229377339154 = iter 44 2064396052385 := by
  decide +kernel
/-- Cell 17 at j = 3038: u = 224419 + 3038*262144 = 796617891, B = 458851905298, arrivals 104/134. -/
theorem cell17_arrivals :
    iter 104 458851905298 = 1 ∧ iter 134 4129667147681 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 458851905298 ↔ P 4129667147681 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 133, value 2. -/
theorem cell17_meet : iter 133 458851905298 = iter 133 4129667147681 := by
  decide +kernel
/-- Cell 18 at j = 3038: u = 93347 + 3038*524288 = 1592880291, B = 917499047698, arrivals 119/200. -/
theorem cell18_arrivals :
    iter 119 917499047698 = 1 ∧ iter 200 8257491429281 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 917499047698 ↔ P 8257491429281 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 917499047698 ≠ iter k 8257491429281 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3038: u = 409824419 + 3038*452984832 = 1376577744035, B = 792908780564242, arrivals 224/208. -/
theorem cell28_arrivals :
    iter 224 792908780564242 = 1 ∧ iter 208 7136179025078177 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 792908780564242 ↔ P 7136179025078177 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 223, value 2. -/
theorem cell28_meet : iter 223 792908780564242 = iter 223 7136179025078177 := by
  decide +kernel
/-- The 2 opposite-parity cells at j = 3038: [9, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1792274194 ≠ iter k 16130467745 ∧
    iter k 917499047698 ≠ iter k 8257491429281 :=
  ⟨cell9_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3038
