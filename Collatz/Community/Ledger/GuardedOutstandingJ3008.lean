set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3008.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3008, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3008 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3008.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3008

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










/-- Cell 0 at j = 3008: u = 0 + 3008*2 = 6016, B = 3465298, arrivals 71/106. -/
theorem cell0_arrivals :
    iter 71 3465298 = 1 ∧ iter 106 31187681 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3465298 ↔ P 31187681 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3465298 ≠ iter k 31187681 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3008: u = 1 + 3008*4 = 12033, B = 6931090, arrivals 88/107. -/
theorem cell1_arrivals :
    iter 88 6931090 = 1 ∧ iter 107 62379809 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6931090 ↔ P 62379809 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 6931090 ≠ iter k 62379809 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3008: u = 7 + 3008*8 = 24071, B = 13864978, arrivals 108/127. -/
theorem cell2_arrivals :
    iter 108 13864978 = 1 ∧ iter 127 124784801 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13864978 ↔ P 124784801 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 13864978 ≠ iter k 124784801 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3008: u = 11 + 3008*16 = 48139, B = 27728146, arrivals 109/155. -/
theorem cell3_arrivals :
    iter 109 27728146 = 1 ∧ iter 155 249553313 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27728146 ↔ P 249553313 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 154, value 2. -/
theorem cell3_meet : iter 154 27728146 = iter 154 249553313 := by
  decide +kernel
/-- Cell 4 at j = 3008: u = 19 + 3008*32 = 96275, B = 55454482, arrivals 110/156. -/
theorem cell4_arrivals :
    iter 110 55454482 = 1 ∧ iter 156 499090337 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 55454482 ↔ P 499090337 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 155, value 2. -/
theorem cell4_meet : iter 155 55454482 = iter 155 499090337 := by
  decide +kernel
/-- Cell 5 at j = 3008: u = 3 + 3008*64 = 192515, B = 110888722, arrivals 111/111. -/
theorem cell5_arrivals :
    iter 111 110888722 = 1 ∧ iter 111 997998497 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 110888722 ↔ P 997998497 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 19, value 12489068. -/
theorem cell5_meet : iter 19 110888722 = iter 19 997998497 := by
  decide +kernel
/-- Cell 6 at j = 3008: u = 99 + 3008*128 = 385123, B = 221830930, arrivals 158/261. -/
theorem cell6_arrivals :
    iter 158 221830930 = 1 ∧ iter 261 1996478369 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 221830930 ↔ P 1996478369 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 221830930 ≠ iter k 1996478369 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3008: u = 35 + 3008*256 = 770083, B = 443567890, arrivals 159/159. -/
theorem cell7_arrivals :
    iter 159 443567890 = 1 ∧ iter 159 3992111009 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 443567890 ↔ P 3992111009 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 44406875. -/
theorem cell7_meet : iter 16 443567890 = iter 16 3992111009 := by
  decide +kernel
/-- Cell 8 at j = 3008: u = 419 + 3008*512 = 1540515, B = 887336722, arrivals 152/152. -/
theorem cell8_arrivals :
    iter 152 887336722 = 1 ∧ iter 152 7986030497 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 887336722 ↔ P 7986030497 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 66625400. -/
theorem cell8_meet : iter 18 887336722 = iter 18 7986030497 := by
  decide +kernel
/-- Cell 9 at j = 3008: u = 675 + 3008*1024 = 3080867, B = 1774579474, arrivals 153/153. -/
theorem cell9_arrivals :
    iter 153 1774579474 = 1 ∧ iter 153 15971215265 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1774579474 ↔ P 15971215265 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 87, value 47. -/
theorem cell9_meet : iter 87 1774579474 = iter 87 15971215265 := by
  decide +kernel
/-- Cell 10 at j = 3008: u = 163 + 3008*2048 = 6160547, B = 3548475154, arrivals 130/162. -/
theorem cell10_arrivals :
    iter 130 3548475154 = 1 ∧ iter 162 31936276385 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3548475154 ↔ P 31936276385 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 161, value 2. -/
theorem cell10_meet : iter 161 3548475154 = iter 161 31936276385 := by
  decide +kernel
/-- Cell 11 at j = 3008: u = 1187 + 3008*4096 = 12321955, B = 7097446162, arrivals 266/163. -/
theorem cell11_arrivals :
    iter 266 7097446162 = 1 ∧ iter 163 63877015457 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7097446162 ↔ P 63877015457 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 7097446162 ≠ iter k 63877015457 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3008: u = 7331 + 3008*8192 = 24648867, B = 14197747474, arrivals 156/118. -/
theorem cell12_arrivals :
    iter 156 14197747474 = 1 ∧ iter 118 127779727265 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14197747474 ↔ P 127779727265 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 155, value 2. -/
theorem cell12_meet : iter 155 14197747474 = iter 155 127779727265 := by
  decide +kernel
/-- Cell 13 at j = 3008: u = 3235 + 3008*16384 = 49286307, B = 28388912914, arrivals 184/122. -/
theorem cell13_arrivals :
    iter 184 28388912914 = 1 ∧ iter 122 255500216225 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28388912914 ↔ P 255500216225 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 183, value 2. -/
theorem cell13_meet : iter 183 28388912914 = iter 183 255500216225 := by
  decide +kernel
/-- Cell 14 at j = 3008: u = 11427 + 3008*32768 = 98577571, B = 56780680978, arrivals 223/261. -/
theorem cell14_arrivals :
    iter 223 56780680978 = 1 ∧ iter 261 511026128801 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 56780680978 ↔ P 511026128801 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 260, value 2. -/
theorem cell14_meet : iter 260 56780680978 = iter 260 511026128801 := by
  decide +kernel
/-- Cell 16 at j = 3008: u = 27811 + 3008*131072 = 394292387, B = 227112414994, arrivals 187/244. -/
theorem cell16_arrivals :
    iter 187 227112414994 = 1 ∧ iter 244 2044011734945 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 227112414994 ↔ P 2044011734945 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 227112414994 ≠ iter k 2044011734945 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3008: u = 224419 + 3008*262144 = 788753571, B = 454322056978, arrivals 153/199. -/
theorem cell17_arrivals :
    iter 153 454322056978 = 1 ∧ iter 199 4088898512801 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 454322056978 ↔ P 4088898512801 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 198, value 2. -/
theorem cell17_meet : iter 198 454322056978 = iter 198 4088898512801 := by
  decide +kernel
/-- Cell 18 at j = 3008: u = 93347 + 3008*524288 = 1577151651, B = 908439351058, arrivals 89/162. -/
theorem cell18_arrivals :
    iter 89 908439351058 = 1 ∧ iter 162 8175954159521 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 908439351058 ↔ P 8175954159521 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 908439351058 ≠ iter k 8175954159521 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3008: u = 409824419 + 3008*452984832 = 1362988199075, B = 785081202667282, arrivals 213/213. -/
theorem cell28_arrivals :
    iter 213 785081202667282 = 1 ∧ iter 213 7065730824005537 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 785081202667282 ↔ P 7065730824005537 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 58, value 560805768506. -/
theorem cell28_meet : iter 58 785081202667282 = iter 58 7065730824005537 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 3008: [0, 1, 2, 6, 11, 16, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3465298 ≠ iter k 31187681 ∧
    iter k 6931090 ≠ iter k 62379809 ∧
    iter k 13864978 ≠ iter k 124784801 ∧
    iter k 221830930 ≠ iter k 1996478369 ∧
    iter k 7097446162 ≠ iter k 63877015457 ∧
    iter k 227112414994 ≠ iter k 2044011734945 ∧
    iter k 908439351058 ≠ iter k 8175954159521 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell6_never_meet k, cell11_never_meet k, cell16_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3008
