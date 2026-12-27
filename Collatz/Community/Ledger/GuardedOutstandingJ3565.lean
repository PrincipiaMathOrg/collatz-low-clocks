set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3565.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3565, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3565 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3565.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3565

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










/-- Cell 0 at j = 3565: u = 0 + 3565*2 = 7130, B = 4106962, arrivals 111/176. -/
theorem cell0_arrivals :
    iter 111 4106962 = 1 ∧ iter 176 36962657 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4106962 ↔ P 36962657 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4106962 ≠ iter k 36962657 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3565: u = 1 + 3565*4 = 14261, B = 8214418, arrivals 77/158. -/
theorem cell1_arrivals :
    iter 77 8214418 = 1 ∧ iter 158 73929761 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8214418 ↔ P 73929761 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 8214418 ≠ iter k 73929761 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3565: u = 7 + 3565*8 = 28527, B = 16431634, arrivals 113/151. -/
theorem cell2_arrivals :
    iter 113 16431634 = 1 ∧ iter 151 147884705 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16431634 ↔ P 147884705 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 150, value 2. -/
theorem cell2_meet : iter 150 16431634 = iter 150 147884705 := by
  decide +kernel
/-- Cell 3 at j = 3565: u = 11 + 3565*16 = 57051, B = 32861458, arrivals 114/76. -/
theorem cell3_arrivals :
    iter 114 32861458 = 1 ∧ iter 76 295753121 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32861458 ↔ P 295753121 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 113, value 2. -/
theorem cell3_meet : iter 113 32861458 = iter 113 295753121 := by
  decide +kernel
/-- Cell 4 at j = 3565: u = 19 + 3565*32 = 114099, B = 65721106, arrivals 153/153. -/
theorem cell4_arrivals :
    iter 153 65721106 = 1 ∧ iter 153 591489953 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 65721106 ↔ P 591489953 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 30, value 2634788. -/
theorem cell4_meet : iter 30 65721106 = iter 30 591489953 := by
  decide +kernel
/-- Cell 5 at j = 3565: u = 3 + 3565*64 = 228163, B = 131421970, arrivals 181/116. -/
theorem cell5_arrivals :
    iter 181 131421970 = 1 ∧ iter 116 1182797729 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 131421970 ↔ P 1182797729 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 131421970 ≠ iter k 1182797729 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3565: u = 99 + 3565*128 = 456419, B = 262897426, arrivals 131/131. -/
theorem cell6_arrivals :
    iter 131 262897426 = 1 ∧ iter 131 2366076833 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 262897426 ↔ P 2366076833 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 24, value 24982895. -/
theorem cell6_meet : iter 24 262897426 = iter 24 2366076833 := by
  decide +kernel
/-- Cell 7 at j = 3565: u = 35 + 3565*256 = 912675, B = 525700882, arrivals 229/83. -/
theorem cell7_arrivals :
    iter 229 525700882 = 1 ∧ iter 83 4731307937 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 525700882 ↔ P 4731307937 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 228, value 2. -/
theorem cell7_meet : iter 228 525700882 = iter 228 4731307937 := by
  decide +kernel
/-- Cell 8 at j = 3565: u = 419 + 3565*512 = 1825699, B = 1051602706, arrivals 157/119. -/
theorem cell8_arrivals :
    iter 157 1051602706 = 1 ∧ iter 119 9464424353 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1051602706 ↔ P 9464424353 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 156, value 2. -/
theorem cell8_meet : iter 156 1051602706 = iter 156 9464424353 := by
  decide +kernel
/-- Cell 9 at j = 3565: u = 675 + 3565*1024 = 3651235, B = 2103111442, arrivals 82/120. -/
theorem cell9_arrivals :
    iter 82 2103111442 = 1 ∧ iter 120 18928002977 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2103111442 ↔ P 18928002977 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 119, value 2. -/
theorem cell9_meet : iter 119 2103111442 = iter 119 18928002977 := by
  decide +kernel
/-- Cell 10 at j = 3565: u = 163 + 3565*2048 = 7301283, B = 4205539090, arrivals 121/189. -/
theorem cell10_arrivals :
    iter 121 4205539090 = 1 ∧ iter 189 37849851809 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4205539090 ↔ P 37849851809 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 188, value 2. -/
theorem cell10_meet : iter 188 4205539090 = iter 188 37849851809 := by
  decide +kernel
/-- Cell 11 at j = 3565: u = 1187 + 3565*4096 = 14603427, B = 8411574034, arrivals 152/152. -/
theorem cell11_arrivals :
    iter 152 8411574034 = 1 ∧ iter 152 75704166305 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8411574034 ↔ P 75704166305 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 58, value 6008627. -/
theorem cell11_meet : iter 58 8411574034 = iter 58 75704166305 := by
  decide +kernel
/-- Cell 12 at j = 3565: u = 7331 + 3565*8192 = 29211811, B = 16826003218, arrivals 169/169. -/
theorem cell12_arrivals :
    iter 169 16826003218 = 1 ∧ iter 169 151434028961 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16826003218 ↔ P 151434028961 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 49, value 25324598. -/
theorem cell12_meet : iter 49 16826003218 = iter 49 151434028961 := by
  decide +kernel
/-- Cell 13 at j = 3565: u = 3235 + 3565*16384 = 58412195, B = 33645424402, arrivals 124/189. -/
theorem cell13_arrivals :
    iter 124 33645424402 = 1 ∧ iter 189 302808819617 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33645424402 ↔ P 302808819617 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 33645424402 ≠ iter k 302808819617 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3565: u = 11427 + 3565*32768 = 116829347, B = 67293703954, arrivals 320/171. -/
theorem cell14_arrivals :
    iter 320 67293703954 = 1 ∧ iter 171 605643335585 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 67293703954 ↔ P 605643335585 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 67293703954 ≠ iter k 605643335585 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3565: u = 27811 + 3565*131072 = 467299491, B = 269164506898, arrivals 130/141. -/
theorem cell16_arrivals :
    iter 130 269164506898 = 1 ∧ iter 141 2422480562081 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 269164506898 ↔ P 2422480562081 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 269164506898 ≠ iter k 2422480562081 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3565: u = 224419 + 3565*262144 = 934767779, B = 538426240786, arrivals 193/166. -/
theorem cell17_arrivals :
    iter 193 538426240786 = 1 ∧ iter 166 4845836167073 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 538426240786 ↔ P 4845836167073 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 538426240786 ≠ iter k 4845836167073 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3565: u = 93347 + 3565*524288 = 1869180067, B = 1076647718674, arrivals 175/175. -/
theorem cell18_arrivals :
    iter 175 1076647718674 = 1 ∧ iter 175 9689829468065 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1076647718674 ↔ P 9689829468065 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 72, value 11406644. -/
theorem cell18_meet : iter 72 1076647718674 = iter 72 9689829468065 := by
  decide +kernel
/-- Cell 28 at j = 3565: u = 409824419 + 3565*452984832 = 1615300750499, B = 930413232287506, arrivals 180/283. -/
theorem cell28_arrivals :
    iter 180 930413232287506 = 1 ∧ iter 283 8373719090587553 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 930413232287506 ↔ P 8373719090587553 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 930413232287506 ≠ iter k 8373719090587553 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 3565: [0, 1, 5, 13, 14, 16, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4106962 ≠ iter k 36962657 ∧
    iter k 8214418 ≠ iter k 73929761 ∧
    iter k 131421970 ≠ iter k 1182797729 ∧
    iter k 33645424402 ≠ iter k 302808819617 ∧
    iter k 67293703954 ≠ iter k 605643335585 ∧
    iter k 269164506898 ≠ iter k 2422480562081 ∧
    iter k 538426240786 ≠ iter k 4845836167073 ∧
    iter k 930413232287506 ≠ iter k 8373719090587553 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell5_never_meet k, cell13_never_meet k, cell14_never_meet k, cell16_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3565
