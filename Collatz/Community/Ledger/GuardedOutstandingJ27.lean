set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 27.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 27, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 27 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 27.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ27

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










/-- Cell 0 at j = 27: u = 0 + 27*2 = 54, B = 31186, arrivals 58/77. -/
theorem cell0_arrivals :
    iter 58 31186 = 1 ∧ iter 77 280673 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31186 ↔ P 280673 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 31186 ≠ iter k 280673 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 27: u = 1 + 27*4 = 109, B = 62866, arrivals 59/59. -/
theorem cell1_arrivals :
    iter 59 62866 = 1 ∧ iter 59 565793 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 62866 ↔ P 565793 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 44, value 38. -/
theorem cell1_meet : iter 44 62866 = iter 44 565793 := by
  decide +kernel
/-- Cell 2 at j = 27: u = 7 + 27*8 = 223, B = 128530, arrivals 68/60. -/
theorem cell2_arrivals :
    iter 68 128530 = 1 ∧ iter 60 1156769 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 128530 ↔ P 1156769 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 67, value 2. -/
theorem cell2_meet : iter 67 128530 = iter 67 1156769 := by
  decide +kernel
/-- Cell 3 at j = 27: u = 11 + 27*16 = 443, B = 255250, arrivals 118/145. -/
theorem cell3_arrivals :
    iter 118 255250 = 1 ∧ iter 145 2297249 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 255250 ↔ P 2297249 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 255250 ≠ iter k 2297249 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 27: u = 19 + 27*32 = 883, B = 508690, arrivals 127/89. -/
theorem cell4_arrivals :
    iter 127 508690 = 1 ∧ iter 89 4578209 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 508690 ↔ P 4578209 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 126, value 2. -/
theorem cell4_meet : iter 126 508690 = iter 126 4578209 := by
  decide +kernel
/-- Cell 5 at j = 27: u = 3 + 27*64 = 1731, B = 997138, arrivals 55/139. -/
theorem cell5_arrivals :
    iter 55 997138 = 1 ∧ iter 139 8974241 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 997138 ↔ P 8974241 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 138, value 2. -/
theorem cell5_meet : iter 138 997138 = iter 138 8974241 := by
  decide +kernel
/-- Cell 6 at j = 27: u = 99 + 27*128 = 3555, B = 2047762, arrivals 148/102. -/
theorem cell6_arrivals :
    iter 148 2047762 = 1 ∧ iter 102 18429857 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2047762 ↔ P 18429857 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 147, value 2. -/
theorem cell6_meet : iter 147 2047762 = iter 147 18429857 := by
  decide +kernel
/-- Cell 7 at j = 27: u = 35 + 27*256 = 6947, B = 4001554, arrivals 133/133. -/
theorem cell7_arrivals :
    iter 133 4001554 = 1 ∧ iter 133 36013985 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4001554 ↔ P 36013985 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 23, value 6844763. -/
theorem cell7_meet : iter 23 4001554 = iter 23 36013985 := by
  decide +kernel
/-- Cell 8 at j = 27: u = 419 + 27*512 = 14243, B = 8204050, arrivals 58/126. -/
theorem cell8_arrivals :
    iter 58 8204050 = 1 ∧ iter 126 73836449 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8204050 ↔ P 73836449 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 125, value 2. -/
theorem cell8_meet : iter 125 8204050 = iter 125 73836449 := by
  decide +kernel
/-- Cell 9 at j = 27: u = 675 + 27*1024 = 28323, B = 16314130, arrivals 105/151. -/
theorem cell9_arrivals :
    iter 105 16314130 = 1 ∧ iter 151 146827169 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16314130 ↔ P 146827169 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 150, value 2. -/
theorem cell9_meet : iter 150 16314130 = iter 150 146827169 := by
  decide +kernel
/-- Cell 10 at j = 27: u = 163 + 27*2048 = 55459, B = 31944466, arrivals 68/144. -/
theorem cell10_arrivals :
    iter 68 31944466 = 1 ∧ iter 144 287500193 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31944466 ↔ P 287500193 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 143, value 2. -/
theorem cell10_meet : iter 143 31944466 = iter 143 287500193 := by
  decide +kernel
/-- Cell 11 at j = 27: u = 1187 + 27*4096 = 111779, B = 64384786, arrivals 115/96. -/
theorem cell11_arrivals :
    iter 115 64384786 = 1 ∧ iter 96 579463073 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 64384786 ↔ P 579463073 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 64384786 ≠ iter k 579463073 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 27: u = 7331 + 27*8192 = 228515, B = 131624722, arrivals 162/154. -/
theorem cell12_arrivals :
    iter 162 131624722 = 1 ∧ iter 154 1184622497 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 131624722 ↔ P 1184622497 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 161, value 2. -/
theorem cell12_meet : iter 161 131624722 = iter 161 1184622497 := by
  decide +kernel
/-- Cell 13 at j = 27: u = 3235 + 27*16384 = 445603, B = 256667410, arrivals 101/174. -/
theorem cell13_arrivals :
    iter 101 256667410 = 1 ∧ iter 174 2310006689 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 256667410 ↔ P 2310006689 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 256667410 ≠ iter k 2310006689 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 27: u = 11427 + 27*32768 = 896163, B = 516189970, arrivals 175/137. -/
theorem cell14_arrivals :
    iter 175 516189970 = 1 ∧ iter 137 4645709729 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 516189970 ↔ P 4645709729 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 174, value 2. -/
theorem cell14_meet : iter 174 516189970 = iter 174 4645709729 := by
  decide +kernel
/-- Cell 16 at j = 27: u = 27811 + 27*131072 = 3566755, B = 2054450962, arrivals 104/104. -/
theorem cell16_arrivals :
    iter 104 2054450962 = 1 ∧ iter 104 18490058657 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2054450962 ↔ P 18490058657 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 28, value 4067345. -/
theorem cell16_meet : iter 28 2054450962 = iter 28 18490058657 := by
  decide +kernel
/-- Cell 17 at j = 27: u = 224419 + 27*262144 = 7302307, B = 4206128914, arrivals 102/167. -/
theorem cell17_arrivals :
    iter 102 4206128914 = 1 ∧ iter 167 37855160225 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4206128914 ↔ P 37855160225 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 4206128914 ≠ iter k 37855160225 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 27: u = 93347 + 27*524288 = 14249123, B = 8207494930, arrivals 152/198. -/
theorem cell18_arrivals :
    iter 152 8207494930 = 1 ∧ iter 198 73867454369 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8207494930 ↔ P 73867454369 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 197, value 2. -/
theorem cell18_meet : iter 197 8207494930 = iter 197 73867454369 := by
  decide +kernel
/-- Cell 28 at j = 27: u = 409824419 + 27*452984832 = 12640414883, B = 7280878972690, arrivals 165/154. -/
theorem cell28_arrivals :
    iter 165 7280878972690 = 1 ∧ iter 154 65527910754209 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7280878972690 ↔ P 65527910754209 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 7280878972690 ≠ iter k 65527910754209 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 6 opposite-parity cells at j = 27: [0, 3, 11, 13, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 31186 ≠ iter k 280673 ∧
    iter k 255250 ≠ iter k 2297249 ∧
    iter k 64384786 ≠ iter k 579463073 ∧
    iter k 256667410 ≠ iter k 2310006689 ∧
    iter k 4206128914 ≠ iter k 37855160225 ∧
    iter k 7280878972690 ≠ iter k 65527910754209 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell11_never_meet k, cell13_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ27
