set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3084.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3084, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3084 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3084.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3084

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










/-- Cell 0 at j = 3084: u = 0 + 3084*2 = 6168, B = 3552850, arrivals 125/236. -/
theorem cell0_arrivals :
    iter 125 3552850 = 1 ∧ iter 236 31975649 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3552850 ↔ P 31975649 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3552850 ≠ iter k 31975649 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3084: u = 1 + 3084*4 = 12337, B = 7106194, arrivals 145/153. -/
theorem cell1_arrivals :
    iter 145 7106194 = 1 ∧ iter 153 63955745 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7106194 ↔ P 63955745 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 152, value 2. -/
theorem cell1_meet : iter 152 7106194 = iter 152 63955745 := by
  decide +kernel
/-- Cell 2 at j = 3084: u = 7 + 3084*8 = 24679, B = 14215186, arrivals 89/100. -/
theorem cell2_arrivals :
    iter 89 14215186 = 1 ∧ iter 100 127936673 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14215186 ↔ P 127936673 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 14215186 ≠ iter k 127936673 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3084: u = 11 + 3084*16 = 49355, B = 28428562, arrivals 174/193. -/
theorem cell3_arrivals :
    iter 174 28428562 = 1 ∧ iter 193 255857057 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28428562 ↔ P 255857057 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 28428562 ≠ iter k 255857057 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3084: u = 19 + 3084*32 = 98707, B = 56855314, arrivals 72/148. -/
theorem cell4_arrivals :
    iter 72 56855314 = 1 ∧ iter 148 511697825 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 56855314 ↔ P 511697825 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 147, value 2. -/
theorem cell4_meet : iter 147 56855314 = iter 147 511697825 := by
  decide +kernel
/-- Cell 5 at j = 3084: u = 3 + 3084*64 = 197379, B = 113690386, arrivals 122/87. -/
theorem cell5_arrivals :
    iter 122 113690386 = 1 ∧ iter 87 1023213473 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 113690386 ↔ P 1023213473 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 113690386 ≠ iter k 1023213473 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3084: u = 99 + 3084*128 = 394851, B = 227434258, arrivals 177/177. -/
theorem cell6_arrivals :
    iter 177 227434258 = 1 ∧ iter 177 2046908321 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 227434258 ↔ P 2046908321 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 20, value 12807623. -/
theorem cell6_meet : iter 20 227434258 = iter 20 2046908321 := by
  decide +kernel
/-- Cell 7 at j = 3084: u = 35 + 3084*256 = 789539, B = 454774546, arrivals 159/159. -/
theorem cell7_arrivals :
    iter 159 454774546 = 1 ∧ iter 159 4092970913 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 454774546 ↔ P 4092970913 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 45528806. -/
theorem cell7_meet : iter 16 454774546 = iter 16 4092970913 := by
  decide +kernel
/-- Cell 8 at j = 3084: u = 419 + 3084*512 = 1579427, B = 909750034, arrivals 179/106. -/
theorem cell8_arrivals :
    iter 179 909750034 = 1 ∧ iter 106 8187750305 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 909750034 ↔ P 8187750305 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 909750034 ≠ iter k 8187750305 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3084: u = 675 + 3084*1024 = 3158691, B = 1819406098, arrivals 180/161. -/
theorem cell9_arrivals :
    iter 180 1819406098 = 1 ∧ iter 161 16374654881 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1819406098 ↔ P 16374654881 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1819406098 ≠ iter k 16374654881 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3084: u = 163 + 3084*2048 = 6316195, B = 3638128402, arrivals 92/162. -/
theorem cell10_arrivals :
    iter 92 3638128402 = 1 ∧ iter 162 32743155617 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3638128402 ↔ P 32743155617 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 161, value 2. -/
theorem cell10_meet : iter 161 3638128402 = iter 161 32743155617 := by
  decide +kernel
/-- Cell 11 at j = 3084: u = 1187 + 3084*4096 = 12633251, B = 7276752658, arrivals 109/128. -/
theorem cell11_arrivals :
    iter 109 7276752658 = 1 ∧ iter 128 65490773921 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7276752658 ↔ P 65490773921 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 7276752658 ≠ iter k 65490773921 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3084: u = 7331 + 3084*8192 = 25271459, B = 14556360466, arrivals 183/351. -/
theorem cell12_arrivals :
    iter 183 14556360466 = 1 ∧ iter 351 131007244193 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14556360466 ↔ P 131007244193 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 350, value 2. -/
theorem cell12_meet : iter 350 14556360466 = iter 350 131007244193 := by
  decide +kernel
/-- Cell 13 at j = 3084: u = 3235 + 3084*16384 = 50531491, B = 29106138898, arrivals 203/165. -/
theorem cell13_arrivals :
    iter 203 29106138898 = 1 ∧ iter 165 261955250081 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29106138898 ↔ P 261955250081 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 202, value 2. -/
theorem cell13_meet : iter 202 29106138898 = iter 202 261955250081 := by
  decide +kernel
/-- Cell 14 at j = 3084: u = 11427 + 3084*32768 = 101067939, B = 58215132946, arrivals 158/158. -/
theorem cell14_arrivals :
    iter 158 58215132946 = 1 ∧ iter 158 523936196513 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 58215132946 ↔ P 523936196513 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 46, value 77883410. -/
theorem cell14_meet : iter 46 58215132946 = iter 46 523936196513 := by
  decide +kernel
/-- Cell 16 at j = 3084: u = 27811 + 3084*131072 = 404253859, B = 232850222866, arrivals 168/233. -/
theorem cell16_arrivals :
    iter 168 232850222866 = 1 ∧ iter 233 2095652005793 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 232850222866 ↔ P 2095652005793 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 232850222866 ≠ iter k 2095652005793 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3084: u = 224419 + 3084*262144 = 808676515, B = 465797672722, arrivals 169/207. -/
theorem cell17_arrivals :
    iter 169 465797672722 = 1 ∧ iter 207 4192179054497 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 465797672722 ↔ P 4192179054497 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 206, value 2. -/
theorem cell17_meet : iter 206 465797672722 = iter 206 4192179054497 := by
  decide +kernel
/-- Cell 18 at j = 3084: u = 93347 + 3084*524288 = 1616997539, B = 931390582546, arrivals 143/143. -/
theorem cell18_arrivals :
    iter 143 931390582546 = 1 ∧ iter 143 8382515242913 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 931390582546 ↔ P 8382515242913 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 42, value 246136412. -/
theorem cell18_meet : iter 42 931390582546 = iter 42 8382515242913 := by
  decide +kernel
/-- Cell 28 at j = 3084: u = 409824419 + 3084*452984832 = 1397415046307, B = 804911066672914, arrivals 278/121. -/
theorem cell28_arrivals :
    iter 278 804911066672914 = 1 ∧ iter 121 7244199600056225 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 804911066672914 ↔ P 7244199600056225 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 804911066672914 ≠ iter k 7244199600056225 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 9 opposite-parity cells at j = 3084: [0, 2, 3, 5, 8, 9, 11, 16, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3552850 ≠ iter k 31975649 ∧
    iter k 14215186 ≠ iter k 127936673 ∧
    iter k 28428562 ≠ iter k 255857057 ∧
    iter k 113690386 ≠ iter k 1023213473 ∧
    iter k 909750034 ≠ iter k 8187750305 ∧
    iter k 1819406098 ≠ iter k 16374654881 ∧
    iter k 7276752658 ≠ iter k 65490773921 ∧
    iter k 232850222866 ≠ iter k 2095652005793 ∧
    iter k 804911066672914 ≠ iter k 7244199600056225 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell3_never_meet k, cell5_never_meet k, cell8_never_meet k, cell9_never_meet k, cell11_never_meet k, cell16_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3084
