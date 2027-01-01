set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 373.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 373, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 373 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 373.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ373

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










/-- Cell 0 at j = 373: u = 0 + 373*2 = 746, B = 429778, arrivals 68/84. -/
theorem cell0_arrivals :
    iter 68 429778 = 1 ∧ iter 84 3868001 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 429778 ↔ P 3868001 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 83, value 2. -/
theorem cell0_meet : iter 83 429778 = iter 83 3868001 := by
  decide +kernel
/-- Cell 1 at j = 373: u = 1 + 373*4 = 1493, B = 860050, arrivals 53/77. -/
theorem cell1_arrivals :
    iter 53 860050 = 1 ∧ iter 77 7740449 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 860050 ↔ P 7740449 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 76, value 2. -/
theorem cell1_meet : iter 76 860050 = iter 76 7740449 := by
  decide +kernel
/-- Cell 2 at j = 373: u = 7 + 373*8 = 2991, B = 1722898, arrivals 78/124. -/
theorem cell2_arrivals :
    iter 78 1722898 = 1 ∧ iter 124 15506081 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1722898 ↔ P 15506081 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 123, value 2. -/
theorem cell2_meet : iter 123 1722898 = iter 123 15506081 := by
  decide +kernel
/-- Cell 3 at j = 373: u = 11 + 373*16 = 5979, B = 3443986, arrivals 144/144. -/
theorem cell3_arrivals :
    iter 144 3443986 = 1 ∧ iter 144 30995873 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3443986 ↔ P 30995873 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 87, value 5327. -/
theorem cell3_meet : iter 87 3443986 = iter 87 30995873 := by
  decide +kernel
/-- Cell 4 at j = 373: u = 19 + 373*32 = 11955, B = 6886162, arrivals 153/145. -/
theorem cell4_arrivals :
    iter 153 6886162 = 1 ∧ iter 145 61975457 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6886162 ↔ P 61975457 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 152, value 2. -/
theorem cell4_meet : iter 152 6886162 = iter 152 61975457 := by
  decide +kernel
/-- Cell 5 at j = 373: u = 3 + 373*64 = 23875, B = 13752082, arrivals 73/138. -/
theorem cell5_arrivals :
    iter 73 13752082 = 1 ∧ iter 138 123768737 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13752082 ↔ P 123768737 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 13752082 ≠ iter k 123768737 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 373: u = 99 + 373*128 = 47843, B = 27557650, arrivals 147/109. -/
theorem cell6_arrivals :
    iter 147 27557650 = 1 ∧ iter 109 248018849 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27557650 ↔ P 248018849 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 146, value 2. -/
theorem cell6_meet : iter 146 27557650 = iter 146 248018849 := by
  decide +kernel
/-- Cell 7 at j = 373: u = 35 + 373*256 = 95523, B = 55021330, arrivals 167/91. -/
theorem cell7_arrivals :
    iter 167 55021330 = 1 ∧ iter 91 495191969 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 55021330 ↔ P 495191969 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 166, value 2. -/
theorem cell7_meet : iter 166 55021330 = iter 166 495191969 := by
  decide +kernel
/-- Cell 8 at j = 373: u = 419 + 373*512 = 191395, B = 110243602, arrivals 130/84. -/
theorem cell8_arrivals :
    iter 130 110243602 = 1 ∧ iter 84 992192417 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 110243602 ↔ P 992192417 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 129, value 2. -/
theorem cell8_meet : iter 129 110243602 = iter 129 992192417 := by
  decide +kernel
/-- Cell 9 at j = 373: u = 675 + 373*1024 = 382627, B = 220393234, arrivals 131/150. -/
theorem cell9_arrivals :
    iter 131 220393234 = 1 ∧ iter 150 1983539105 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 220393234 ↔ P 1983539105 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 220393234 ≠ iter k 1983539105 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 373: u = 163 + 373*2048 = 764067, B = 440102674, arrivals 189/132. -/
theorem cell10_arrivals :
    iter 189 440102674 = 1 ∧ iter 132 3960924065 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 440102674 ↔ P 3960924065 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 440102674 ≠ iter k 3960924065 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 373: u = 1187 + 373*4096 = 1528995, B = 880701202, arrivals 236/152. -/
theorem cell11_arrivals :
    iter 236 880701202 = 1 ∧ iter 152 7926310817 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 880701202 ↔ P 7926310817 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 235, value 2. -/
theorem cell11_meet : iter 235 880701202 = iter 235 7926310817 := by
  decide +kernel
/-- Cell 12 at j = 373: u = 7331 + 373*8192 = 3062947, B = 1764257554, arrivals 99/99. -/
theorem cell12_arrivals :
    iter 99 1764257554 = 1 ∧ iter 99 15878317985 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1764257554 ↔ P 15878317985 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 57, value 7561556. -/
theorem cell12_meet : iter 57 1764257554 = iter 57 15878317985 := by
  decide +kernel
/-- Cell 13 at j = 373: u = 3235 + 373*16384 = 6114467, B = 3521933074, arrivals 211/154. -/
theorem cell13_arrivals :
    iter 211 3521933074 = 1 ∧ iter 154 31697397665 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3521933074 ↔ P 31697397665 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 3521933074 ≠ iter k 31697397665 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 373: u = 11427 + 373*32768 = 12233891, B = 7046721298, arrivals 136/136. -/
theorem cell14_arrivals :
    iter 136 7046721298 = 1 ∧ iter 136 63420491681 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7046721298 ↔ P 63420491681 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 36, value 13242458. -/
theorem cell14_meet : iter 36 7046721298 = iter 36 63420491681 := by
  decide +kernel
/-- Cell 16 at j = 373: u = 27811 + 373*131072 = 48917667, B = 28176576274, arrivals 100/138. -/
theorem cell16_arrivals :
    iter 100 28176576274 = 1 ∧ iter 138 253589186465 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28176576274 ↔ P 253589186465 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 137, value 2. -/
theorem cell16_meet : iter 137 28176576274 = iter 137 253589186465 := by
  decide +kernel
/-- Cell 17 at j = 373: u = 224419 + 373*262144 = 98004131, B = 56450379538, arrivals 196/139. -/
theorem cell17_arrivals :
    iter 196 56450379538 = 1 ∧ iter 139 508053415841 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 56450379538 ↔ P 508053415841 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 56450379538 ≠ iter k 508053415841 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 373: u = 93347 + 373*524288 = 195652771, B = 112695996178, arrivals 140/327. -/
theorem cell18_arrivals :
    iter 140 112695996178 = 1 ∧ iter 327 1014263965601 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 112695996178 ↔ P 1014263965601 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 112695996178 ≠ iter k 1014263965601 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 373: u = 409824419 + 373*452984832 = 169373166755, B = 97558944050962, arrivals 183/175. -/
theorem cell28_arrivals :
    iter 183 97558944050962 = 1 ∧ iter 175 878030496458657 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 97558944050962 ↔ P 878030496458657 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 182, value 2. -/
theorem cell28_meet : iter 182 97558944050962 = iter 182 878030496458657 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 373: [5, 9, 10, 13, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 13752082 ≠ iter k 123768737 ∧
    iter k 220393234 ≠ iter k 1983539105 ∧
    iter k 440102674 ≠ iter k 3960924065 ∧
    iter k 3521933074 ≠ iter k 31697397665 ∧
    iter k 56450379538 ≠ iter k 508053415841 ∧
    iter k 112695996178 ≠ iter k 1014263965601 :=
  ⟨cell5_never_meet k, cell9_never_meet k, cell10_never_meet k, cell13_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ373
