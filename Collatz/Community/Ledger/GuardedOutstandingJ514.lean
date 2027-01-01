set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 514.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 514, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 514 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 514.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ514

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










/-- Cell 0 at j = 514: u = 0 + 514*2 = 1028, B = 592210, arrivals 170/124. -/
theorem cell0_arrivals :
    iter 170 592210 = 1 ∧ iter 124 5329889 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 592210 ↔ P 5329889 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 169, value 2. -/
theorem cell0_meet : iter 169 592210 = iter 169 5329889 := by
  decide +kernel
/-- Cell 1 at j = 514: u = 1 + 514*4 = 2057, B = 1184914, arrivals 106/171. -/
theorem cell1_arrivals :
    iter 106 1184914 = 1 ∧ iter 171 10664225 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1184914 ↔ P 10664225 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 1184914 ≠ iter k 10664225 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 514: u = 7 + 514*8 = 4119, B = 2372626, arrivals 69/115. -/
theorem cell2_arrivals :
    iter 69 2372626 = 1 ∧ iter 115 21353633 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2372626 ↔ P 21353633 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 114, value 2. -/
theorem cell2_meet : iter 114 2372626 = iter 114 21353633 := by
  decide +kernel
/-- Cell 3 at j = 514: u = 11 + 514*16 = 8235, B = 4743442, arrivals 238/100. -/
theorem cell3_arrivals :
    iter 238 4743442 = 1 ∧ iter 100 42690977 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4743442 ↔ P 42690977 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 237, value 2. -/
theorem cell3_meet : iter 237 4743442 = iter 237 42690977 := by
  decide +kernel
/-- Cell 4 at j = 514: u = 19 + 514*32 = 16467, B = 9485074, arrivals 212/139. -/
theorem cell4_arrivals :
    iter 212 9485074 = 1 ∧ iter 139 85365665 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9485074 ↔ P 85365665 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 9485074 ≠ iter k 85365665 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 514: u = 3 + 514*64 = 32899, B = 18949906, arrivals 102/156. -/
theorem cell5_arrivals :
    iter 102 18949906 = 1 ∧ iter 156 170549153 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18949906 ↔ P 170549153 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 155, value 2. -/
theorem cell5_meet : iter 155 18949906 = iter 155 170549153 := by
  decide +kernel
/-- Cell 6 at j = 514: u = 99 + 514*128 = 65891, B = 37953298, arrivals 176/111. -/
theorem cell6_arrivals :
    iter 176 37953298 = 1 ∧ iter 111 341579681 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37953298 ↔ P 341579681 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 37953298 ≠ iter k 341579681 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 514: u = 35 + 514*256 = 131619, B = 75812626, arrivals 120/104. -/
theorem cell7_arrivals :
    iter 120 75812626 = 1 ∧ iter 104 682313633 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 75812626 ↔ P 682313633 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 119, value 2. -/
theorem cell7_meet : iter 119 75812626 = iter 119 682313633 := by
  decide +kernel
/-- Cell 8 at j = 514: u = 419 + 514*512 = 263587, B = 151826194, arrivals 78/78. -/
theorem cell8_arrivals :
    iter 78 151826194 = 1 ∧ iter 78 1366435745 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 151826194 ↔ P 1366435745 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 34, value 30814283. -/
theorem cell8_meet : iter 34 151826194 = iter 34 1366435745 := by
  decide +kernel
/-- Cell 9 at j = 514: u = 675 + 514*1024 = 527011, B = 303558418, arrivals 160/90. -/
theorem cell9_arrivals :
    iter 160 303558418 = 1 ∧ iter 90 2732025761 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 303558418 ↔ P 2732025761 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 159, value 2. -/
theorem cell9_meet : iter 159 303558418 = iter 159 2732025761 := by
  decide +kernel
/-- Cell 10 at j = 514: u = 163 + 514*2048 = 1052835, B = 606433042, arrivals 180/91. -/
theorem cell10_arrivals :
    iter 180 606433042 = 1 ∧ iter 91 5457897377 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 606433042 ↔ P 5457897377 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 606433042 ≠ iter k 5457897377 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 514: u = 1187 + 514*4096 = 2106531, B = 1213361938, arrivals 127/162. -/
theorem cell11_arrivals :
    iter 127 1213361938 = 1 ∧ iter 162 10920257441 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1213361938 ↔ P 10920257441 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 1213361938 ≠ iter k 10920257441 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 514: u = 7331 + 514*8192 = 4218019, B = 2429579026, arrivals 304/109. -/
theorem cell12_arrivals :
    iter 304 2429579026 = 1 ∧ iter 109 21866211233 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2429579026 ↔ P 21866211233 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 2429579026 ≠ iter k 21866211233 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 514: u = 3235 + 514*16384 = 8424611, B = 4852576018, arrivals 183/164. -/
theorem cell13_arrivals :
    iter 183 4852576018 = 1 ∧ iter 164 43673184161 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4852576018 ↔ P 43673184161 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 4852576018 ≠ iter k 43673184161 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 514: u = 11427 + 514*32768 = 16854179, B = 9708007186, arrivals 111/111. -/
theorem cell14_arrivals :
    iter 111 9708007186 = 1 ∧ iter 111 87372064673 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9708007186 ↔ P 87372064673 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 36, value 2027072. -/
theorem cell14_meet : iter 36 9708007186 = iter 36 87372064673 := by
  decide +kernel
/-- Cell 16 at j = 514: u = 27811 + 514*131072 = 67398819, B = 38821719826, arrivals 97/97. -/
theorem cell16_arrivals :
    iter 97 38821719826 = 1 ∧ iter 97 349395478433 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38821719826 ↔ P 349395478433 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 30, value 57643616. -/
theorem cell16_meet : iter 30 38821719826 = iter 30 349395478433 := by
  decide +kernel
/-- Cell 17 at j = 514: u = 224419 + 514*262144 = 134966435, B = 77740666642, arrivals 87/225. -/
theorem cell17_arrivals :
    iter 87 77740666642 = 1 ∧ iter 225 699665999777 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 77740666642 ↔ P 699665999777 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 224, value 2. -/
theorem cell17_meet : iter 224 77740666642 = iter 224 699665999777 := by
  decide +kernel
/-- Cell 18 at j = 514: u = 93347 + 514*524288 = 269577379, B = 155276570386, arrivals 169/169. -/
theorem cell18_arrivals :
    iter 169 155276570386 = 1 ∧ iter 169 1397489133473 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 155276570386 ↔ P 1397489133473 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 65, value 2599652. -/
theorem cell18_meet : iter 65 155276570386 = iter 65 1397489133473 := by
  decide +kernel
/-- Cell 28 at j = 514: u = 409824419 + 514*452984832 = 233244028067, B = 134348560166674, arrivals 220/212. -/
theorem cell28_arrivals :
    iter 220 134348560166674 = 1 ∧ iter 212 1209137041500065 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 134348560166674 ↔ P 1209137041500065 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 219, value 2. -/
theorem cell28_meet : iter 219 134348560166674 = iter 219 1209137041500065 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 514: [1, 4, 6, 10, 11, 12, 13]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1184914 ≠ iter k 10664225 ∧
    iter k 9485074 ≠ iter k 85365665 ∧
    iter k 37953298 ≠ iter k 341579681 ∧
    iter k 606433042 ≠ iter k 5457897377 ∧
    iter k 1213361938 ≠ iter k 10920257441 ∧
    iter k 2429579026 ≠ iter k 21866211233 ∧
    iter k 4852576018 ≠ iter k 43673184161 :=
  ⟨cell1_never_meet k, cell4_never_meet k, cell6_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k⟩

end GuardedOutstandingJ514
