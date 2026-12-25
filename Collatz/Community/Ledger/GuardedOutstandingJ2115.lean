set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2115.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2115, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2115 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2115.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2115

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










/-- Cell 0 at j = 2115: u = 0 + 2115*2 = 4230, B = 2436562, arrivals 107/99. -/
theorem cell0_arrivals :
    iter 107 2436562 = 1 ∧ iter 99 21929057 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2436562 ↔ P 21929057 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 106, value 2. -/
theorem cell0_meet : iter 106 2436562 = iter 106 21929057 := by
  decide +kernel
/-- Cell 1 at j = 2115: u = 1 + 2115*4 = 8461, B = 4873618, arrivals 100/162. -/
theorem cell1_arrivals :
    iter 100 4873618 = 1 ∧ iter 162 43862561 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4873618 ↔ P 43862561 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 161, value 2. -/
theorem cell1_meet : iter 161 4873618 = iter 161 43862561 := by
  decide +kernel
/-- Cell 2 at j = 2115: u = 7 + 2115*8 = 16927, B = 9750034, arrivals 136/136. -/
theorem cell2_arrivals :
    iter 136 9750034 = 1 ∧ iter 136 87750305 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9750034 ↔ P 87750305 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 44, value 5798. -/
theorem cell2_meet : iter 44 9750034 = iter 44 87750305 := by
  decide +kernel
/-- Cell 3 at j = 2115: u = 11 + 2115*16 = 33851, B = 19498258, arrivals 118/102. -/
theorem cell3_arrivals :
    iter 118 19498258 = 1 ∧ iter 102 175484321 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19498258 ↔ P 175484321 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 117, value 2. -/
theorem cell3_meet : iter 117 19498258 = iter 117 175484321 := by
  decide +kernel
/-- Cell 4 at j = 2115: u = 19 + 2115*32 = 67699, B = 38994706, arrivals 103/103. -/
theorem cell4_arrivals :
    iter 103 38994706 = 1 ∧ iter 103 350952353 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38994706 ↔ P 350952353 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 82, value 2648. -/
theorem cell4_meet : iter 82 38994706 = iter 82 350952353 := by
  decide +kernel
/-- Cell 5 at j = 2115: u = 3 + 2115*64 = 135363, B = 77969170, arrivals 101/104. -/
theorem cell5_arrivals :
    iter 101 77969170 = 1 ∧ iter 104 701722529 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 77969170 ↔ P 701722529 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 77969170 ≠ iter k 701722529 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2115: u = 99 + 2115*128 = 270819, B = 155991826, arrivals 105/159. -/
theorem cell6_arrivals :
    iter 105 155991826 = 1 ∧ iter 159 1403926433 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 155991826 ↔ P 1403926433 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 158, value 2. -/
theorem cell6_meet : iter 158 155991826 = iter 158 1403926433 := by
  decide +kernel
/-- Cell 7 at j = 2115: u = 35 + 2115*256 = 541475, B = 311889682, arrivals 198/179. -/
theorem cell7_arrivals :
    iter 198 311889682 = 1 ∧ iter 179 2807007137 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 311889682 ↔ P 2807007137 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 311889682 ≠ iter k 2807007137 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 2115: u = 419 + 2115*512 = 1083299, B = 623980306, arrivals 169/142. -/
theorem cell8_arrivals :
    iter 169 623980306 = 1 ∧ iter 142 5615822753 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 623980306 ↔ P 5615822753 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 623980306 ≠ iter k 5615822753 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2115: u = 675 + 2115*1024 = 2166435, B = 1247866642, arrivals 143/89. -/
theorem cell9_arrivals :
    iter 143 1247866642 = 1 ∧ iter 89 11230799777 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1247866642 ↔ P 11230799777 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 142, value 2. -/
theorem cell9_meet : iter 142 1247866642 = iter 142 11230799777 := by
  decide +kernel
/-- Cell 10 at j = 2115: u = 163 + 2115*2048 = 4331683, B = 2495049490, arrivals 109/274. -/
theorem cell10_arrivals :
    iter 109 2495049490 = 1 ∧ iter 274 22455445409 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2495049490 ↔ P 22455445409 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2495049490 ≠ iter k 22455445409 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2115: u = 1187 + 2115*4096 = 8664227, B = 4990594834, arrivals 110/140. -/
theorem cell11_arrivals :
    iter 110 4990594834 = 1 ∧ iter 140 44915353505 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4990594834 ↔ P 44915353505 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 139, value 2. -/
theorem cell11_meet : iter 139 4990594834 = iter 139 44915353505 := by
  decide +kernel
/-- Cell 12 at j = 2115: u = 7331 + 2115*8192 = 17333411, B = 9984044818, arrivals 111/165. -/
theorem cell12_arrivals :
    iter 111 9984044818 = 1 ∧ iter 165 89856403361 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9984044818 ↔ P 89856403361 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 164, value 2. -/
theorem cell12_meet : iter 164 9984044818 = iter 164 89856403361 := by
  decide +kernel
/-- Cell 13 at j = 2115: u = 3235 + 2115*16384 = 34655395, B = 19961507602, arrivals 231/250. -/
theorem cell13_arrivals :
    iter 231 19961507602 = 1 ∧ iter 250 179653568417 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19961507602 ↔ P 179653568417 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 19961507602 ≠ iter k 179653568417 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2115: u = 11427 + 2115*32768 = 69315747, B = 39925870354, arrivals 159/159. -/
theorem cell14_arrivals :
    iter 159 39925870354 = 1 ∧ iter 159 359332833185 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39925870354 ↔ P 359332833185 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 64, value 4010654. -/
theorem cell14_meet : iter 64 39925870354 = iter 64 359332833185 := by
  decide +kernel
/-- Cell 16 at j = 2115: u = 27811 + 2115*131072 = 277245091, B = 159693172498, arrivals 188/115. -/
theorem cell16_arrivals :
    iter 188 159693172498 = 1 ∧ iter 115 1437238552481 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 159693172498 ↔ P 1437238552481 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 159693172498 ≠ iter k 1437238552481 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2115: u = 224419 + 2115*262144 = 554658979, B = 319483571986, arrivals 170/170. -/
theorem cell17_arrivals :
    iter 170 319483571986 = 1 ∧ iter 170 2875352147873 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 319483571986 ↔ P 2875352147873 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 78, value 158663. -/
theorem cell17_meet : iter 78 319483571986 = iter 78 2875352147873 := by
  decide +kernel
/-- Cell 18 at j = 2115: u = 93347 + 2115*524288 = 1108962467, B = 638762381074, arrivals 117/247. -/
theorem cell18_arrivals :
    iter 117 638762381074 = 1 ∧ iter 247 5748861429665 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 638762381074 ↔ P 5748861429665 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 246, value 2. -/
theorem cell18_meet : iter 246 638762381074 = iter 246 5748861429665 := by
  decide +kernel
/-- Cell 28 at j = 2115: u = 409824419 + 2115*452984832 = 958472744099, B = 552080300601106, arrivals 206/317. -/
theorem cell28_arrivals :
    iter 206 552080300601106 = 1 ∧ iter 317 4968722705409953 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 552080300601106 ↔ P 4968722705409953 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 552080300601106 ≠ iter k 4968722705409953 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 2115: [5, 7, 8, 10, 13, 16, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 77969170 ≠ iter k 701722529 ∧
    iter k 311889682 ≠ iter k 2807007137 ∧
    iter k 623980306 ≠ iter k 5615822753 ∧
    iter k 2495049490 ≠ iter k 22455445409 ∧
    iter k 19961507602 ≠ iter k 179653568417 ∧
    iter k 159693172498 ≠ iter k 1437238552481 ∧
    iter k 552080300601106 ≠ iter k 4968722705409953 :=
  ⟨cell5_never_meet k, cell7_never_meet k, cell8_never_meet k, cell10_never_meet k, cell13_never_meet k, cell16_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2115
