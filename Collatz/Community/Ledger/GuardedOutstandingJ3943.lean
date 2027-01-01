set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3943.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3943, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3943 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3943.  For the 3 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3943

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










/-- Cell 0 at j = 3943: u = 0 + 3943*2 = 7886, B = 4542418, arrivals 127/127. -/
theorem cell0_arrivals :
    iter 127 4542418 = 1 ∧ iter 127 40881761 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4542418 ↔ P 40881761 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 25, value 1942481. -/
theorem cell0_meet : iter 25 4542418 = iter 25 40881761 := by
  decide +kernel
/-- Cell 1 at j = 3943: u = 1 + 3943*4 = 15773, B = 9085330, arrivals 147/147. -/
theorem cell1_arrivals :
    iter 147 9085330 = 1 ∧ iter 147 81767969 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9085330 ↔ P 81767969 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 40, value 9605. -/
theorem cell1_meet : iter 40 9085330 = iter 40 81767969 := by
  decide +kernel
/-- Cell 2 at j = 3943: u = 7 + 3943*8 = 31551, B = 18173458, arrivals 205/94. -/
theorem cell2_arrivals :
    iter 205 18173458 = 1 ∧ iter 94 163561121 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18173458 ↔ P 163561121 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 18173458 ≠ iter k 163561121 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3943: u = 11 + 3943*16 = 63099, B = 36345106, arrivals 149/149. -/
theorem cell3_arrivals :
    iter 149 36345106 = 1 ∧ iter 149 327105953 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36345106 ↔ P 327105953 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 67, value 1370. -/
theorem cell3_meet : iter 67 36345106 = iter 67 327105953 := by
  decide +kernel
/-- Cell 4 at j = 3943: u = 19 + 3943*32 = 126195, B = 72688402, arrivals 215/215. -/
theorem cell4_arrivals :
    iter 215 72688402 = 1 ∧ iter 215 654195617 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 72688402 ↔ P 654195617 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 75, value 23393. -/
theorem cell4_meet : iter 75 72688402 = iter 75 654195617 := by
  decide +kernel
/-- Cell 5 at j = 3943: u = 3 + 3943*64 = 252355, B = 145356562, arrivals 132/132. -/
theorem cell5_arrivals :
    iter 132 145356562 = 1 ∧ iter 132 1308209057 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 145356562 ↔ P 1308209057 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 40, value 1382870. -/
theorem cell5_meet : iter 40 145356562 = iter 40 1308209057 := by
  decide +kernel
/-- Cell 6 at j = 3943: u = 99 + 3943*128 = 504803, B = 290766610, arrivals 125/163. -/
theorem cell6_arrivals :
    iter 125 290766610 = 1 ∧ iter 163 2616899489 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 290766610 ↔ P 2616899489 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 162, value 2. -/
theorem cell6_meet : iter 162 290766610 = iter 162 2616899489 := by
  decide +kernel
/-- Cell 7 at j = 3943: u = 35 + 3943*256 = 1009443, B = 581439250, arrivals 191/153. -/
theorem cell7_arrivals :
    iter 191 581439250 = 1 ∧ iter 153 5232953249 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 581439250 ↔ P 5232953249 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 190, value 2. -/
theorem cell7_meet : iter 190 581439250 = iter 190 5232953249 := by
  decide +kernel
/-- Cell 8 at j = 3943: u = 419 + 3943*512 = 2019235, B = 1163079442, arrivals 173/135. -/
theorem cell8_arrivals :
    iter 173 1163079442 = 1 ∧ iter 135 10467714977 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1163079442 ↔ P 10467714977 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 172, value 2. -/
theorem cell8_meet : iter 172 1163079442 = iter 172 10467714977 := by
  decide +kernel
/-- Cell 9 at j = 3943: u = 675 + 3943*1024 = 4038307, B = 2326064914, arrivals 98/98. -/
theorem cell9_arrivals :
    iter 98 2326064914 = 1 ∧ iter 98 20934584225 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2326064914 ↔ P 20934584225 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 47, value 57629. -/
theorem cell9_meet : iter 47 2326064914 = iter 47 20934584225 := by
  decide +kernel
/-- Cell 10 at j = 3943: u = 163 + 3943*2048 = 8075427, B = 4651446034, arrivals 137/151. -/
theorem cell10_arrivals :
    iter 137 4651446034 = 1 ∧ iter 151 41863014305 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4651446034 ↔ P 41863014305 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 150, value 2. -/
theorem cell10_meet : iter 150 4651446034 = iter 150 41863014305 := by
  decide +kernel
/-- Cell 11 at j = 3943: u = 1187 + 3943*4096 = 16151715, B = 9303387922, arrivals 168/176. -/
theorem cell11_arrivals :
    iter 168 9303387922 = 1 ∧ iter 176 83730491297 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9303387922 ↔ P 83730491297 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 175, value 2. -/
theorem cell11_meet : iter 175 9303387922 = iter 175 83730491297 := by
  decide +kernel
/-- Cell 12 at j = 3943: u = 7331 + 3943*8192 = 32308387, B = 18609630994, arrivals 215/104. -/
theorem cell12_arrivals :
    iter 215 18609630994 = 1 ∧ iter 104 167486678945 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18609630994 ↔ P 167486678945 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 18609630994 ≠ iter k 167486678945 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3943: u = 3235 + 3943*16384 = 64605347, B = 37212679954, arrivals 105/140. -/
theorem cell13_arrivals :
    iter 105 37212679954 = 1 ∧ iter 140 334914119585 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37212679954 ↔ P 334914119585 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 37212679954 ≠ iter k 334914119585 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3943: u = 11427 + 3943*32768 = 129215651, B = 74428215058, arrivals 141/171. -/
theorem cell14_arrivals :
    iter 141 74428215058 = 1 ∧ iter 171 669853935521 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 74428215058 ↔ P 669853935521 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 170, value 2. -/
theorem cell14_meet : iter 170 74428215058 = iter 170 669853935521 := by
  decide +kernel
/-- Cell 16 at j = 3943: u = 27811 + 3943*131072 = 516844707, B = 297702551314, arrivals 143/143. -/
theorem cell16_arrivals :
    iter 143 297702551314 = 1 ∧ iter 143 2679322961825 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 297702551314 ↔ P 2679322961825 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 44, value 6556097. -/
theorem cell16_meet : iter 44 297702551314 = iter 44 2679322961825 := by
  decide +kernel
/-- Cell 17 at j = 3943: u = 224419 + 3943*262144 = 1033858211, B = 595502329618, arrivals 228/182. -/
theorem cell17_arrivals :
    iter 228 595502329618 = 1 ∧ iter 182 5359520966561 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 595502329618 ↔ P 5359520966561 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 227, value 2. -/
theorem cell17_meet : iter 227 595502329618 = iter 227 5359520966561 := by
  decide +kernel
/-- Cell 18 at j = 3943: u = 93347 + 3943*524288 = 2067360931, B = 1190799896338, arrivals 145/221. -/
theorem cell18_arrivals :
    iter 145 1190799896338 = 1 ∧ iter 221 10717199067041 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1190799896338 ↔ P 10717199067041 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 220, value 2. -/
theorem cell18_meet : iter 220 1190799896338 = iter 220 10717199067041 := by
  decide +kernel
/-- Cell 28 at j = 3943: u = 409824419 + 3943*452984832 = 1786529016995, B = 1029040713789202, arrivals 115/253. -/
theorem cell28_arrivals :
    iter 115 1029040713789202 = 1 ∧ iter 253 9261366424102817 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1029040713789202 ↔ P 9261366424102817 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 252, value 2. -/
theorem cell28_meet : iter 252 1029040713789202 = iter 252 9261366424102817 := by
  decide +kernel
/-- The 3 opposite-parity cells at j = 3943: [2, 12, 13]. -/
theorem never_meet_cells (k : Nat) :
    iter k 18173458 ≠ iter k 163561121 ∧
    iter k 18609630994 ≠ iter k 167486678945 ∧
    iter k 37212679954 ≠ iter k 334914119585 :=
  ⟨cell2_never_meet k, cell12_never_meet k, cell13_never_meet k⟩

end GuardedOutstandingJ3943
