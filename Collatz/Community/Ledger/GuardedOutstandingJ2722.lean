set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2722.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2722, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2722 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2722.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2722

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










/-- Cell 0 at j = 2722: u = 0 + 2722*2 = 5444, B = 3135826, arrivals 90/101. -/
theorem cell0_arrivals :
    iter 90 3135826 = 1 ∧ iter 101 28222433 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3135826 ↔ P 28222433 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3135826 ≠ iter k 28222433 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2722: u = 1 + 2722*4 = 10889, B = 6272146, arrivals 91/102. -/
theorem cell1_arrivals :
    iter 91 6272146 = 1 ∧ iter 102 56449313 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6272146 ↔ P 56449313 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 6272146 ≠ iter k 56449313 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2722: u = 7 + 2722*8 = 21783, B = 12547090, arrivals 130/119. -/
theorem cell2_arrivals :
    iter 130 12547090 = 1 ∧ iter 119 112923809 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12547090 ↔ P 112923809 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 12547090 ≠ iter k 112923809 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2722: u = 11 + 2722*16 = 43563, B = 25092370, arrivals 142/131. -/
theorem cell3_arrivals :
    iter 142 25092370 = 1 ∧ iter 131 225831329 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25092370 ↔ P 225831329 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 25092370 ≠ iter k 225831329 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2722: u = 19 + 2722*32 = 87123, B = 50182930, arrivals 121/124. -/
theorem cell4_arrivals :
    iter 121 50182930 = 1 ∧ iter 124 451646369 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 50182930 ↔ P 451646369 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 50182930 ≠ iter k 451646369 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2722: u = 3 + 2722*64 = 174211, B = 100345618, arrivals 79/179. -/
theorem cell5_arrivals :
    iter 79 100345618 = 1 ∧ iter 179 903110561 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 100345618 ↔ P 903110561 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 178, value 2. -/
theorem cell5_meet : iter 178 100345618 = iter 178 903110561 := by
  decide +kernel
/-- Cell 6 at j = 2722: u = 99 + 2722*128 = 348515, B = 200744722, arrivals 134/134. -/
theorem cell6_arrivals :
    iter 134 200744722 = 1 ∧ iter 134 1806702497 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 200744722 ↔ P 1806702497 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 31, value 12071900. -/
theorem cell6_meet : iter 31 200744722 = iter 31 1806702497 := by
  decide +kernel
/-- Cell 7 at j = 2722: u = 35 + 2722*256 = 696867, B = 401395474, arrivals 219/127. -/
theorem cell7_arrivals :
    iter 219 401395474 = 1 ∧ iter 127 3612559265 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 401395474 ↔ P 3612559265 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 218, value 2. -/
theorem cell7_meet : iter 218 401395474 = iter 218 3612559265 := by
  decide +kernel
/-- Cell 8 at j = 2722: u = 419 + 2722*512 = 1394083, B = 802991890, arrivals 125/136. -/
theorem cell8_arrivals :
    iter 125 802991890 = 1 ∧ iter 136 7226927009 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 802991890 ↔ P 7226927009 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 802991890 ≠ iter k 7226927009 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2722: u = 675 + 2722*1024 = 2788003, B = 1605889810, arrivals 99/126. -/
theorem cell9_arrivals :
    iter 99 1605889810 = 1 ∧ iter 126 14453008289 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1605889810 ↔ P 14453008289 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1605889810 ≠ iter k 14453008289 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2722: u = 163 + 2722*2048 = 5574819, B = 3211095826, arrivals 100/184. -/
theorem cell10_arrivals :
    iter 100 3211095826 = 1 ∧ iter 184 28899862433 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3211095826 ↔ P 28899862433 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 183, value 2. -/
theorem cell10_meet : iter 183 3211095826 = iter 183 28899862433 := by
  decide +kernel
/-- Cell 11 at j = 2722: u = 1187 + 2722*4096 = 11150499, B = 6422687506, arrivals 185/185. -/
theorem cell11_arrivals :
    iter 185 6422687506 = 1 ∧ iter 185 57804187553 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6422687506 ↔ P 57804187553 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 68, value 120971. -/
theorem cell11_meet : iter 68 6422687506 = iter 68 57804187553 := by
  decide +kernel
/-- Cell 12 at j = 2722: u = 7331 + 2722*8192 = 22305955, B = 12848230162, arrivals 129/129. -/
theorem cell12_arrivals :
    iter 129 12848230162 = 1 ∧ iter 129 115634071457 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12848230162 ↔ P 115634071457 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 61, value 42491. -/
theorem cell12_meet : iter 61 12848230162 = iter 61 115634071457 := by
  decide +kernel
/-- Cell 13 at j = 2722: u = 3235 + 2722*16384 = 44600483, B = 25689878290, arrivals 149/133. -/
theorem cell13_arrivals :
    iter 149 25689878290 = 1 ∧ iter 133 231208904609 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25689878290 ↔ P 231208904609 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 148, value 2. -/
theorem cell13_meet : iter 148 25689878290 = iter 148 231208904609 := by
  decide +kernel
/-- Cell 14 at j = 2722: u = 11427 + 2722*32768 = 89205923, B = 51382611730, arrivals 188/188. -/
theorem cell14_arrivals :
    iter 188 51382611730 = 1 ∧ iter 188 462443505569 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 51382611730 ↔ P 462443505569 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 115, value 17480. -/
theorem cell14_meet : iter 115 51382611730 = iter 115 462443505569 := by
  decide +kernel
/-- Cell 16 at j = 2722: u = 27811 + 2722*131072 = 356805795, B = 205520138002, arrivals 190/190. -/
theorem cell16_arrivals :
    iter 190 205520138002 = 1 ∧ iter 190 1849681242017 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 205520138002 ↔ P 1849681242017 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 33, value 1029922634. -/
theorem cell16_meet : iter 33 205520138002 = iter 33 1849681242017 := by
  decide +kernel
/-- Cell 17 at j = 2722: u = 224419 + 2722*262144 = 713780387, B = 411137502994, arrivals 107/191. -/
theorem cell17_arrivals :
    iter 107 411137502994 = 1 ∧ iter 191 3700237526945 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 411137502994 ↔ P 3700237526945 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 190, value 2. -/
theorem cell17_meet : iter 190 411137502994 = iter 190 3700237526945 := by
  decide +kernel
/-- Cell 18 at j = 2722: u = 93347 + 2722*524288 = 1427205283, B = 822070243090, arrivals 138/230. -/
theorem cell18_arrivals :
    iter 138 822070243090 = 1 ∧ iter 230 7398632187809 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 822070243090 ↔ P 7398632187809 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 229, value 2. -/
theorem cell18_meet : iter 229 822070243090 = iter 229 7398632187809 := by
  decide +kernel
/-- Cell 28 at j = 2722: u = 409824419 + 2722*452984832 = 1233434537123, B = 710458293382930, arrivals 162/338. -/
theorem cell28_arrivals :
    iter 162 710458293382930 = 1 ∧ iter 338 6394124640446369 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 710458293382930 ↔ P 6394124640446369 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 337, value 2. -/
theorem cell28_meet : iter 337 710458293382930 = iter 337 6394124640446369 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 2722: [0, 1, 2, 3, 4, 8, 9]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3135826 ≠ iter k 28222433 ∧
    iter k 6272146 ≠ iter k 56449313 ∧
    iter k 12547090 ≠ iter k 112923809 ∧
    iter k 25092370 ≠ iter k 225831329 ∧
    iter k 50182930 ≠ iter k 451646369 ∧
    iter k 802991890 ≠ iter k 7226927009 ∧
    iter k 1605889810 ≠ iter k 14453008289 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell8_never_meet k, cell9_never_meet k⟩

end GuardedOutstandingJ2722
