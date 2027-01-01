set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2431.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2431, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2431 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2431.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2431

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










/-- Cell 0 at j = 2431: u = 0 + 2431*2 = 4862, B = 2800594, arrivals 158/177. -/
theorem cell0_arrivals :
    iter 158 2800594 = 1 ∧ iter 177 25205345 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2800594 ↔ P 25205345 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2800594 ≠ iter k 25205345 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2431: u = 1 + 2431*4 = 9725, B = 5601682, arrivals 94/94. -/
theorem cell1_arrivals :
    iter 94 5601682 = 1 ∧ iter 94 50415137 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5601682 ↔ P 50415137 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 28, value 99812. -/
theorem cell1_meet : iter 28 5601682 = iter 28 50415137 := by
  decide +kernel
/-- Cell 2 at j = 2431: u = 7 + 2431*8 = 19455, B = 11206162, arrivals 57/95. -/
theorem cell2_arrivals :
    iter 57 11206162 = 1 ∧ iter 95 100855457 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11206162 ↔ P 100855457 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 94, value 2. -/
theorem cell2_meet : iter 94 11206162 = iter 94 100855457 := by
  decide +kernel
/-- Cell 3 at j = 2431: u = 11 + 2431*16 = 38907, B = 22410514, arrivals 91/69. -/
theorem cell3_arrivals :
    iter 91 22410514 = 1 ∧ iter 69 201694625 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22410514 ↔ P 201694625 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 90, value 2. -/
theorem cell3_meet : iter 90 22410514 = iter 90 201694625 := by
  decide +kernel
/-- Cell 4 at j = 2431: u = 19 + 2431*32 = 77811, B = 44819218, arrivals 116/97. -/
theorem cell4_arrivals :
    iter 116 44819218 = 1 ∧ iter 97 403372961 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 44819218 ↔ P 403372961 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 44819218 ≠ iter k 403372961 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2431: u = 3 + 2431*64 = 155587, B = 89618194, arrivals 98/125. -/
theorem cell5_arrivals :
    iter 98 89618194 = 1 ∧ iter 125 806563745 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 89618194 ↔ P 806563745 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 89618194 ≠ iter k 806563745 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2431: u = 99 + 2431*128 = 311267, B = 179289874, arrivals 99/94. -/
theorem cell6_arrivals :
    iter 99 179289874 = 1 ∧ iter 94 1613608865 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 179289874 ↔ P 1613608865 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 179289874 ≠ iter k 1613608865 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2431: u = 35 + 2431*256 = 622371, B = 358485778, arrivals 95/95. -/
theorem cell7_arrivals :
    iter 95 358485778 = 1 ∧ iter 95 3226372001 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 358485778 ↔ P 3226372001 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 80750378. -/
theorem cell7_meet : iter 18 358485778 = iter 18 3226372001 := by
  decide +kernel
/-- Cell 8 at j = 2431: u = 419 + 2431*512 = 1245091, B = 717172498, arrivals 166/101. -/
theorem cell8_arrivals :
    iter 166 717172498 = 1 ∧ iter 101 6454552481 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 717172498 ↔ P 6454552481 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 717172498 ≠ iter k 6454552481 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2431: u = 675 + 2431*1024 = 2490019, B = 1434251026, arrivals 102/102. -/
theorem cell9_arrivals :
    iter 102 1434251026 = 1 ∧ iter 102 12908259233 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1434251026 ↔ P 12908259233 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 58, value 37946. -/
theorem cell9_meet : iter 58 1434251026 = iter 58 12908259233 := by
  decide +kernel
/-- Cell 10 at j = 2431: u = 163 + 2431*2048 = 4978851, B = 2867818258, arrivals 168/182. -/
theorem cell10_arrivals :
    iter 168 2867818258 = 1 ∧ iter 182 25810364321 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2867818258 ↔ P 25810364321 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 181, value 2. -/
theorem cell10_meet : iter 181 2867818258 = iter 181 25810364321 := by
  decide +kernel
/-- Cell 11 at j = 2431: u = 1187 + 2431*4096 = 9958563, B = 5736132370, arrivals 85/183. -/
theorem cell11_arrivals :
    iter 85 5736132370 = 1 ∧ iter 183 51625191329 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5736132370 ↔ P 51625191329 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 182, value 2. -/
theorem cell11_meet : iter 182 5736132370 = iter 182 51625191329 := by
  decide +kernel
/-- Cell 12 at j = 2431: u = 7331 + 2431*8192 = 19922083, B = 11475119890, arrivals 124/227. -/
theorem cell12_arrivals :
    iter 124 11475119890 = 1 ∧ iter 227 103276079009 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11475119890 ↔ P 103276079009 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 11475119890 ≠ iter k 103276079009 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2431: u = 3235 + 2431*16384 = 39832739, B = 22943657746, arrivals 201/228. -/
theorem cell13_arrivals :
    iter 201 22943657746 = 1 ∧ iter 228 206492919713 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22943657746 ↔ P 206492919713 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 22943657746 ≠ iter k 206492919713 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2431: u = 11427 + 2431*32768 = 79670435, B = 45890170642, arrivals 186/286. -/
theorem cell14_arrivals :
    iter 186 45890170642 = 1 ∧ iter 286 413011535777 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 45890170642 ↔ P 413011535777 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 285, value 2. -/
theorem cell14_meet : iter 285 45890170642 = iter 285 413011535777 := by
  decide +kernel
/-- Cell 16 at j = 2431: u = 27811 + 2431*131072 = 318663843, B = 183550373650, arrivals 104/104. -/
theorem cell16_arrivals :
    iter 104 183550373650 = 1 ∧ iter 104 1651953362849 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 183550373650 ↔ P 1651953362849 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 76, value 4502. -/
theorem cell16_meet : iter 76 183550373650 = iter 76 1651953362849 := by
  decide +kernel
/-- Cell 17 at j = 2431: u = 224419 + 2431*262144 = 637496483, B = 367197974290, arrivals 232/232. -/
theorem cell17_arrivals :
    iter 232 367197974290 = 1 ∧ iter 232 3304781768609 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 367197974290 ↔ P 3304781768609 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 109, value 888266. -/
theorem cell17_meet : iter 109 367197974290 = iter 109 3304781768609 := by
  decide +kernel
/-- Cell 18 at j = 2431: u = 93347 + 2431*524288 = 1274637475, B = 734191185682, arrivals 233/206. -/
theorem cell18_arrivals :
    iter 233 734191185682 = 1 ∧ iter 206 6607720671137 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 734191185682 ↔ P 6607720671137 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 734191185682 ≠ iter k 6607720671137 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2431: u = 409824419 + 2431*452984832 = 1101615951011, B = 634530787782418, arrivals 200/257. -/
theorem cell28_arrivals :
    iter 200 634530787782418 = 1 ∧ iter 257 5710777090041761 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 634530787782418 ↔ P 5710777090041761 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 634530787782418 ≠ iter k 5710777090041761 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 9 opposite-parity cells at j = 2431: [0, 4, 5, 6, 8, 12, 13, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2800594 ≠ iter k 25205345 ∧
    iter k 44819218 ≠ iter k 403372961 ∧
    iter k 89618194 ≠ iter k 806563745 ∧
    iter k 179289874 ≠ iter k 1613608865 ∧
    iter k 717172498 ≠ iter k 6454552481 ∧
    iter k 11475119890 ≠ iter k 103276079009 ∧
    iter k 22943657746 ≠ iter k 206492919713 ∧
    iter k 734191185682 ≠ iter k 6607720671137 ∧
    iter k 634530787782418 ≠ iter k 5710777090041761 :=
  ⟨cell0_never_meet k, cell4_never_meet k, cell5_never_meet k, cell6_never_meet k, cell8_never_meet k, cell12_never_meet k, cell13_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2431
