set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3852.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3852, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3852 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3852.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3852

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










/-- Cell 0 at j = 3852: u = 0 + 3852*2 = 7704, B = 4437586, arrivals 111/127. -/
theorem cell0_arrivals :
    iter 111 4437586 = 1 ∧ iter 127 39938273 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4437586 ↔ P 39938273 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 126, value 2. -/
theorem cell0_meet : iter 126 4437586 = iter 126 39938273 := by
  decide +kernel
/-- Cell 1 at j = 3852: u = 1 + 3852*4 = 15409, B = 8875666, arrivals 96/185. -/
theorem cell1_arrivals :
    iter 96 8875666 = 1 ∧ iter 185 79880993 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8875666 ↔ P 79880993 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 8875666 ≠ iter k 79880993 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3852: u = 7 + 3852*8 = 30823, B = 17754130, arrivals 97/186. -/
theorem cell2_arrivals :
    iter 97 17754130 = 1 ∧ iter 186 159787169 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17754130 ↔ P 159787169 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 17754130 ≠ iter k 159787169 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3852: u = 11 + 3852*16 = 61643, B = 35506450, arrivals 182/187. -/
theorem cell3_arrivals :
    iter 182 35506450 = 1 ∧ iter 187 319558049 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35506450 ↔ P 319558049 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 35506450 ≠ iter k 319558049 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3852: u = 19 + 3852*32 = 123283, B = 71011090, arrivals 123/142. -/
theorem cell4_arrivals :
    iter 123 71011090 = 1 ∧ iter 142 639099809 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 71011090 ↔ P 639099809 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 71011090 ≠ iter k 639099809 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3852: u = 3 + 3852*64 = 246531, B = 142001938, arrivals 132/116. -/
theorem cell5_arrivals :
    iter 132 142001938 = 1 ∧ iter 116 1278017441 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 142001938 ↔ P 1278017441 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 131, value 2. -/
theorem cell5_meet : iter 131 142001938 = iter 131 1278017441 := by
  decide +kernel
/-- Cell 6 at j = 3852: u = 99 + 3852*128 = 493155, B = 284057362, arrivals 144/144. -/
theorem cell6_arrivals :
    iter 144 284057362 = 1 ∧ iter 144 2556516257 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 284057362 ↔ P 2556516257 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 20, value 15996269. -/
theorem cell6_meet : iter 20 284057362 = iter 20 2556516257 := by
  decide +kernel
/-- Cell 7 at j = 3852: u = 35 + 3852*256 = 986147, B = 568020754, arrivals 134/134. -/
theorem cell7_arrivals :
    iter 134 568020754 = 1 ∧ iter 134 5112186785 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 568020754 ↔ P 5112186785 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 56866214. -/
theorem cell7_meet : iter 16 568020754 = iter 16 5112186785 := by
  decide +kernel
/-- Cell 8 at j = 3852: u = 419 + 3852*512 = 1972643, B = 1136242450, arrivals 138/103. -/
theorem cell8_arrivals :
    iter 138 1136242450 = 1 ∧ iter 103 10226182049 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1136242450 ↔ P 10226182049 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 1136242450 ≠ iter k 10226182049 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3852: u = 675 + 3852*1024 = 3945123, B = 2272390930, arrivals 128/193. -/
theorem cell9_arrivals :
    iter 128 2272390930 = 1 ∧ iter 193 20451518369 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2272390930 ↔ P 20451518369 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2272390930 ≠ iter k 20451518369 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3852: u = 163 + 3852*2048 = 7889059, B = 4544098066, arrivals 148/213. -/
theorem cell10_arrivals :
    iter 148 4544098066 = 1 ∧ iter 213 40896882593 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4544098066 ↔ P 40896882593 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4544098066 ≠ iter k 40896882593 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3852: u = 1187 + 3852*4096 = 15778979, B = 9088691986, arrivals 122/260. -/
theorem cell11_arrivals :
    iter 122 9088691986 = 1 ∧ iter 260 81798227873 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9088691986 ↔ P 81798227873 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 259, value 2. -/
theorem cell11_meet : iter 259 9088691986 = iter 259 81798227873 := by
  decide +kernel
/-- Cell 12 at j = 3852: u = 7331 + 3852*8192 = 31562915, B = 18180239122, arrivals 107/158. -/
theorem cell12_arrivals :
    iter 107 18180239122 = 1 ∧ iter 158 163622152097 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18180239122 ↔ P 163622152097 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 18180239122 ≠ iter k 163622152097 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3852: u = 3235 + 3852*16384 = 63114403, B = 36353896210, arrivals 108/108. -/
theorem cell13_arrivals :
    iter 108 36353896210 = 1 ∧ iter 108 327185065889 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36353896210 ↔ P 327185065889 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 61, value 87644090. -/
theorem cell13_meet : iter 61 36353896210 = iter 61 327185065889 := by
  decide +kernel
/-- Cell 14 at j = 3852: u = 11427 + 3852*32768 = 126233763, B = 72710647570, arrivals 193/141. -/
theorem cell14_arrivals :
    iter 193 72710647570 = 1 ∧ iter 141 654395828129 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 72710647570 ↔ P 654395828129 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 192, value 2. -/
theorem cell14_meet : iter 192 72710647570 = iter 192 654395828129 := by
  decide +kernel
/-- Cell 16 at j = 3852: u = 27811 + 3852*131072 = 504917155, B = 290832281362, arrivals 181/146. -/
theorem cell16_arrivals :
    iter 181 290832281362 = 1 ∧ iter 146 2617490532257 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 290832281362 ↔ P 2617490532257 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 290832281362 ≠ iter k 2617490532257 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3852: u = 224419 + 3852*262144 = 1010003107, B = 581761789714, arrivals 201/196. -/
theorem cell17_arrivals :
    iter 201 581761789714 = 1 ∧ iter 196 5235856107425 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 581761789714 ↔ P 5235856107425 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 581761789714 ≠ iter k 5235856107425 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3852: u = 93347 + 3852*524288 = 2019650723, B = 1163318816530, arrivals 129/113. -/
theorem cell18_arrivals :
    iter 129 1163318816530 = 1 ∧ iter 113 10469869348769 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1163318816530 ↔ P 10469869348769 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 128, value 2. -/
theorem cell18_meet : iter 128 1163318816530 = iter 128 10469869348769 := by
  decide +kernel
/-- Cell 28 at j = 3852: u = 409824419 + 3852*452984832 = 1745307397283, B = 1005297060835090, arrivals 188/310. -/
theorem cell28_arrivals :
    iter 188 1005297060835090 = 1 ∧ iter 310 9047673547515809 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1005297060835090 ↔ P 9047673547515809 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 309, value 2. -/
theorem cell28_meet : iter 309 1005297060835090 = iter 309 9047673547515809 := by
  decide +kernel
/-- The 10 opposite-parity cells at j = 3852: [1, 2, 3, 4, 8, 9, 10, 12, 16, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 8875666 ≠ iter k 79880993 ∧
    iter k 17754130 ≠ iter k 159787169 ∧
    iter k 35506450 ≠ iter k 319558049 ∧
    iter k 71011090 ≠ iter k 639099809 ∧
    iter k 1136242450 ≠ iter k 10226182049 ∧
    iter k 2272390930 ≠ iter k 20451518369 ∧
    iter k 4544098066 ≠ iter k 40896882593 ∧
    iter k 18180239122 ≠ iter k 163622152097 ∧
    iter k 290832281362 ≠ iter k 2617490532257 ∧
    iter k 581761789714 ≠ iter k 5235856107425 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell8_never_meet k, cell9_never_meet k, cell10_never_meet k, cell12_never_meet k, cell16_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ3852
