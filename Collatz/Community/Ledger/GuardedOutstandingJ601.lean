set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 601.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 601, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 601 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 601.  For the 3 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ601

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










/-- Cell 0 at j = 601: u = 0 + 601*2 = 1202, B = 692434, arrivals 148/91. -/
theorem cell0_arrivals :
    iter 148 692434 = 1 ∧ iter 91 6231905 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 692434 ↔ P 6231905 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 692434 ≠ iter k 6231905 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 601: u = 1 + 601*4 = 2405, B = 1385362, arrivals 111/130. -/
theorem cell1_arrivals :
    iter 111 1385362 = 1 ∧ iter 130 12468257 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1385362 ↔ P 12468257 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 1385362 ≠ iter k 12468257 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 601: u = 7 + 601*8 = 4815, B = 2773522, arrivals 104/104. -/
theorem cell2_arrivals :
    iter 104 2773522 = 1 ∧ iter 104 24961697 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2773522 ↔ P 24961697 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 34, value 6950. -/
theorem cell2_meet : iter 34 2773522 = iter 34 24961697 := by
  decide +kernel
/-- Cell 3 at j = 601: u = 11 + 601*16 = 9627, B = 5545234, arrivals 132/132. -/
theorem cell3_arrivals :
    iter 132 5545234 = 1 ∧ iter 132 49907105 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5545234 ↔ P 49907105 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 29, value 1333865. -/
theorem cell3_meet : iter 29 5545234 = iter 29 49907105 := by
  decide +kernel
/-- Cell 4 at j = 601: u = 19 + 601*32 = 19251, B = 11088658, arrivals 125/125. -/
theorem cell4_arrivals :
    iter 125 11088658 = 1 ∧ iter 125 99797921 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11088658 ↔ P 99797921 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 68, value 1883. -/
theorem cell4_meet : iter 68 11088658 = iter 68 99797921 := by
  decide +kernel
/-- Cell 5 at j = 601: u = 3 + 601*64 = 38467, B = 22157074, arrivals 172/172. -/
theorem cell5_arrivals :
    iter 172 22157074 = 1 ∧ iter 172 199413665 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22157074 ↔ P 199413665 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 78, value 216587. -/
theorem cell5_meet : iter 78 22157074 = iter 78 199413665 := by
  decide +kernel
/-- Cell 6 at j = 601: u = 99 + 601*128 = 77027, B = 44367634, arrivals 127/227. -/
theorem cell6_arrivals :
    iter 127 44367634 = 1 ∧ iter 227 399308705 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 44367634 ↔ P 399308705 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 226, value 2. -/
theorem cell6_meet : iter 226 44367634 = iter 226 399308705 := by
  decide +kernel
/-- Cell 7 at j = 601: u = 35 + 601*256 = 153891, B = 88641298, arrivals 128/128. -/
theorem cell7_arrivals :
    iter 128 88641298 = 1 ∧ iter 128 797771681 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 88641298 ↔ P 797771681 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 13311209. -/
theorem cell7_meet : iter 17 88641298 = iter 17 797771681 := by
  decide +kernel
/-- Cell 8 at j = 601: u = 419 + 601*512 = 308131, B = 177483538, arrivals 129/99. -/
theorem cell8_arrivals :
    iter 129 177483538 = 1 ∧ iter 99 1597351841 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 177483538 ↔ P 1597351841 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 128, value 2. -/
theorem cell8_meet : iter 128 177483538 = iter 128 1597351841 := by
  decide +kernel
/-- Cell 9 at j = 601: u = 675 + 601*1024 = 616099, B = 354873106, arrivals 100/130. -/
theorem cell9_arrivals :
    iter 100 354873106 = 1 ∧ iter 130 3193857953 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 354873106 ↔ P 3193857953 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 129, value 2. -/
theorem cell9_meet : iter 129 354873106 = iter 129 3193857953 := by
  decide +kernel
/-- Cell 10 at j = 601: u = 163 + 601*2048 = 1231011, B = 709062418, arrivals 158/131. -/
theorem cell10_arrivals :
    iter 158 709062418 = 1 ∧ iter 131 6381561761 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 709062418 ↔ P 6381561761 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 709062418 ≠ iter k 6381561761 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 601: u = 1187 + 601*4096 = 2462883, B = 1418620690, arrivals 148/148. -/
theorem cell11_arrivals :
    iter 148 1418620690 = 1 ∧ iter 148 12767586209 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1418620690 ↔ P 12767586209 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 27, value 50553821. -/
theorem cell11_meet : iter 27 1418620690 = iter 27 12767586209 := by
  decide +kernel
/-- Cell 12 at j = 601: u = 7331 + 601*8192 = 4930723, B = 2840096530, arrivals 133/233. -/
theorem cell12_arrivals :
    iter 133 2840096530 = 1 ∧ iter 233 25560868769 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2840096530 ↔ P 25560868769 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 232, value 2. -/
theorem cell12_meet : iter 232 2840096530 = iter 232 25560868769 := by
  decide +kernel
/-- Cell 13 at j = 601: u = 3235 + 601*16384 = 9850019, B = 5673611026, arrivals 134/134. -/
theorem cell13_arrivals :
    iter 134 5673611026 = 1 ∧ iter 134 51062499233 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5673611026 ↔ P 51062499233 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 64, value 63326. -/
theorem cell13_meet : iter 64 5673611026 = iter 64 51062499233 := by
  decide +kernel
/-- Cell 14 at j = 601: u = 11427 + 601*32768 = 19704995, B = 11350077202, arrivals 189/135. -/
theorem cell14_arrivals :
    iter 189 11350077202 = 1 ∧ iter 135 102150694817 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11350077202 ↔ P 102150694817 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 188, value 2. -/
theorem cell14_meet : iter 188 11350077202 = iter 188 102150694817 := by
  decide +kernel
/-- Cell 16 at j = 601: u = 27811 + 601*131072 = 78802083, B = 45389999890, arrivals 137/121. -/
theorem cell16_arrivals :
    iter 137 45389999890 = 1 ∧ iter 121 408509999009 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 45389999890 ↔ P 408509999009 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 136, value 2. -/
theorem cell16_meet : iter 136 45389999890 = iter 136 408509999009 := by
  decide +kernel
/-- Cell 17 at j = 601: u = 224419 + 601*262144 = 157772963, B = 90877226770, arrivals 154/108. -/
theorem cell17_arrivals :
    iter 154 90877226770 = 1 ∧ iter 108 817895040929 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 90877226770 ↔ P 817895040929 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 153, value 2. -/
theorem cell17_meet : iter 153 90877226770 = iter 153 817895040929 := by
  decide +kernel
/-- Cell 18 at j = 601: u = 93347 + 601*524288 = 315190435, B = 181549690642, arrivals 123/193. -/
theorem cell18_arrivals :
    iter 123 181549690642 = 1 ∧ iter 193 1633947215777 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 181549690642 ↔ P 1633947215777 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 192, value 2. -/
theorem cell18_meet : iter 192 181549690642 = iter 192 1633947215777 := by
  decide +kernel
/-- Cell 28 at j = 601: u = 409824419 + 601*452984832 = 272653708451, B = 157048536067858, arrivals 244/244. -/
theorem cell28_arrivals :
    iter 244 157048536067858 = 1 ∧ iter 244 1413436824610721 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 157048536067858 ↔ P 1413436824610721 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 36, value 32792374820. -/
theorem cell28_meet : iter 36 157048536067858 = iter 36 1413436824610721 := by
  decide +kernel
/-- The 3 opposite-parity cells at j = 601: [0, 1, 10]. -/
theorem never_meet_cells (k : Nat) :
    iter k 692434 ≠ iter k 6231905 ∧
    iter k 1385362 ≠ iter k 12468257 ∧
    iter k 709062418 ≠ iter k 6381561761 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell10_never_meet k⟩

end GuardedOutstandingJ601
