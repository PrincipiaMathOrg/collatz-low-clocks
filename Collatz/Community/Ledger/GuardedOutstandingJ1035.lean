set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1035.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1035, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1035 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1035.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1035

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










/-- Cell 0 at j = 1035: u = 0 + 1035*2 = 2070, B = 1192402, arrivals 68/152. -/
theorem cell0_arrivals :
    iter 68 1192402 = 1 ∧ iter 152 10731617 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1192402 ↔ P 10731617 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 151, value 2. -/
theorem cell0_meet : iter 151 1192402 = iter 151 10731617 := by
  decide +kernel
/-- Cell 1 at j = 1035: u = 1 + 1035*4 = 4141, B = 2385298, arrivals 172/99. -/
theorem cell1_arrivals :
    iter 172 2385298 = 1 ∧ iter 99 21467681 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2385298 ↔ P 21467681 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 2385298 ≠ iter k 21467681 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1035: u = 7 + 1035*8 = 8287, B = 4773394, arrivals 73/73. -/
theorem cell2_arrivals :
    iter 73 4773394 = 1 ∧ iter 73 42960545 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4773394 ↔ P 42960545 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 45, value 12773. -/
theorem cell2_meet : iter 45 4773394 = iter 45 42960545 := by
  decide +kernel
/-- Cell 3 at j = 1035: u = 11 + 1035*16 = 16571, B = 9544978, arrivals 71/174. -/
theorem cell3_arrivals :
    iter 71 9544978 = 1 ∧ iter 174 85904801 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9544978 ↔ P 85904801 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 9544978 ≠ iter k 85904801 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1035: u = 19 + 1035*32 = 33139, B = 19088146, arrivals 129/102. -/
theorem cell4_arrivals :
    iter 129 19088146 = 1 ∧ iter 102 171793313 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19088146 ↔ P 171793313 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 19088146 ≠ iter k 171793313 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1035: u = 3 + 1035*64 = 66243, B = 38156050, arrivals 119/100. -/
theorem cell5_arrivals :
    iter 119 38156050 = 1 ∧ iter 100 343404449 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38156050 ↔ P 343404449 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 38156050 ≠ iter k 343404449 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1035: u = 99 + 1035*128 = 132579, B = 76365586, arrivals 242/150. -/
theorem cell6_arrivals :
    iter 242 76365586 = 1 ∧ iter 150 687290273 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 76365586 ↔ P 687290273 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 241, value 2. -/
theorem cell6_meet : iter 241 76365586 = iter 241 687290273 := by
  decide +kernel
/-- Cell 7 at j = 1035: u = 35 + 1035*256 = 264995, B = 152637202, arrivals 124/105. -/
theorem cell7_arrivals :
    iter 124 152637202 = 1 ∧ iter 105 1373734817 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 152637202 ↔ P 1373734817 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 152637202 ≠ iter k 1373734817 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 1035: u = 419 + 1035*512 = 530339, B = 305475346, arrivals 141/114. -/
theorem cell8_arrivals :
    iter 141 305475346 = 1 ∧ iter 114 2749278113 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 305475346 ↔ P 2749278113 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 305475346 ≠ iter k 2749278113 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1035: u = 675 + 1035*1024 = 1060515, B = 610856722, arrivals 153/153. -/
theorem cell9_arrivals :
    iter 153 610856722 = 1 ∧ iter 153 5497710497 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 610856722 ↔ P 5497710497 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 78, value 8201. -/
theorem cell9_meet : iter 78 610856722 = iter 78 5497710497 := by
  decide +kernel
/-- Cell 10 at j = 1035: u = 163 + 1035*2048 = 2119843, B = 1221029650, arrivals 108/162. -/
theorem cell10_arrivals :
    iter 108 1221029650 = 1 ∧ iter 162 10989266849 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1221029650 ↔ P 10989266849 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 161, value 2. -/
theorem cell10_meet : iter 161 1221029650 = iter 161 10989266849 := by
  decide +kernel
/-- Cell 11 at j = 1035: u = 1187 + 1035*4096 = 4240547, B = 2442555154, arrivals 128/190. -/
theorem cell11_arrivals :
    iter 128 2442555154 = 1 ∧ iter 190 21982996385 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2442555154 ↔ P 21982996385 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 189, value 2. -/
theorem cell11_meet : iter 189 2442555154 = iter 189 21982996385 := by
  decide +kernel
/-- Cell 12 at j = 1035: u = 7331 + 1035*8192 = 8486051, B = 4887965458, arrivals 83/156. -/
theorem cell12_arrivals :
    iter 83 4887965458 = 1 ∧ iter 156 43991689121 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4887965458 ↔ P 43991689121 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 4887965458 ≠ iter k 43991689121 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1035: u = 3235 + 1035*16384 = 16960675, B = 9769348882, arrivals 165/165. -/
theorem cell13_arrivals :
    iter 165 9769348882 = 1 ∧ iter 165 87924139937 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9769348882 ↔ P 87924139937 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 47, value 19604960. -/
theorem cell13_meet : iter 47 9769348882 = iter 47 87924139937 := by
  decide +kernel
/-- Cell 14 at j = 1035: u = 11427 + 1035*32768 = 33926307, B = 19541552914, arrivals 158/269. -/
theorem cell14_arrivals :
    iter 158 19541552914 = 1 ∧ iter 269 175873976225 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19541552914 ↔ P 175873976225 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 19541552914 ≠ iter k 175873976225 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1035: u = 27811 + 1035*131072 = 135687331, B = 78155902738, arrivals 187/168. -/
theorem cell16_arrivals :
    iter 187 78155902738 = 1 ∧ iter 168 703403124641 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 78155902738 ↔ P 703403124641 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 78155902738 ≠ iter k 703403124641 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1035: u = 224419 + 1035*262144 = 271543459, B = 156409032466, arrivals 150/150. -/
theorem cell17_arrivals :
    iter 150 156409032466 = 1 ∧ iter 150 1407681292193 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 156409032466 ↔ P 1407681292193 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 140, value 11. -/
theorem cell17_meet : iter 140 156409032466 = iter 140 1407681292193 := by
  decide +kernel
/-- Cell 18 at j = 1035: u = 93347 + 1035*524288 = 542731427, B = 312613302034, arrivals 170/227. -/
theorem cell18_arrivals :
    iter 170 312613302034 = 1 ∧ iter 227 2813519718305 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 312613302034 ↔ P 2813519718305 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 312613302034 ≠ iter k 2813519718305 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1035: u = 409824419 + 1035*452984832 = 469249125539, B = 270287496310546, arrivals 259/167. -/
theorem cell28_arrivals :
    iter 259 270287496310546 = 1 ∧ iter 167 2432587466794913 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 270287496310546 ↔ P 2432587466794913 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 258, value 2. -/
theorem cell28_meet : iter 258 270287496310546 = iter 258 2432587466794913 := by
  decide +kernel
/-- The 10 opposite-parity cells at j = 1035: [1, 3, 4, 5, 7, 8, 12, 14, 16, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2385298 ≠ iter k 21467681 ∧
    iter k 9544978 ≠ iter k 85904801 ∧
    iter k 19088146 ≠ iter k 171793313 ∧
    iter k 38156050 ≠ iter k 343404449 ∧
    iter k 152637202 ≠ iter k 1373734817 ∧
    iter k 305475346 ≠ iter k 2749278113 ∧
    iter k 4887965458 ≠ iter k 43991689121 ∧
    iter k 19541552914 ≠ iter k 175873976225 ∧
    iter k 78155902738 ≠ iter k 703403124641 ∧
    iter k 312613302034 ≠ iter k 2813519718305 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell7_never_meet k, cell8_never_meet k, cell12_never_meet k, cell14_never_meet k, cell16_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1035
