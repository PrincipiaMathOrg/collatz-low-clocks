set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3118.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3118, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3118 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3118.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3118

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










/-- Cell 0 at j = 3118: u = 0 + 3118*2 = 6236, B = 3592018, arrivals 152/152. -/
theorem cell0_arrivals :
    iter 152 3592018 = 1 ∧ iter 152 32328161 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3592018 ↔ P 32328161 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 32, value 972038. -/
theorem cell0_meet : iter 32 3592018 = iter 32 32328161 := by
  decide +kernel
/-- Cell 1 at j = 3118: u = 1 + 3118*4 = 12473, B = 7184530, arrivals 126/145. -/
theorem cell1_arrivals :
    iter 126 7184530 = 1 ∧ iter 145 64660769 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7184530 ↔ P 64660769 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 7184530 ≠ iter k 64660769 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3118: u = 7 + 3118*8 = 24951, B = 14371858, arrivals 89/154. -/
theorem cell2_arrivals :
    iter 89 14371858 = 1 ∧ iter 154 129346721 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14371858 ↔ P 129346721 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 14371858 ≠ iter k 129346721 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3118: u = 11 + 3118*16 = 49899, B = 28741906, arrivals 101/155. -/
theorem cell3_arrivals :
    iter 101 28741906 = 1 ∧ iter 155 258677153 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28741906 ↔ P 258677153 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 154, value 2. -/
theorem cell3_meet : iter 154 28741906 = iter 154 258677153 := by
  decide +kernel
/-- Cell 4 at j = 3118: u = 19 + 3118*32 = 99795, B = 57482002, arrivals 194/194. -/
theorem cell4_arrivals :
    iter 194 57482002 = 1 ∧ iter 194 517338017 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 57482002 ↔ P 517338017 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 79, value 10406. -/
theorem cell4_meet : iter 79 57482002 = iter 79 517338017 := by
  decide +kernel
/-- Cell 5 at j = 3118: u = 3 + 3118*64 = 199555, B = 114943762, arrivals 73/195. -/
theorem cell5_arrivals :
    iter 73 114943762 = 1 ∧ iter 195 1034493857 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 114943762 ↔ P 1034493857 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 194, value 2. -/
theorem cell5_meet : iter 194 114943762 = iter 194 1034493857 := by
  decide +kernel
/-- Cell 6 at j = 3118: u = 99 + 3118*128 = 399203, B = 229941010, arrivals 104/104. -/
theorem cell6_arrivals :
    iter 104 229941010 = 1 ∧ iter 104 2069469089 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 229941010 ↔ P 2069469089 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 82, value 5204. -/
theorem cell6_meet : iter 82 229941010 = iter 82 2069469089 := by
  decide +kernel
/-- Cell 7 at j = 3118: u = 35 + 3118*256 = 798243, B = 459788050, arrivals 178/105. -/
theorem cell7_arrivals :
    iter 178 459788050 = 1 ∧ iter 105 4138092449 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 459788050 ↔ P 4138092449 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 459788050 ≠ iter k 4138092449 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 3118: u = 419 + 3118*512 = 1596835, B = 919777042, arrivals 155/155. -/
theorem cell8_arrivals :
    iter 155 919777042 = 1 ∧ iter 155 8277993377 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 919777042 ↔ P 8277993377 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 103591757. -/
theorem cell8_meet : iter 19 919777042 = iter 19 8277993377 := by
  decide +kernel
/-- Cell 9 at j = 3118: u = 675 + 3118*1024 = 3193507, B = 1839460114, arrivals 180/218. -/
theorem cell9_arrivals :
    iter 180 1839460114 = 1 ∧ iter 218 16555141025 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1839460114 ↔ P 16555141025 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 217, value 2. -/
theorem cell9_meet : iter 217 1839460114 = iter 217 16555141025 := by
  decide +kernel
/-- Cell 10 at j = 3118: u = 163 + 3118*2048 = 6385827, B = 3678236434, arrivals 200/135. -/
theorem cell10_arrivals :
    iter 200 3678236434 = 1 ∧ iter 135 33104127905 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3678236434 ↔ P 33104127905 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3678236434 ≠ iter k 33104127905 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3118: u = 1187 + 3118*4096 = 12772515, B = 7356968722, arrivals 182/220. -/
theorem cell11_arrivals :
    iter 182 7356968722 = 1 ∧ iter 220 66212718497 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7356968722 ↔ P 66212718497 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 219, value 2. -/
theorem cell11_meet : iter 219 7356968722 = iter 219 66212718497 := by
  decide +kernel
/-- Cell 12 at j = 3118: u = 7331 + 3118*8192 = 25549987, B = 14716792594, arrivals 99/159. -/
theorem cell12_arrivals :
    iter 99 14716792594 = 1 ∧ iter 159 132451133345 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14716792594 ↔ P 132451133345 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 158, value 2. -/
theorem cell12_meet : iter 158 14716792594 = iter 158 132451133345 := by
  decide +kernel
/-- Cell 13 at j = 3118: u = 3235 + 3118*16384 = 51088547, B = 29427003154, arrivals 160/184. -/
theorem cell13_arrivals :
    iter 160 29427003154 = 1 ∧ iter 184 264843028385 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29427003154 ↔ P 264843028385 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 183, value 2. -/
theorem cell13_meet : iter 183 29427003154 = iter 183 264843028385 := by
  decide +kernel
/-- Cell 14 at j = 3118: u = 11427 + 3118*32768 = 102182051, B = 58856861458, arrivals 109/185. -/
theorem cell14_arrivals :
    iter 109 58856861458 = 1 ∧ iter 185 529711753121 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 58856861458 ↔ P 529711753121 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 184, value 2. -/
theorem cell14_meet : iter 184 58856861458 = iter 184 529711753121 := by
  decide +kernel
/-- Cell 16 at j = 3118: u = 27811 + 3118*131072 = 408710307, B = 235417136914, arrivals 111/111. -/
theorem cell16_arrivals :
    iter 111 235417136914 = 1 ∧ iter 111 2118754232225 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 235417136914 ↔ P 2118754232225 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 37, value 221202263. -/
theorem cell16_meet : iter 37 235417136914 = iter 37 2118754232225 := by
  decide +kernel
/-- Cell 17 at j = 3118: u = 224419 + 3118*262144 = 817589411, B = 470931500818, arrivals 180/264. -/
theorem cell17_arrivals :
    iter 180 470931500818 = 1 ∧ iter 264 4238383507361 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 470931500818 ↔ P 4238383507361 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 263, value 2. -/
theorem cell17_meet : iter 263 470931500818 = iter 263 4238383507361 := by
  decide +kernel
/-- Cell 18 at j = 3118: u = 93347 + 3118*524288 = 1634823331, B = 941658238738, arrivals 208/208. -/
theorem cell18_arrivals :
    iter 208 941658238738 = 1 ∧ iter 208 8474924148641 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 941658238738 ↔ P 8474924148641 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 126, value 470. -/
theorem cell18_meet : iter 126 941658238738 = iter 126 8474924148641 := by
  decide +kernel
/-- Cell 28 at j = 3118: u = 409824419 + 3118*452984832 = 1412816530595, B = 813782321622802, arrivals 213/213. -/
theorem cell28_arrivals :
    iter 213 813782321622802 = 1 ∧ iter 213 7324040894605217 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 813782321622802 ↔ P 7324040894605217 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 60, value 16147438661. -/
theorem cell28_meet : iter 60 813782321622802 = iter 60 7324040894605217 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 3118: [1, 2, 7, 10]. -/
theorem never_meet_cells (k : Nat) :
    iter k 7184530 ≠ iter k 64660769 ∧
    iter k 14371858 ≠ iter k 129346721 ∧
    iter k 459788050 ≠ iter k 4138092449 ∧
    iter k 3678236434 ≠ iter k 33104127905 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell7_never_meet k, cell10_never_meet k⟩

end GuardedOutstandingJ3118
