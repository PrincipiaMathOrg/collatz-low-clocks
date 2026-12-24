set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2248.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2248, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2248 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2248.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2248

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










/-- Cell 0 at j = 2248: u = 0 + 2248*2 = 4496, B = 2589778, arrivals 142/69. -/
theorem cell0_arrivals :
    iter 142 2589778 = 1 ∧ iter 69 23308001 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2589778 ↔ P 23308001 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2589778 ≠ iter k 23308001 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2248: u = 1 + 2248*4 = 8993, B = 5180050, arrivals 105/105. -/
theorem cell1_arrivals :
    iter 105 5180050 = 1 ∧ iter 105 46620449 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5180050 ↔ P 46620449 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 74, value 371. -/
theorem cell1_meet : iter 74 5180050 = iter 74 46620449 := by
  decide +kernel
/-- Cell 2 at j = 2248: u = 7 + 2248*8 = 17991, B = 10362898, arrivals 106/190. -/
theorem cell2_arrivals :
    iter 106 10362898 = 1 ∧ iter 190 93266081 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10362898 ↔ P 93266081 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 189, value 2. -/
theorem cell2_meet : iter 189 10362898 = iter 189 93266081 := by
  decide +kernel
/-- Cell 3 at j = 2248: u = 11 + 2248*16 = 35979, B = 20723986, arrivals 72/191. -/
theorem cell3_arrivals :
    iter 72 20723986 = 1 ∧ iter 191 186515873 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20723986 ↔ P 186515873 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 20723986 ≠ iter k 186515873 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2248: u = 19 + 2248*32 = 71955, B = 41446162, arrivals 73/146. -/
theorem cell4_arrivals :
    iter 73 41446162 = 1 ∧ iter 146 373015457 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 41446162 ↔ P 373015457 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 41446162 ≠ iter k 373015457 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2248: u = 3 + 2248*64 = 143875, B = 82872082, arrivals 109/166. -/
theorem cell5_arrivals :
    iter 109 82872082 = 1 ∧ iter 166 745848737 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 82872082 ↔ P 745848737 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 82872082 ≠ iter k 745848737 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2248: u = 99 + 2248*128 = 287843, B = 165797650, arrivals 156/156. -/
theorem cell6_arrivals :
    iter 156 165797650 = 1 ∧ iter 156 1492178849 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 165797650 ↔ P 1492178849 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 27, value 5908349. -/
theorem cell6_meet : iter 27 165797650 = iter 27 1492178849 := by
  decide +kernel
/-- Cell 7 at j = 2248: u = 35 + 2248*256 = 575523, B = 331501330, arrivals 187/187. -/
theorem cell7_arrivals :
    iter 187 331501330 = 1 ∧ iter 187 2983511969 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 331501330 ↔ P 2983511969 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 33187565. -/
theorem cell7_meet : iter 16 331501330 = iter 16 2983511969 := by
  decide +kernel
/-- Cell 8 at j = 2248: u = 419 + 2248*512 = 1151395, B = 663203602, arrivals 158/158. -/
theorem cell8_arrivals :
    iter 158 663203602 = 1 ∧ iter 158 5968832417 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 663203602 ↔ P 5968832417 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 49796435. -/
theorem cell8_meet : iter 18 663203602 = iter 18 5968832417 := by
  decide +kernel
/-- Cell 9 at j = 2248: u = 675 + 2248*1024 = 2302627, B = 1326313234, arrivals 227/78. -/
theorem cell9_arrivals :
    iter 227 1326313234 = 1 ∧ iter 78 11936819105 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1326313234 ↔ P 11936819105 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1326313234 ≠ iter k 11936819105 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2248: u = 163 + 2248*2048 = 4604067, B = 2651942674, arrivals 160/160. -/
theorem cell10_arrivals :
    iter 160 2651942674 = 1 ∧ iter 160 23867484065 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2651942674 ↔ P 23867484065 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 55, value 1683875. -/
theorem cell10_meet : iter 55 2651942674 = iter 55 23867484065 := by
  decide +kernel
/-- Cell 11 at j = 2248: u = 1187 + 2248*4096 = 9208995, B = 5304381202, arrivals 115/115. -/
theorem cell11_arrivals :
    iter 115 5304381202 = 1 ∧ iter 115 47739430817 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5304381202 ↔ P 47739430817 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 88, value 209. -/
theorem cell11_meet : iter 88 5304381202 = iter 88 47739430817 := by
  decide +kernel
/-- Cell 12 at j = 2248: u = 7331 + 2248*8192 = 18422947, B = 10611617554, arrivals 192/146. -/
theorem cell12_arrivals :
    iter 192 10611617554 = 1 ∧ iter 146 95504557985 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10611617554 ↔ P 95504557985 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 191, value 2. -/
theorem cell12_meet : iter 191 10611617554 = iter 191 95504557985 := by
  decide +kernel
/-- Cell 13 at j = 2248: u = 3235 + 2248*16384 = 36834467, B = 21216653074, arrivals 117/193. -/
theorem cell13_arrivals :
    iter 117 21216653074 = 1 ∧ iter 193 190949877665 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21216653074 ↔ P 190949877665 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 192, value 2. -/
theorem cell13_meet : iter 192 21216653074 = iter 192 190949877665 := by
  decide +kernel
/-- Cell 14 at j = 2248: u = 11427 + 2248*32768 = 73673891, B = 42436161298, arrivals 156/118. -/
theorem cell14_arrivals :
    iter 156 42436161298 = 1 ∧ iter 118 381925451681 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 42436161298 ↔ P 381925451681 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 155, value 2. -/
theorem cell14_meet : iter 155 42436161298 = iter 155 381925451681 := by
  decide +kernel
/-- Cell 16 at j = 2248: u = 27811 + 2248*131072 = 294677667, B = 169734336274, arrivals 120/218. -/
theorem cell16_arrivals :
    iter 120 169734336274 = 1 ∧ iter 218 1527609026465 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 169734336274 ↔ P 1527609026465 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 217, value 2. -/
theorem cell16_meet : iter 217 169734336274 = iter 217 1527609026465 := by
  decide +kernel
/-- Cell 17 at j = 2248: u = 224419 + 2248*262144 = 589524131, B = 339565899538, arrivals 135/135. -/
theorem cell17_arrivals :
    iter 135 339565899538 = 1 ∧ iter 135 3056093095841 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 339565899538 ↔ P 3056093095841 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 104, value 4007. -/
theorem cell17_meet : iter 104 339565899538 = iter 104 3056093095841 := by
  decide +kernel
/-- Cell 18 at j = 2248: u = 93347 + 2248*524288 = 1178692771, B = 678927036178, arrivals 136/122. -/
theorem cell18_arrivals :
    iter 136 678927036178 = 1 ∧ iter 122 6110343325601 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 678927036178 ↔ P 6110343325601 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 135, value 2. -/
theorem cell18_meet : iter 135 678927036178 = iter 135 6110343325601 := by
  decide +kernel
/-- Cell 28 at j = 2248: u = 409824419 + 2248*452984832 = 1018719726755, B = 586782562610962, arrivals 241/241. -/
theorem cell28_arrivals :
    iter 241 586782562610962 = 1 ∧ iter 241 5281043063498657 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 586782562610962 ↔ P 5281043063498657 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 37, value 183783888209. -/
theorem cell28_meet : iter 37 586782562610962 = iter 37 5281043063498657 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 2248: [0, 3, 4, 5, 9]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2589778 ≠ iter k 23308001 ∧
    iter k 20723986 ≠ iter k 186515873 ∧
    iter k 41446162 ≠ iter k 373015457 ∧
    iter k 82872082 ≠ iter k 745848737 ∧
    iter k 1326313234 ≠ iter k 11936819105 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell9_never_meet k⟩

end GuardedOutstandingJ2248
