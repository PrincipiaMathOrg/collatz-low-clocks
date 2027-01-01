set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1360.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1360, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1360 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1360.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1360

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










/-- Cell 0 at j = 1360: u = 0 + 1360*2 = 2720, B = 1566802, arrivals 89/73. -/
theorem cell0_arrivals :
    iter 89 1566802 = 1 ∧ iter 73 14101217 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1566802 ↔ P 14101217 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 88, value 2. -/
theorem cell0_meet : iter 88 1566802 = iter 88 14101217 := by
  decide +kernel
/-- Cell 1 at j = 1360: u = 1 + 1360*4 = 5441, B = 3134098, arrivals 90/90. -/
theorem cell1_arrivals :
    iter 90 3134098 = 1 ∧ iter 90 28206881 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3134098 ↔ P 28206881 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 55, value 1991. -/
theorem cell1_meet : iter 55 3134098 = iter 55 28206881 := by
  decide +kernel
/-- Cell 2 at j = 1360: u = 7 + 1360*8 = 10887, B = 6270994, arrivals 105/140. -/
theorem cell2_arrivals :
    iter 105 6270994 = 1 ∧ iter 140 56438945 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6270994 ↔ P 56438945 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 6270994 ≠ iter k 56438945 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1360: u = 11 + 1360*16 = 21771, B = 12540178, arrivals 122/122. -/
theorem cell3_arrivals :
    iter 122 12540178 = 1 ∧ iter 122 112861601 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12540178 ↔ P 112861601 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 71, value 7175. -/
theorem cell3_meet : iter 71 12540178 = iter 71 112861601 := by
  decide +kernel
/-- Cell 4 at j = 1360: u = 19 + 1360*32 = 43539, B = 25078546, arrivals 215/150. -/
theorem cell4_arrivals :
    iter 215 25078546 = 1 ∧ iter 150 225706913 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25078546 ↔ P 225706913 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 25078546 ≠ iter k 225706913 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1360: u = 3 + 1360*64 = 87043, B = 50136850, arrivals 94/94. -/
theorem cell5_arrivals :
    iter 94 50136850 = 1 ∧ iter 94 451231649 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 50136850 ↔ P 451231649 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 53, value 4718. -/
theorem cell5_meet : iter 53 50136850 = iter 53 451231649 := by
  decide +kernel
/-- Cell 6 at j = 1360: u = 99 + 1360*128 = 174179, B = 100327186, arrivals 95/179. -/
theorem cell6_arrivals :
    iter 95 100327186 = 1 ∧ iter 179 902944673 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 100327186 ↔ P 902944673 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 178, value 2. -/
theorem cell6_meet : iter 178 100327186 = iter 178 902944673 := by
  decide +kernel
/-- Cell 7 at j = 1360: u = 35 + 1360*256 = 348195, B = 200560402, arrivals 126/126. -/
theorem cell7_arrivals :
    iter 126 200560402 = 1 ∧ iter 126 1805043617 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 200560402 ↔ P 1805043617 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 20078687. -/
theorem cell7_meet : iter 16 200560402 = iter 16 1805043617 := by
  decide +kernel
/-- Cell 8 at j = 1360: u = 419 + 1360*512 = 696739, B = 401321746, arrivals 146/146. -/
theorem cell8_arrivals :
    iter 146 401321746 = 1 ∧ iter 146 3611895713 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 401321746 ↔ P 3611895713 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 30133118. -/
theorem cell8_meet : iter 18 401321746 = iter 18 3611895713 := by
  decide +kernel
/-- Cell 9 at j = 1360: u = 675 + 1360*1024 = 1393315, B = 802549522, arrivals 147/82. -/
theorem cell9_arrivals :
    iter 147 802549522 = 1 ∧ iter 82 7222945697 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 802549522 ↔ P 7222945697 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 802549522 ≠ iter k 7222945697 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1360: u = 163 + 1360*2048 = 2785443, B = 1604415250, arrivals 99/156. -/
theorem cell10_arrivals :
    iter 99 1604415250 = 1 ∧ iter 156 14439737249 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1604415250 ↔ P 14439737249 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1604415250 ≠ iter k 14439737249 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1360: u = 1187 + 1360*4096 = 5571747, B = 3209326354, arrivals 100/146. -/
theorem cell11_arrivals :
    iter 100 3209326354 = 1 ∧ iter 146 28883937185 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3209326354 ↔ P 28883937185 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 145, value 2. -/
theorem cell11_meet : iter 145 3209326354 = iter 145 28883937185 := by
  decide +kernel
/-- Cell 12 at j = 1360: u = 7331 + 1360*8192 = 11148451, B = 6421507858, arrivals 128/115. -/
theorem cell12_arrivals :
    iter 128 6421507858 = 1 ∧ iter 115 57793570721 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6421507858 ↔ P 57793570721 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 6421507858 ≠ iter k 57793570721 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1360: u = 3235 + 1360*16384 = 22285475, B = 12836433682, arrivals 132/132. -/
theorem cell13_arrivals :
    iter 132 12836433682 = 1 ∧ iter 132 115527903137 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12836433682 ↔ P 115527903137 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 103, value 911. -/
theorem cell13_meet : iter 103 12836433682 = iter 103 115527903137 := by
  decide +kernel
/-- Cell 14 at j = 1360: u = 11427 + 1360*32768 = 44575907, B = 25675722514, arrivals 103/252. -/
theorem cell14_arrivals :
    iter 103 25675722514 = 1 ∧ iter 252 231081502625 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25675722514 ↔ P 231081502625 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 25675722514 ≠ iter k 231081502625 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1360: u = 27811 + 1360*131072 = 178285731, B = 102692581138, arrivals 154/154. -/
theorem cell16_arrivals :
    iter 154 102692581138 = 1 ∧ iter 154 924233230241 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 102692581138 ↔ P 924233230241 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 58, value 24452075. -/
theorem cell16_meet : iter 58 102692581138 = iter 58 924233230241 := by
  decide +kernel
/-- Cell 17 at j = 1360: u = 224419 + 1360*262144 = 356740259, B = 205482389266, arrivals 106/209. -/
theorem cell17_arrivals :
    iter 106 205482389266 = 1 ∧ iter 209 1849341503393 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 205482389266 ↔ P 1849341503393 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 205482389266 ≠ iter k 1849341503393 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1360: u = 93347 + 1360*524288 = 713125027, B = 410760015634, arrivals 137/210. -/
theorem cell18_arrivals :
    iter 137 410760015634 = 1 ∧ iter 210 3696840140705 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 410760015634 ↔ P 3696840140705 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 410760015634 ≠ iter k 3696840140705 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1360: u = 409824419 + 1360*452984832 = 616469195939, B = 355086256860946, arrivals 223/223. -/
theorem cell28_arrivals :
    iter 223 355086256860946 = 1 ∧ iter 223 3195776311748513 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 355086256860946 ↔ P 3195776311748513 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 51, value 133608919844. -/
theorem cell28_meet : iter 51 355086256860946 = iter 51 3195776311748513 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 1360: [2, 4, 9, 10, 12, 14, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 6270994 ≠ iter k 56438945 ∧
    iter k 25078546 ≠ iter k 225706913 ∧
    iter k 802549522 ≠ iter k 7222945697 ∧
    iter k 1604415250 ≠ iter k 14439737249 ∧
    iter k 6421507858 ≠ iter k 57793570721 ∧
    iter k 25675722514 ≠ iter k 231081502625 ∧
    iter k 205482389266 ≠ iter k 1849341503393 ∧
    iter k 410760015634 ≠ iter k 3696840140705 :=
  ⟨cell2_never_meet k, cell4_never_meet k, cell9_never_meet k, cell10_never_meet k, cell12_never_meet k, cell14_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1360
