set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3945.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3945, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3945 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3945.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3945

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










/-- Cell 0 at j = 3945: u = 0 + 3945*2 = 7890, B = 4544722, arrivals 146/165. -/
theorem cell0_arrivals :
    iter 146 4544722 = 1 ∧ iter 165 40902497 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4544722 ↔ P 40902497 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4544722 ≠ iter k 40902497 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3945: u = 1 + 3945*4 = 15781, B = 9089938, arrivals 147/147. -/
theorem cell1_arrivals :
    iter 147 9089938 = 1 ∧ iter 147 81809441 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9089938 ↔ P 81809441 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 51, value 3422. -/
theorem cell1_meet : iter 51 9089938 = iter 51 81809441 := by
  decide +kernel
/-- Cell 2 at j = 3945: u = 7 + 3945*8 = 31567, B = 18182674, arrivals 148/94. -/
theorem cell2_arrivals :
    iter 148 18182674 = 1 ∧ iter 94 163644065 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18182674 ↔ P 163644065 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 147, value 2. -/
theorem cell2_meet : iter 147 18182674 = iter 147 163644065 := by
  decide +kernel
/-- Cell 3 at j = 3945: u = 11 + 3945*16 = 63131, B = 36363538, arrivals 168/168. -/
theorem cell3_arrivals :
    iter 168 36363538 = 1 ∧ iter 168 327271841 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36363538 ↔ P 327271841 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 88, value 3125. -/
theorem cell3_meet : iter 88 36363538 = iter 88 327271841 := by
  decide +kernel
/-- Cell 4 at j = 3945: u = 19 + 3945*32 = 126259, B = 72725266, arrivals 150/150. -/
theorem cell4_arrivals :
    iter 150 72725266 = 1 ∧ iter 150 654527393 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 72725266 ↔ P 654527393 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 54, value 3422. -/
theorem cell4_meet : iter 54 72725266 = iter 54 654527393 := by
  decide +kernel
/-- Cell 5 at j = 3945: u = 3 + 3945*64 = 252483, B = 145430290, arrivals 170/151. -/
theorem cell5_arrivals :
    iter 170 145430290 = 1 ∧ iter 151 1308872609 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 145430290 ↔ P 1308872609 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 145430290 ≠ iter k 1308872609 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3945: u = 99 + 3945*128 = 505059, B = 290914066, arrivals 228/228. -/
theorem cell6_arrivals :
    iter 228 290914066 = 1 ∧ iter 228 2618226593 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 290914066 ↔ P 2618226593 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 23, value 165871739. -/
theorem cell6_meet : iter 23 290914066 = iter 23 2618226593 := by
  decide +kernel
/-- Cell 7 at j = 3945: u = 35 + 3945*256 = 1009955, B = 581734162, arrivals 172/172. -/
theorem cell7_arrivals :
    iter 172 581734162 = 1 ∧ iter 172 5235607457 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 581734162 ↔ P 5235607457 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 87358655. -/
theorem cell7_meet : iter 17 581734162 = iter 17 5235607457 := by
  decide +kernel
/-- Cell 8 at j = 3945: u = 419 + 3945*512 = 2020259, B = 1163669266, arrivals 192/192. -/
theorem cell8_arrivals :
    iter 192 1163669266 = 1 ∧ iter 192 10473023393 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1163669266 ↔ P 10473023393 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 65530307. -/
theorem cell8_meet : iter 20 1163669266 = iter 20 10473023393 := by
  decide +kernel
/-- Cell 9 at j = 3945: u = 675 + 3945*1024 = 4040355, B = 2327244562, arrivals 98/98. -/
theorem cell9_arrivals :
    iter 98 2327244562 = 1 ∧ iter 98 20945201057 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2327244562 ↔ P 20945201057 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 21, value 65527661. -/
theorem cell9_meet : iter 21 2327244562 = iter 21 20945201057 := by
  decide +kernel
/-- Cell 10 at j = 3945: u = 163 + 3945*2048 = 8079523, B = 4653805330, arrivals 99/183. -/
theorem cell10_arrivals :
    iter 99 4653805330 = 1 ∧ iter 183 41884247969 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4653805330 ↔ P 41884247969 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 182, value 2. -/
theorem cell10_meet : iter 182 4653805330 = iter 182 41884247969 := by
  decide +kernel
/-- Cell 11 at j = 3945: u = 1187 + 3945*4096 = 16159907, B = 9308106514, arrivals 157/176. -/
theorem cell11_arrivals :
    iter 157 9308106514 = 1 ∧ iter 176 83772958625 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9308106514 ↔ P 83772958625 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 9308106514 ≠ iter k 83772958625 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3945: u = 7331 + 3945*8192 = 32324771, B = 18619068178, arrivals 196/131. -/
theorem cell12_arrivals :
    iter 196 18619068178 = 1 ∧ iter 131 167571613601 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18619068178 ↔ P 167571613601 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 18619068178 ≠ iter k 167571613601 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3945: u = 3235 + 3945*16384 = 64638115, B = 37231554322, arrivals 186/186. -/
theorem cell13_arrivals :
    iter 186 37231554322 = 1 ∧ iter 186 335083988897 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37231554322 ↔ P 335083988897 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 44, value 22137968. -/
theorem cell13_meet : iter 44 37231554322 = iter 44 335083988897 := by
  decide +kernel
/-- Cell 14 at j = 3945: u = 11427 + 3945*32768 = 129281187, B = 74465963794, arrivals 187/187. -/
theorem cell14_arrivals :
    iter 187 74465963794 = 1 ∧ iter 187 670193674145 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 74465963794 ↔ P 670193674145 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 150, value 7715. -/
theorem cell14_meet : iter 150 74465963794 = iter 150 670193674145 := by
  decide +kernel
/-- Cell 16 at j = 3945: u = 27811 + 3945*131072 = 517106851, B = 297853546258, arrivals 105/181. -/
theorem cell16_arrivals :
    iter 105 297853546258 = 1 ∧ iter 181 2680681916321 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 297853546258 ↔ P 2680681916321 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 180, value 2. -/
theorem cell16_meet : iter 180 297853546258 = iter 180 2680681916321 := by
  decide +kernel
/-- Cell 17 at j = 3945: u = 224419 + 3945*262144 = 1034382499, B = 595804319506, arrivals 109/201. -/
theorem cell17_arrivals :
    iter 109 595804319506 = 1 ∧ iter 201 5362238875553 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 595804319506 ↔ P 5362238875553 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 200, value 2. -/
theorem cell17_meet : iter 200 595804319506 = iter 200 5362238875553 := by
  decide +kernel
/-- Cell 18 at j = 3945: u = 93347 + 3945*524288 = 2068409507, B = 1191403876114, arrivals 183/259. -/
theorem cell18_arrivals :
    iter 183 1191403876114 = 1 ∧ iter 259 10722634885025 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1191403876114 ↔ P 10722634885025 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 258, value 2. -/
theorem cell18_meet : iter 258 1191403876114 = iter 258 10722634885025 := by
  decide +kernel
/-- Cell 28 at j = 3945: u = 409824419 + 3945*452984832 = 1787434986659, B = 1029562552315666, arrivals 142/280. -/
theorem cell28_arrivals :
    iter 142 1029562552315666 = 1 ∧ iter 280 9266062970840993 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1029562552315666 ↔ P 9266062970840993 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 279, value 2. -/
theorem cell28_meet : iter 279 1029562552315666 = iter 279 9266062970840993 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 3945: [0, 5, 11, 12]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4544722 ≠ iter k 40902497 ∧
    iter k 145430290 ≠ iter k 1308872609 ∧
    iter k 9308106514 ≠ iter k 83772958625 ∧
    iter k 18619068178 ≠ iter k 167571613601 :=
  ⟨cell0_never_meet k, cell5_never_meet k, cell11_never_meet k, cell12_never_meet k⟩

end GuardedOutstandingJ3945
