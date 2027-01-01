set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3695.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3695, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3695 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3695.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3695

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










/-- Cell 0 at j = 3695: u = 0 + 3695*2 = 7390, B = 4256722, arrivals 100/195. -/
theorem cell0_arrivals :
    iter 100 4256722 = 1 ∧ iter 195 38310497 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4256722 ↔ P 38310497 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4256722 ≠ iter k 38310497 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3695: u = 1 + 3695*4 = 14781, B = 8513938, arrivals 131/196. -/
theorem cell1_arrivals :
    iter 131 8513938 = 1 ∧ iter 196 76625441 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8513938 ↔ P 76625441 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 8513938 ≠ iter k 76625441 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3695: u = 7 + 3695*8 = 29567, B = 17030674, arrivals 151/151. -/
theorem cell2_arrivals :
    iter 151 17030674 = 1 ∧ iter 151 153276065 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17030674 ↔ P 153276065 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 69, value 4331. -/
theorem cell2_meet : iter 69 17030674 = iter 69 153276065 := by
  decide +kernel
/-- Cell 3 at j = 3695: u = 11 + 3695*16 = 59131, B = 34059538, arrivals 179/103. -/
theorem cell3_arrivals :
    iter 179 34059538 = 1 ∧ iter 103 306535841 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34059538 ↔ P 306535841 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 178, value 2. -/
theorem cell3_meet : iter 178 34059538 = iter 178 306535841 := by
  decide +kernel
/-- Cell 4 at j = 3695: u = 19 + 3695*32 = 118259, B = 68117266, arrivals 180/199. -/
theorem cell4_arrivals :
    iter 180 68117266 = 1 ∧ iter 199 613055393 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 68117266 ↔ P 613055393 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 68117266 ≠ iter k 613055393 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3695: u = 3 + 3695*64 = 236483, B = 136214290, arrivals 135/135. -/
theorem cell5_arrivals :
    iter 135 136214290 = 1 ∧ iter 135 1225928609 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 136214290 ↔ P 1225928609 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 40, value 11663039. -/
theorem cell5_meet : iter 40 136214290 = iter 40 1225928609 := by
  decide +kernel
/-- Cell 6 at j = 3695: u = 99 + 3695*128 = 473059, B = 272482066, arrivals 258/79. -/
theorem cell6_arrivals :
    iter 258 272482066 = 1 ∧ iter 79 2452338593 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 272482066 ↔ P 2452338593 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 272482066 ≠ iter k 2452338593 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3695: u = 35 + 3695*256 = 945955, B = 544870162, arrivals 202/202. -/
theorem cell7_arrivals :
    iter 202 544870162 = 1 ∧ iter 202 4903831457 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 544870162 ↔ P 4903831457 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 122734217. -/
theorem cell7_meet : iter 18 544870162 = iter 18 4903831457 := by
  decide +kernel
/-- Cell 8 at j = 3695: u = 419 + 3695*512 = 1892259, B = 1089941266, arrivals 108/184. -/
theorem cell8_arrivals :
    iter 108 1089941266 = 1 ∧ iter 184 9809471393 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1089941266 ↔ P 9809471393 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 183, value 2. -/
theorem cell8_meet : iter 183 1089941266 = iter 183 9809471393 := by
  decide +kernel
/-- Cell 9 at j = 3695: u = 675 + 3695*1024 = 3784355, B = 2179788562, arrivals 139/161. -/
theorem cell9_arrivals :
    iter 139 2179788562 = 1 ∧ iter 161 19618097057 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2179788562 ↔ P 19618097057 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 160, value 2. -/
theorem cell9_meet : iter 160 2179788562 = iter 160 19618097057 := by
  decide +kernel
/-- Cell 10 at j = 3695: u = 163 + 3695*2048 = 7567523, B = 4358893330, arrivals 167/205. -/
theorem cell10_arrivals :
    iter 167 4358893330 = 1 ∧ iter 205 39230039969 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4358893330 ↔ P 39230039969 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 204, value 2. -/
theorem cell10_meet : iter 204 4358893330 = iter 204 39230039969 := by
  decide +kernel
/-- Cell 11 at j = 3695: u = 1187 + 3695*4096 = 15135907, B = 8718282514, arrivals 163/187. -/
theorem cell11_arrivals :
    iter 163 8718282514 = 1 ∧ iter 187 78464542625 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8718282514 ↔ P 78464542625 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 186, value 2. -/
theorem cell11_meet : iter 186 8718282514 = iter 186 78464542625 := by
  decide +kernel
/-- Cell 12 at j = 3695: u = 7331 + 3695*8192 = 30276771, B = 17439420178, arrivals 142/115. -/
theorem cell12_arrivals :
    iter 142 17439420178 = 1 ∧ iter 115 156954781601 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17439420178 ↔ P 156954781601 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 17439420178 ≠ iter k 156954781601 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3695: u = 3235 + 3695*16384 = 60542115, B = 34872258322, arrivals 116/208. -/
theorem cell13_arrivals :
    iter 116 34872258322 = 1 ∧ iter 208 313850324897 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34872258322 ↔ P 313850324897 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 207, value 2. -/
theorem cell13_meet : iter 207 34872258322 = iter 207 313850324897 := by
  decide +kernel
/-- Cell 14 at j = 3695: u = 11427 + 3695*32768 = 121089187, B = 69747371794, arrivals 117/209. -/
theorem cell14_arrivals :
    iter 117 69747371794 = 1 ∧ iter 209 627726346145 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 69747371794 ↔ P 627726346145 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 208, value 2. -/
theorem cell14_meet : iter 208 69747371794 = iter 208 627726346145 := by
  decide +kernel
/-- Cell 16 at j = 3695: u = 27811 + 3695*131072 = 484338851, B = 278979178258, arrivals 192/192. -/
theorem cell16_arrivals :
    iter 192 278979178258 = 1 ∧ iter 192 2510812604321 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 278979178258 ↔ P 2510812604321 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 49, value 139962638. -/
theorem cell16_meet : iter 49 278979178258 = iter 49 2510812604321 := by
  decide +kernel
/-- Cell 17 at j = 3695: u = 224419 + 3695*262144 = 968846499, B = 558055583506, arrivals 169/166. -/
theorem cell17_arrivals :
    iter 169 558055583506 = 1 ∧ iter 166 5022500251553 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 558055583506 ↔ P 5022500251553 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 558055583506 ≠ iter k 5022500251553 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3695: u = 93347 + 3695*524288 = 1937337507, B = 1115906404114, arrivals 194/118. -/
theorem cell18_arrivals :
    iter 194 1115906404114 = 1 ∧ iter 118 10043157637025 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1115906404114 ↔ P 10043157637025 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 193, value 2. -/
theorem cell18_meet : iter 193 1115906404114 = iter 193 10043157637025 := by
  decide +kernel
/-- Cell 28 at j = 3695: u = 409824419 + 3695*452984832 = 1674188778659, B = 964332736507666, arrivals 245/245. -/
theorem cell28_arrivals :
    iter 245 964332736507666 = 1 ∧ iter 245 8678994628568993 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 964332736507666 ↔ P 8678994628568993 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 59, value 114808370471. -/
theorem cell28_meet : iter 59 964332736507666 = iter 59 8678994628568993 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 3695: [0, 1, 4, 6, 12, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4256722 ≠ iter k 38310497 ∧
    iter k 8513938 ≠ iter k 76625441 ∧
    iter k 68117266 ≠ iter k 613055393 ∧
    iter k 272482066 ≠ iter k 2452338593 ∧
    iter k 17439420178 ≠ iter k 156954781601 ∧
    iter k 558055583506 ≠ iter k 5022500251553 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell4_never_meet k, cell6_never_meet k, cell12_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ3695
