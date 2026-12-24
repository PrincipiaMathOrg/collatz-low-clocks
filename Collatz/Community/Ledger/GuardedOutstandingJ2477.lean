set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2477.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2477, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2477 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2477.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2477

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










/-- Cell 0 at j = 2477: u = 0 + 2477*2 = 4954, B = 2853586, arrivals 69/101. -/
theorem cell0_arrivals :
    iter 69 2853586 = 1 ∧ iter 101 25682273 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2853586 ↔ P 25682273 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 100, value 2. -/
theorem cell0_meet : iter 100 2853586 = iter 100 25682273 := by
  decide +kernel
/-- Cell 1 at j = 2477: u = 1 + 2477*4 = 9909, B = 5707666, arrivals 102/102. -/
theorem cell1_arrivals :
    iter 102 5707666 = 1 ∧ iter 102 51368993 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5707666 ↔ P 51368993 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 80, value 173. -/
theorem cell1_meet : iter 80 5707666 = iter 80 51368993 := by
  decide +kernel
/-- Cell 2 at j = 2477: u = 7 + 2477*8 = 19823, B = 11418130, arrivals 244/133. -/
theorem cell2_arrivals :
    iter 244 11418130 = 1 ∧ iter 133 102763169 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11418130 ↔ P 102763169 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 11418130 ≠ iter k 102763169 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2477: u = 11 + 2477*16 = 39643, B = 22834450, arrivals 245/245. -/
theorem cell3_arrivals :
    iter 245 22834450 = 1 ∧ iter 245 205510049 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22834450 ↔ P 205510049 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 26, value 4882358. -/
theorem cell3_meet : iter 26 22834450 = iter 26 205510049 := by
  decide +kernel
/-- Cell 4 at j = 2477: u = 19 + 2477*32 = 79283, B = 45667090, arrivals 162/200. -/
theorem cell4_arrivals :
    iter 162 45667090 = 1 ∧ iter 200 411003809 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 45667090 ↔ P 411003809 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 199, value 2. -/
theorem cell4_meet : iter 199 45667090 = iter 199 411003809 := by
  decide +kernel
/-- Cell 5 at j = 2477: u = 3 + 2477*64 = 158531, B = 91313938, arrivals 79/174. -/
theorem cell5_arrivals :
    iter 79 91313938 = 1 ∧ iter 174 821825441 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 91313938 ↔ P 821825441 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 91313938 ≠ iter k 821825441 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2477: u = 99 + 2477*128 = 317155, B = 182681362, arrivals 164/126. -/
theorem cell6_arrivals :
    iter 164 182681362 = 1 ∧ iter 126 1644132257 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 182681362 ↔ P 1644132257 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 163, value 2. -/
theorem cell6_meet : iter 163 182681362 = iter 163 1644132257 := by
  decide +kernel
/-- Cell 7 at j = 2477: u = 35 + 2477*256 = 634147, B = 365268754, arrivals 146/76. -/
theorem cell7_arrivals :
    iter 146 365268754 = 1 ∧ iter 76 3287418785 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 365268754 ↔ P 3287418785 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 145, value 2. -/
theorem cell7_meet : iter 145 365268754 = iter 145 3287418785 := by
  decide +kernel
/-- Cell 8 at j = 2477: u = 419 + 2477*512 = 1268643, B = 730738450, arrivals 174/166. -/
theorem cell8_arrivals :
    iter 174 730738450 = 1 ∧ iter 166 6576646049 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 730738450 ↔ P 6576646049 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 173, value 2. -/
theorem cell8_meet : iter 173 730738450 = iter 173 6576646049 := by
  decide +kernel
/-- Cell 9 at j = 2477: u = 675 + 2477*1024 = 2537123, B = 1461382930, arrivals 205/167. -/
theorem cell9_arrivals :
    iter 205 1461382930 = 1 ∧ iter 167 13152446369 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1461382930 ↔ P 13152446369 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 204, value 2. -/
theorem cell9_meet : iter 204 1461382930 = iter 204 13152446369 := by
  decide +kernel
/-- Cell 10 at j = 2477: u = 163 + 2477*2048 = 5073059, B = 2922082066, arrivals 130/206. -/
theorem cell10_arrivals :
    iter 130 2922082066 = 1 ∧ iter 206 26298738593 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2922082066 ↔ P 26298738593 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 205, value 2. -/
theorem cell10_meet : iter 205 2922082066 = iter 205 26298738593 := by
  decide +kernel
/-- Cell 11 at j = 2477: u = 1187 + 2477*4096 = 10146979, B = 5844659986, arrivals 112/253. -/
theorem cell11_arrivals :
    iter 112 5844659986 = 1 ∧ iter 253 52601939873 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5844659986 ↔ P 52601939873 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 5844659986 ≠ iter k 52601939873 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2477: u = 7331 + 2477*8192 = 20298915, B = 11692175122, arrivals 143/254. -/
theorem cell12_arrivals :
    iter 143 11692175122 = 1 ∧ iter 254 105229576097 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11692175122 ↔ P 105229576097 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 11692175122 ≠ iter k 105229576097 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2477: u = 3235 + 2477*16384 = 40586403, B = 23377768210, arrivals 144/144. -/
theorem cell13_arrivals :
    iter 144 23377768210 = 1 ∧ iter 144 210399913889 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23377768210 ↔ P 210399913889 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 61, value 695810. -/
theorem cell13_meet : iter 61 23377768210 = iter 61 210399913889 := by
  decide +kernel
/-- Cell 14 at j = 2477: u = 11427 + 2477*32768 = 81177763, B = 46758391570, arrivals 183/183. -/
theorem cell14_arrivals :
    iter 183 46758391570 = 1 ∧ iter 183 420825524129 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 46758391570 ↔ P 420825524129 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 104, value 134057. -/
theorem cell14_meet : iter 104 46758391570 = iter 104 420825524129 := by
  decide +kernel
/-- Cell 16 at j = 2477: u = 27811 + 2477*131072 = 324693155, B = 187023257362, arrivals 212/239. -/
theorem cell16_arrivals :
    iter 212 187023257362 = 1 ∧ iter 239 1683209316257 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 187023257362 ↔ P 1683209316257 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 187023257362 ≠ iter k 1683209316257 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2477: u = 224419 + 2477*262144 = 649555107, B = 374143741714, arrivals 316/156. -/
theorem cell17_arrivals :
    iter 316 374143741714 = 1 ∧ iter 156 3367293675425 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 374143741714 ↔ P 3367293675425 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 315, value 2. -/
theorem cell17_meet : iter 315 374143741714 = iter 315 3367293675425 := by
  decide +kernel
/-- Cell 18 at j = 2477: u = 93347 + 2477*524288 = 1298754723, B = 748082720530, arrivals 87/241. -/
theorem cell18_arrivals :
    iter 87 748082720530 = 1 ∧ iter 241 6732744484769 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 748082720530 ↔ P 6732744484769 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 240, value 2. -/
theorem cell18_meet : iter 240 748082720530 = iter 240 6732744484769 := by
  decide +kernel
/-- Cell 28 at j = 2477: u = 409824419 + 2477*452984832 = 1122453253283, B = 646533073891090, arrivals 265/265. -/
theorem cell28_arrivals :
    iter 265 646533073891090 = 1 ∧ iter 265 5818797665019809 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 646533073891090 ↔ P 5818797665019809 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 74, value 1712438498. -/
theorem cell28_meet : iter 74 646533073891090 = iter 74 5818797665019809 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 2477: [2, 5, 11, 12, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 11418130 ≠ iter k 102763169 ∧
    iter k 91313938 ≠ iter k 821825441 ∧
    iter k 5844659986 ≠ iter k 52601939873 ∧
    iter k 11692175122 ≠ iter k 105229576097 ∧
    iter k 187023257362 ≠ iter k 1683209316257 :=
  ⟨cell2_never_meet k, cell5_never_meet k, cell11_never_meet k, cell12_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ2477
