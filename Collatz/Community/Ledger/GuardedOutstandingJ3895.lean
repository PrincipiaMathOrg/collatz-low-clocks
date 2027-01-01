set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3895.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3895, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3895 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3895.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3895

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










/-- Cell 0 at j = 3895: u = 0 + 3895*2 = 7790, B = 4487122, arrivals 100/146. -/
theorem cell0_arrivals :
    iter 100 4487122 = 1 ∧ iter 146 40384097 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4487122 ↔ P 40384097 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 145, value 2. -/
theorem cell0_meet : iter 145 4487122 = iter 145 40384097 := by
  decide +kernel
/-- Cell 1 at j = 3895: u = 1 + 3895*4 = 15581, B = 8974738, arrivals 139/139. -/
theorem cell1_arrivals :
    iter 139 8974738 = 1 ∧ iter 139 80772641 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8974738 ↔ P 80772641 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 66, value 6086. -/
theorem cell1_meet : iter 66 8974738 = iter 66 80772641 := by
  decide +kernel
/-- Cell 2 at j = 3895: u = 7 + 3895*8 = 31167, B = 17952274, arrivals 178/83. -/
theorem cell2_arrivals :
    iter 178 17952274 = 1 ∧ iter 83 161570465 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17952274 ↔ P 161570465 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 17952274 ≠ iter k 161570465 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3895: u = 11 + 3895*16 = 62331, B = 35902738, arrivals 187/187. -/
theorem cell3_arrivals :
    iter 187 35902738 = 1 ∧ iter 187 323124641 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35902738 ↔ P 323124641 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 121, value 47. -/
theorem cell3_meet : iter 121 35902738 = iter 121 323124641 := by
  decide +kernel
/-- Cell 4 at j = 3895: u = 19 + 3895*32 = 124659, B = 71803666, arrivals 207/150. -/
theorem cell4_arrivals :
    iter 207 71803666 = 1 ∧ iter 150 646232993 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 71803666 ↔ P 646232993 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 71803666 ≠ iter k 646232993 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3895: u = 3 + 3895*64 = 249283, B = 143587090, arrivals 165/105. -/
theorem cell5_arrivals :
    iter 165 143587090 = 1 ∧ iter 105 1292283809 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 143587090 ↔ P 1292283809 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 164, value 2. -/
theorem cell5_meet : iter 164 143587090 = iter 164 1292283809 := by
  decide +kernel
/-- Cell 6 at j = 3895: u = 99 + 3895*128 = 498659, B = 287227666, arrivals 228/117. -/
theorem cell6_arrivals :
    iter 228 287227666 = 1 ∧ iter 117 2585048993 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 287227666 ↔ P 2585048993 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 287227666 ≠ iter k 2585048993 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3895: u = 35 + 3895*256 = 997155, B = 574361362, arrivals 302/202. -/
theorem cell7_arrivals :
    iter 302 574361362 = 1 ∧ iter 202 5169252257 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 574361362 ↔ P 5169252257 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 301, value 2. -/
theorem cell7_meet : iter 301 574361362 = iter 301 5169252257 := by
  decide +kernel
/-- Cell 8 at j = 3895: u = 419 + 3895*512 = 1994659, B = 1148923666, arrivals 257/184. -/
theorem cell8_arrivals :
    iter 257 1148923666 = 1 ∧ iter 184 10340312993 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1148923666 ↔ P 10340312993 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 1148923666 ≠ iter k 10340312993 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3895: u = 675 + 3895*1024 = 3989155, B = 2297753362, arrivals 193/193. -/
theorem cell9_arrivals :
    iter 193 2297753362 = 1 ∧ iter 193 20679780257 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2297753362 ↔ P 20679780257 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 24, value 24261482. -/
theorem cell9_meet : iter 24 2297753362 = iter 24 20679780257 := by
  decide +kernel
/-- Cell 10 at j = 3895: u = 163 + 3895*2048 = 7977123, B = 4594822930, arrivals 167/148. -/
theorem cell10_arrivals :
    iter 167 4594822930 = 1 ∧ iter 148 41353406369 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4594822930 ↔ P 41353406369 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4594822930 ≠ iter k 41353406369 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3895: u = 1187 + 3895*4096 = 15955107, B = 9190141714, arrivals 157/111. -/
theorem cell11_arrivals :
    iter 157 9190141714 = 1 ∧ iter 111 82711275425 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9190141714 ↔ P 82711275425 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 156, value 2. -/
theorem cell11_meet : iter 156 9190141714 = iter 156 82711275425 := by
  decide +kernel
/-- Cell 12 at j = 3895: u = 7331 + 3895*8192 = 31915171, B = 18383138578, arrivals 188/188. -/
theorem cell12_arrivals :
    iter 188 18383138578 = 1 ∧ iter 188 165448247201 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18383138578 ↔ P 165448247201 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 182, value 20. -/
theorem cell12_meet : iter 182 18383138578 = iter 182 165448247201 := by
  decide +kernel
/-- Cell 13 at j = 3895: u = 3235 + 3895*16384 = 63818915, B = 36759695122, arrivals 151/216. -/
theorem cell13_arrivals :
    iter 151 36759695122 = 1 ∧ iter 216 330837256097 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36759695122 ↔ P 330837256097 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 36759695122 ≠ iter k 330837256097 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3895: u = 11427 + 3895*32768 = 127642787, B = 73522245394, arrivals 179/179. -/
theorem cell14_arrivals :
    iter 179 73522245394 = 1 ∧ iter 179 661700208545 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 73522245394 ↔ P 661700208545 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 98, value 686. -/
theorem cell14_meet : iter 98 73522245394 = iter 98 661700208545 := by
  decide +kernel
/-- Cell 16 at j = 3895: u = 27811 + 3895*131072 = 510553251, B = 294078672658, arrivals 154/154. -/
theorem cell16_arrivals :
    iter 154 294078672658 = 1 ∧ iter 154 2646708053921 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 294078672658 ↔ P 2646708053921 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 32, value 327492407. -/
theorem cell16_meet : iter 32 294078672658 = iter 32 2646708053921 := by
  decide +kernel
/-- Cell 17 at j = 3895: u = 224419 + 3895*262144 = 1021275299, B = 588254572306, arrivals 182/182. -/
theorem cell17_arrivals :
    iter 182 588254572306 = 1 ∧ iter 182 5294291150753 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 588254572306 ↔ P 5294291150753 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 41, value 103637774. -/
theorem cell17_meet : iter 41 588254572306 = iter 41 5294291150753 := by
  decide +kernel
/-- Cell 18 at j = 3895: u = 93347 + 3895*524288 = 2042195107, B = 1176304381714, arrivals 183/175. -/
theorem cell18_arrivals :
    iter 183 1176304381714 = 1 ∧ iter 175 10586739435425 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1176304381714 ↔ P 10586739435425 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 182, value 2. -/
theorem cell18_meet : iter 182 1176304381714 = iter 182 10586739435425 := by
  decide +kernel
/-- Cell 28 at j = 3895: u = 409824419 + 3895*452984832 = 1764785745059, B = 1016516589154066, arrivals 199/199. -/
theorem cell28_arrivals :
    iter 199 1016516589154066 = 1 ∧ iter 199 9148649302386593 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1016516589154066 ↔ P 9148649302386593 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 40, value 119392205321. -/
theorem cell28_meet : iter 40 1016516589154066 = iter 40 9148649302386593 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 3895: [2, 4, 6, 8, 10, 13]. -/
theorem never_meet_cells (k : Nat) :
    iter k 17952274 ≠ iter k 161570465 ∧
    iter k 71803666 ≠ iter k 646232993 ∧
    iter k 287227666 ≠ iter k 2585048993 ∧
    iter k 1148923666 ≠ iter k 10340312993 ∧
    iter k 4594822930 ≠ iter k 41353406369 ∧
    iter k 36759695122 ≠ iter k 330837256097 :=
  ⟨cell2_never_meet k, cell4_never_meet k, cell6_never_meet k, cell8_never_meet k, cell10_never_meet k, cell13_never_meet k⟩

end GuardedOutstandingJ3895
