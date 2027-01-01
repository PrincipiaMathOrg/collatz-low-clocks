set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 983.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 983, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 983 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 983.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ983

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










/-- Cell 0 at j = 983: u = 0 + 983*2 = 1966, B = 1132498, arrivals 117/117. -/
theorem cell0_arrivals :
    iter 117 1132498 = 1 ∧ iter 117 10192481 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1132498 ↔ P 10192481 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 37, value 9578. -/
theorem cell0_meet : iter 37 1132498 = iter 37 10192481 := by
  decide +kernel
/-- Cell 1 at j = 983: u = 1 + 983*4 = 3933, B = 2265490, arrivals 61/99. -/
theorem cell1_arrivals :
    iter 61 2265490 = 1 ∧ iter 99 20389409 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2265490 ↔ P 20389409 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 98, value 2. -/
theorem cell1_meet : iter 98 2265490 = iter 98 20389409 := by
  decide +kernel
/-- Cell 2 at j = 983: u = 7 + 983*8 = 7871, B = 4533778, arrivals 127/127. -/
theorem cell2_arrivals :
    iter 127 4533778 = 1 ∧ iter 127 40804001 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4533778 ↔ P 40804001 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 39, value 86267. -/
theorem cell2_meet : iter 39 4533778 = iter 39 40804001 := by
  decide +kernel
/-- Cell 3 at j = 983: u = 11 + 983*16 = 15739, B = 9065746, arrivals 166/101. -/
theorem cell3_arrivals :
    iter 166 9065746 = 1 ∧ iter 101 81591713 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9065746 ↔ P 81591713 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 9065746 ≠ iter k 81591713 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 983: u = 19 + 983*32 = 31475, B = 18129682, arrivals 64/205. -/
theorem cell4_arrivals :
    iter 64 18129682 = 1 ∧ iter 205 163167137 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18129682 ↔ P 163167137 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 18129682 ≠ iter k 163167137 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 983: u = 3 + 983*64 = 62915, B = 36239122, arrivals 168/141. -/
theorem cell5_arrivals :
    iter 168 36239122 = 1 ∧ iter 141 326152097 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36239122 ↔ P 326152097 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 36239122 ≠ iter k 326152097 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 983: u = 99 + 983*128 = 125923, B = 72531730, arrivals 169/142. -/
theorem cell6_arrivals :
    iter 169 72531730 = 1 ∧ iter 142 652785569 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 72531730 ↔ P 652785569 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 72531730 ≠ iter k 652785569 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 983: u = 35 + 983*256 = 251683, B = 144969490, arrivals 208/170. -/
theorem cell7_arrivals :
    iter 208 144969490 = 1 ∧ iter 170 1304725409 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 144969490 ↔ P 1304725409 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 207, value 2. -/
theorem cell7_meet : iter 207 144969490 = iter 207 1304725409 := by
  decide +kernel
/-- Cell 8 at j = 983: u = 419 + 983*512 = 503715, B = 290139922, arrivals 144/152. -/
theorem cell8_arrivals :
    iter 144 290139922 = 1 ∧ iter 152 2611259297 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 290139922 ↔ P 2611259297 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 151, value 2. -/
theorem cell8_meet : iter 151 290139922 = iter 151 2611259297 := by
  decide +kernel
/-- Cell 9 at j = 983: u = 675 + 983*1024 = 1007267, B = 580185874, arrivals 145/145. -/
theorem cell9_arrivals :
    iter 145 580185874 = 1 ∧ iter 145 5221672865 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 580185874 ↔ P 5221672865 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 51, value 24257. -/
theorem cell9_meet : iter 51 580185874 = iter 51 5221672865 := by
  decide +kernel
/-- Cell 10 at j = 983: u = 163 + 983*2048 = 2013347, B = 1159687954, arrivals 70/146. -/
theorem cell10_arrivals :
    iter 70 1159687954 = 1 ∧ iter 146 10437191585 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1159687954 ↔ P 10437191585 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 145, value 2. -/
theorem cell10_meet : iter 145 1159687954 = iter 145 10437191585 := by
  decide +kernel
/-- Cell 11 at j = 983: u = 1187 + 983*4096 = 4027555, B = 2319871762, arrivals 147/182. -/
theorem cell11_arrivals :
    iter 147 2319871762 = 1 ∧ iter 182 20878845857 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2319871762 ↔ P 20878845857 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 2319871762 ≠ iter k 20878845857 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 983: u = 7331 + 983*8192 = 8060067, B = 4642598674, arrivals 137/156. -/
theorem cell12_arrivals :
    iter 137 4642598674 = 1 ∧ iter 156 41783388065 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4642598674 ↔ P 41783388065 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 4642598674 ≠ iter k 41783388065 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 983: u = 3235 + 983*16384 = 16108707, B = 9278615314, arrivals 187/176. -/
theorem cell13_arrivals :
    iter 187 9278615314 = 1 ∧ iter 176 83507537825 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9278615314 ↔ P 83507537825 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 9278615314 ≠ iter k 83507537825 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 983: u = 11427 + 983*32768 = 32222371, B = 18560085778, arrivals 150/158. -/
theorem cell14_arrivals :
    iter 150 18560085778 = 1 ∧ iter 158 167040772001 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18560085778 ↔ P 167040772001 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 157, value 2. -/
theorem cell14_meet : iter 157 18560085778 = iter 157 167040772001 := by
  decide +kernel
/-- Cell 16 at j = 983: u = 27811 + 983*131072 = 128871587, B = 74230034194, arrivals 114/141. -/
theorem cell16_arrivals :
    iter 114 74230034194 = 1 ∧ iter 141 668070307745 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 74230034194 ↔ P 668070307745 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 74230034194 ≠ iter k 668070307745 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 983: u = 224419 + 983*262144 = 257911971, B = 148557295378, arrivals 126/161. -/
theorem cell17_arrivals :
    iter 126 148557295378 = 1 ∧ iter 161 1337015658401 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 148557295378 ↔ P 1337015658401 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 148557295378 ≠ iter k 1337015658401 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 983: u = 93347 + 983*524288 = 515468451, B = 296909827858, arrivals 154/189. -/
theorem cell18_arrivals :
    iter 154 296909827858 = 1 ∧ iter 189 2672188450721 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 296909827858 ↔ P 2672188450721 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 296909827858 ≠ iter k 2672188450721 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 983: u = 409824419 + 983*452984832 = 445693914275, B = 256719694622482, arrivals 186/194. -/
theorem cell28_arrivals :
    iter 186 256719694622482 = 1 ∧ iter 194 2310477251602337 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 256719694622482 ↔ P 2310477251602337 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 193, value 2. -/
theorem cell28_meet : iter 193 256719694622482 = iter 193 2310477251602337 := by
  decide +kernel
/-- The 10 opposite-parity cells at j = 983: [3, 4, 5, 6, 11, 12, 13, 16, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 9065746 ≠ iter k 81591713 ∧
    iter k 18129682 ≠ iter k 163167137 ∧
    iter k 36239122 ≠ iter k 326152097 ∧
    iter k 72531730 ≠ iter k 652785569 ∧
    iter k 2319871762 ≠ iter k 20878845857 ∧
    iter k 4642598674 ≠ iter k 41783388065 ∧
    iter k 9278615314 ≠ iter k 83507537825 ∧
    iter k 74230034194 ≠ iter k 668070307745 ∧
    iter k 148557295378 ≠ iter k 1337015658401 ∧
    iter k 296909827858 ≠ iter k 2672188450721 :=
  ⟨cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell6_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k, cell16_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ983
