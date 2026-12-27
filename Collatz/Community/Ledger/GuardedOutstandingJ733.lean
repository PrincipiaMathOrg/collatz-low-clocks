set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 733.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 733, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 733 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 733.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ733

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










/-- Cell 0 at j = 733: u = 0 + 733*2 = 1466, B = 844498, arrivals 88/61. -/
theorem cell0_arrivals :
    iter 88 844498 = 1 ∧ iter 61 7600481 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 844498 ↔ P 7600481 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 844498 ≠ iter k 7600481 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 733: u = 1 + 733*4 = 2933, B = 1689490, arrivals 89/89. -/
theorem cell1_arrivals :
    iter 89 1689490 = 1 ∧ iter 89 15205409 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1689490 ↔ P 15205409 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 83, value 20. -/
theorem cell1_meet : iter 83 1689490 = iter 83 15205409 := by
  decide +kernel
/-- Cell 2 at j = 733: u = 7 + 733*8 = 5871, B = 3381778, arrivals 74/190. -/
theorem cell2_arrivals :
    iter 74 3381778 = 1 ∧ iter 190 30436001 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3381778 ↔ P 30436001 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 189, value 2. -/
theorem cell2_meet : iter 189 3381778 = iter 189 30436001 := by
  decide +kernel
/-- Cell 3 at j = 733: u = 11 + 733*16 = 11739, B = 6761746, arrivals 75/137. -/
theorem cell3_arrivals :
    iter 75 6761746 = 1 ∧ iter 137 60855713 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6761746 ↔ P 60855713 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 136, value 2. -/
theorem cell3_meet : iter 136 6761746 = iter 136 60855713 := by
  decide +kernel
/-- Cell 4 at j = 733: u = 19 + 733*32 = 23475, B = 13521682, arrivals 211/146. -/
theorem cell4_arrivals :
    iter 211 13521682 = 1 ∧ iter 146 121695137 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13521682 ↔ P 121695137 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 13521682 ≠ iter k 121695137 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 733: u = 3 + 733*64 = 46915, B = 27023122, arrivals 166/166. -/
theorem cell5_arrivals :
    iter 166 27023122 = 1 ∧ iter 166 243208097 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27023122 ↔ P 243208097 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 73, value 34787. -/
theorem cell5_meet : iter 73 27023122 = iter 73 243208097 := by
  decide +kernel
/-- Cell 6 at j = 733: u = 99 + 733*128 = 93923, B = 54099730, arrivals 148/148. -/
theorem cell6_arrivals :
    iter 148 54099730 = 1 ∧ iter 148 486897569 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 54099730 ↔ P 486897569 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 29, value 4337759. -/
theorem cell6_meet : iter 29 54099730 = iter 29 486897569 := by
  decide +kernel
/-- Cell 7 at j = 733: u = 35 + 733*256 = 187683, B = 108105490, arrivals 168/168. -/
theorem cell7_arrivals :
    iter 168 108105490 = 1 ∧ iter 168 972949409 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 108105490 ↔ P 972949409 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 29, value 963110. -/
theorem cell7_meet : iter 29 108105490 = iter 29 972949409 := by
  decide +kernel
/-- Cell 8 at j = 733: u = 419 + 733*512 = 375715, B = 216411922, arrivals 142/142. -/
theorem cell8_arrivals :
    iter 142 216411922 = 1 ∧ iter 142 1947707297 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 216411922 ↔ P 1947707297 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 39, value 457526. -/
theorem cell8_meet : iter 39 216411922 = iter 39 1947707297 := by
  decide +kernel
/-- Cell 9 at j = 733: u = 675 + 733*1024 = 751267, B = 432729874, arrivals 197/132. -/
theorem cell9_arrivals :
    iter 197 432729874 = 1 ∧ iter 132 3894568865 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 432729874 ↔ P 3894568865 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 432729874 ≠ iter k 3894568865 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 733: u = 163 + 733*2048 = 1501347, B = 864775954, arrivals 71/190. -/
theorem cell10_arrivals :
    iter 71 864775954 = 1 ∧ iter 190 7782983585 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 864775954 ↔ P 7782983585 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 864775954 ≠ iter k 7782983585 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 733: u = 1187 + 733*4096 = 3003555, B = 1730047762, arrivals 210/134. -/
theorem cell11_arrivals :
    iter 210 1730047762 = 1 ∧ iter 134 15570429857 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1730047762 ↔ P 15570429857 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 209, value 2. -/
theorem cell11_meet : iter 209 1730047762 = iter 209 15570429857 := by
  decide +kernel
/-- Cell 12 at j = 733: u = 7331 + 733*8192 = 6012067, B = 3462950674, arrivals 89/173. -/
theorem cell12_arrivals :
    iter 89 3462950674 = 1 ∧ iter 173 31166556065 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3462950674 ↔ P 31166556065 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 172, value 2. -/
theorem cell12_meet : iter 172 3462950674 = iter 172 31166556065 := by
  decide +kernel
/-- Cell 13 at j = 733: u = 3235 + 733*16384 = 12012707, B = 6919319314, arrivals 85/117. -/
theorem cell13_arrivals :
    iter 85 6919319314 = 1 ∧ iter 117 62273873825 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6919319314 ↔ P 62273873825 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 116, value 2. -/
theorem cell13_meet : iter 116 6919319314 = iter 116 62273873825 := by
  decide +kernel
/-- Cell 14 at j = 733: u = 11427 + 733*32768 = 24030371, B = 13841493778, arrivals 175/137. -/
theorem cell14_arrivals :
    iter 175 13841493778 = 1 ∧ iter 137 124573444001 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13841493778 ↔ P 124573444001 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 174, value 2. -/
theorem cell14_meet : iter 174 13841493778 = iter 174 124573444001 := by
  decide +kernel
/-- Cell 16 at j = 733: u = 27811 + 733*131072 = 96103587, B = 55355666194, arrivals 139/139. -/
theorem cell16_arrivals :
    iter 139 55355666194 = 1 ∧ iter 139 498200995745 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 55355666194 ↔ P 498200995745 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 63, value 45767. -/
theorem cell16_meet : iter 63 55355666194 = iter 63 498200995745 := by
  decide +kernel
/-- Cell 17 at j = 733: u = 224419 + 733*262144 = 192375971, B = 110808559378, arrivals 89/262. -/
theorem cell17_arrivals :
    iter 89 110808559378 = 1 ∧ iter 262 997277034401 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 110808559378 ↔ P 997277034401 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 110808559378 ≠ iter k 997277034401 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 733: u = 93347 + 733*524288 = 384396451, B = 221412355858, arrivals 106/171. -/
theorem cell18_arrivals :
    iter 106 221412355858 = 1 ∧ iter 171 1992711202721 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 221412355858 ↔ P 1992711202721 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 221412355858 ≠ iter k 1992711202721 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 733: u = 409824419 + 733*452984832 = 332447706275, B = 191489878814482, arrivals 203/149. -/
theorem cell28_arrivals :
    iter 203 191489878814482 = 1 ∧ iter 149 1723408909330337 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 191489878814482 ↔ P 1723408909330337 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 202, value 2. -/
theorem cell28_meet : iter 202 191489878814482 = iter 202 1723408909330337 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 733: [0, 4, 9, 10, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 844498 ≠ iter k 7600481 ∧
    iter k 13521682 ≠ iter k 121695137 ∧
    iter k 432729874 ≠ iter k 3894568865 ∧
    iter k 864775954 ≠ iter k 7782983585 ∧
    iter k 110808559378 ≠ iter k 997277034401 ∧
    iter k 221412355858 ≠ iter k 1992711202721 :=
  ⟨cell0_never_meet k, cell4_never_meet k, cell9_never_meet k, cell10_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ733
