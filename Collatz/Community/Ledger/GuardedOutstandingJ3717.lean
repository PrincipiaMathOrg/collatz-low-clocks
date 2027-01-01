set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3717.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3717, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3717 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3717.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3717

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










/-- Cell 0 at j = 3717: u = 0 + 3717*2 = 7434, B = 4282066, arrivals 84/103. -/
theorem cell0_arrivals :
    iter 84 4282066 = 1 ∧ iter 103 38538593 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4282066 ↔ P 38538593 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4282066 ≠ iter k 38538593 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3717: u = 1 + 3717*4 = 14869, B = 8564626, arrivals 69/177. -/
theorem cell1_arrivals :
    iter 69 8564626 = 1 ∧ iter 177 77081633 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8564626 ↔ P 77081633 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 176, value 2. -/
theorem cell1_meet : iter 176 8564626 = iter 176 77081633 := by
  decide +kernel
/-- Cell 2 at j = 3717: u = 7 + 3717*8 = 29743, B = 17132050, arrivals 113/102. -/
theorem cell2_arrivals :
    iter 113 17132050 = 1 ∧ iter 102 154188449 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17132050 ↔ P 154188449 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 17132050 ≠ iter k 154188449 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3717: u = 11 + 3717*16 = 59483, B = 34262290, arrivals 71/106. -/
theorem cell3_arrivals :
    iter 71 34262290 = 1 ∧ iter 106 308360609 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34262290 ↔ P 308360609 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 34262290 ≠ iter k 308360609 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3717: u = 19 + 3717*32 = 118963, B = 68522770, arrivals 180/142. -/
theorem cell4_arrivals :
    iter 180 68522770 = 1 ∧ iter 142 616704929 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 68522770 ↔ P 616704929 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 179, value 2. -/
theorem cell4_meet : iter 179 68522770 = iter 179 616704929 := by
  decide +kernel
/-- Cell 5 at j = 3717: u = 3 + 3717*64 = 237891, B = 137025298, arrivals 246/162. -/
theorem cell5_arrivals :
    iter 246 137025298 = 1 ∧ iter 162 1233227681 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 137025298 ↔ P 1233227681 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 245, value 2. -/
theorem cell5_meet : iter 245 137025298 = iter 245 1233227681 := by
  decide +kernel
/-- Cell 6 at j = 3717: u = 99 + 3717*128 = 475875, B = 274104082, arrivals 74/144. -/
theorem cell6_arrivals :
    iter 74 274104082 = 1 ∧ iter 144 2466936737 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 274104082 ↔ P 2466936737 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 143, value 2. -/
theorem cell6_meet : iter 143 274104082 = iter 143 2466936737 := by
  decide +kernel
/-- Cell 7 at j = 3717: u = 35 + 3717*256 = 951587, B = 548114194, arrivals 107/191. -/
theorem cell7_arrivals :
    iter 107 548114194 = 1 ∧ iter 191 4933027745 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 548114194 ↔ P 4933027745 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 190, value 2. -/
theorem cell7_meet : iter 190 548114194 = iter 190 4933027745 := by
  decide +kernel
/-- Cell 8 at j = 3717: u = 419 + 3717*512 = 1903523, B = 1096429330, arrivals 241/146. -/
theorem cell8_arrivals :
    iter 241 1096429330 = 1 ∧ iter 146 9867863969 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1096429330 ↔ P 9867863969 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 1096429330 ≠ iter k 9867863969 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3717: u = 675 + 3717*1024 = 3806883, B = 2192764690, arrivals 77/174. -/
theorem cell9_arrivals :
    iter 77 2192764690 = 1 ∧ iter 174 19734882209 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2192764690 ↔ P 19734882209 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2192764690 ≠ iter k 19734882209 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3717: u = 163 + 3717*2048 = 7612579, B = 4384845586, arrivals 140/232. -/
theorem cell10_arrivals :
    iter 140 4384845586 = 1 ∧ iter 232 39463610273 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4384845586 ↔ P 39463610273 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 231, value 2. -/
theorem cell10_meet : iter 231 4384845586 = iter 231 39463610273 := by
  decide +kernel
/-- Cell 11 at j = 3717: u = 1187 + 3717*4096 = 15226019, B = 8770187026, arrivals 187/195. -/
theorem cell11_arrivals :
    iter 187 8770187026 = 1 ∧ iter 195 78931683233 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8770187026 ↔ P 78931683233 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 194, value 2. -/
theorem cell11_meet : iter 194 8770187026 = iter 194 78931683233 := by
  decide +kernel
/-- Cell 12 at j = 3717: u = 7331 + 3717*8192 = 30456995, B = 17543229202, arrivals 150/207. -/
theorem cell12_arrivals :
    iter 150 17543229202 = 1 ∧ iter 207 157889062817 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17543229202 ↔ P 157889062817 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 17543229202 ≠ iter k 157889062817 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3717: u = 3235 + 3717*16384 = 60902563, B = 35079876370, arrivals 178/208. -/
theorem cell13_arrivals :
    iter 178 35079876370 = 1 ∧ iter 208 315718887329 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35079876370 ↔ P 315718887329 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 207, value 2. -/
theorem cell13_meet : iter 207 35079876370 = iter 207 315718887329 := by
  decide +kernel
/-- Cell 14 at j = 3717: u = 11427 + 3717*32768 = 121810083, B = 70162607890, arrivals 152/152. -/
theorem cell14_arrivals :
    iter 152 70162607890 = 1 ∧ iter 152 631463471009 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 70162607890 ↔ P 631463471009 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 70, value 110126. -/
theorem cell14_meet : iter 70 70162607890 = iter 70 631463471009 := by
  decide +kernel
/-- Cell 16 at j = 3717: u = 27811 + 3717*131072 = 487222435, B = 280640122642, arrivals 154/184. -/
theorem cell16_arrivals :
    iter 154 280640122642 = 1 ∧ iter 184 2525761103777 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 280640122642 ↔ P 2525761103777 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 183, value 2. -/
theorem cell16_meet : iter 183 280640122642 = iter 183 2525761103777 := by
  decide +kernel
/-- Cell 17 at j = 3717: u = 224419 + 3717*262144 = 974613667, B = 561377472274, arrivals 212/185. -/
theorem cell17_arrivals :
    iter 212 561377472274 = 1 ∧ iter 185 5052397250465 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 561377472274 ↔ P 5052397250465 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 561377472274 ≠ iter k 5052397250465 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3717: u = 93347 + 3717*524288 = 1948871843, B = 1122550181650, arrivals 213/213. -/
theorem cell18_arrivals :
    iter 213 1122550181650 = 1 ∧ iter 213 10102951634849 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1122550181650 ↔ P 10102951634849 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 153, value 182. -/
theorem cell18_meet : iter 153 1122550181650 = iter 153 10102951634849 := by
  decide +kernel
/-- Cell 28 at j = 3717: u = 409824419 + 3717*452984832 = 1684154444963, B = 970072960298770, arrivals 188/188. -/
theorem cell28_arrivals :
    iter 188 970072960298770 = 1 ∧ iter 188 8730656642688929 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 970072960298770 ↔ P 8730656642688929 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 112, value 402374. -/
theorem cell28_meet : iter 112 970072960298770 = iter 112 8730656642688929 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 3717: [0, 2, 3, 8, 9, 12, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4282066 ≠ iter k 38538593 ∧
    iter k 17132050 ≠ iter k 154188449 ∧
    iter k 34262290 ≠ iter k 308360609 ∧
    iter k 1096429330 ≠ iter k 9867863969 ∧
    iter k 2192764690 ≠ iter k 19734882209 ∧
    iter k 17543229202 ≠ iter k 157889062817 ∧
    iter k 561377472274 ≠ iter k 5052397250465 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell3_never_meet k, cell8_never_meet k, cell9_never_meet k, cell12_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ3717
