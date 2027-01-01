set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 695.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 695, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 695 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 695.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ695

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










/-- Cell 0 at j = 695: u = 0 + 695*2 = 1390, B = 800722, arrivals 96/99. -/
theorem cell0_arrivals :
    iter 96 800722 = 1 ∧ iter 99 7206497 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 800722 ↔ P 7206497 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 800722 ≠ iter k 7206497 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 695: u = 1 + 695*4 = 2781, B = 1601938, arrivals 65/154. -/
theorem cell1_arrivals :
    iter 65 1601938 = 1 ∧ iter 154 14417441 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1601938 ↔ P 14417441 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 1601938 ≠ iter k 14417441 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 695: u = 7 + 695*8 = 5567, B = 3206674, arrivals 98/55. -/
theorem cell2_arrivals :
    iter 98 3206674 = 1 ∧ iter 55 28860065 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3206674 ↔ P 28860065 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 3206674 ≠ iter k 28860065 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 695: u = 11 + 695*16 = 11131, B = 6411538, arrivals 67/99. -/
theorem cell3_arrivals :
    iter 67 6411538 = 1 ∧ iter 99 57703841 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6411538 ↔ P 57703841 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 98, value 2. -/
theorem cell3_meet : iter 98 6411538 = iter 98 57703841 := by
  decide +kernel
/-- Cell 4 at j = 695: u = 19 + 695*32 = 22259, B = 12821266, arrivals 122/122. -/
theorem cell4_arrivals :
    iter 122 12821266 = 1 ∧ iter 122 115391393 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12821266 ↔ P 115391393 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 73, value 16505. -/
theorem cell4_meet : iter 73 12821266 = iter 73 115391393 := by
  decide +kernel
/-- Cell 5 at j = 695: u = 3 + 695*64 = 44483, B = 25622290, arrivals 104/158. -/
theorem cell5_arrivals :
    iter 104 25622290 = 1 ∧ iter 158 230600609 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25622290 ↔ P 230600609 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 157, value 2. -/
theorem cell5_meet : iter 157 25622290 = iter 157 230600609 := by
  decide +kernel
/-- Cell 6 at j = 695: u = 99 + 695*128 = 89059, B = 51298066, arrivals 124/159. -/
theorem cell6_arrivals :
    iter 124 51298066 = 1 ∧ iter 159 461682593 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 51298066 ↔ P 461682593 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 51298066 ≠ iter k 461682593 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 695: u = 35 + 695*256 = 177955, B = 102502162, arrivals 141/106. -/
theorem cell7_arrivals :
    iter 141 102502162 = 1 ∧ iter 106 922519457 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 102502162 ↔ P 922519457 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 102502162 ≠ iter k 922519457 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 695: u = 419 + 695*512 = 356259, B = 205205266, arrivals 188/188. -/
theorem cell8_arrivals :
    iter 188 205205266 = 1 ∧ iter 188 1846847393 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 205205266 ↔ P 1846847393 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 25, value 9750233. -/
theorem cell8_meet : iter 25 205205266 = iter 25 1846847393 := by
  decide +kernel
/-- Cell 9 at j = 695: u = 675 + 695*1024 = 712355, B = 410316562, arrivals 143/105. -/
theorem cell9_arrivals :
    iter 143 410316562 = 1 ∧ iter 105 3692849057 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 410316562 ↔ P 3692849057 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 142, value 2. -/
theorem cell9_meet : iter 142 410316562 = iter 142 3692849057 := by
  decide +kernel
/-- Cell 10 at j = 695: u = 163 + 695*2048 = 1423523, B = 819949330, arrivals 158/182. -/
theorem cell10_arrivals :
    iter 158 819949330 = 1 ∧ iter 182 7379543969 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 819949330 ↔ P 7379543969 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 181, value 2. -/
theorem cell10_meet : iter 181 819949330 = iter 181 7379543969 := by
  decide +kernel
/-- Cell 11 at j = 695: u = 1187 + 695*4096 = 2847907, B = 1640394514, arrivals 183/164. -/
theorem cell11_arrivals :
    iter 183 1640394514 = 1 ∧ iter 164 14763550625 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1640394514 ↔ P 14763550625 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 1640394514 ≠ iter k 14763550625 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 695: u = 7331 + 695*8192 = 5700771, B = 3283644178, arrivals 108/92. -/
theorem cell12_arrivals :
    iter 108 3283644178 = 1 ∧ iter 92 29552797601 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3283644178 ↔ P 29552797601 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 107, value 2. -/
theorem cell12_meet : iter 107 3283644178 = iter 107 29552797601 := by
  decide +kernel
/-- Cell 13 at j = 695: u = 3235 + 695*16384 = 11390115, B = 6560706322, arrivals 166/177. -/
theorem cell13_arrivals :
    iter 166 6560706322 = 1 ∧ iter 177 59046356897 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6560706322 ↔ P 59046356897 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 6560706322 ≠ iter k 59046356897 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 695: u = 11427 + 695*32768 = 22785187, B = 13124267794, arrivals 148/251. -/
theorem cell14_arrivals :
    iter 148 13124267794 = 1 ∧ iter 251 118118410145 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13124267794 ↔ P 118118410145 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 13124267794 ≠ iter k 118118410145 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 695: u = 27811 + 695*131072 = 91122851, B = 52486762258, arrivals 180/180. -/
theorem cell16_arrivals :
    iter 180 52486762258 = 1 ∧ iter 180 472380860321 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 52486762258 ↔ P 472380860321 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 34, value 131513402. -/
theorem cell16_meet : iter 34 52486762258 = iter 34 472380860321 := by
  decide +kernel
/-- Cell 17 at j = 695: u = 224419 + 695*262144 = 182414499, B = 105070751506, arrivals 208/197. -/
theorem cell17_arrivals :
    iter 208 105070751506 = 1 ∧ iter 197 945636763553 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 105070751506 ↔ P 945636763553 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 105070751506 ≠ iter k 945636763553 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 695: u = 93347 + 695*524288 = 364473507, B = 209936740114, arrivals 114/114. -/
theorem cell18_arrivals :
    iter 114 209936740114 = 1 ∧ iter 114 1889430661025 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 209936740114 ↔ P 1889430661025 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 64, value 2343188. -/
theorem cell18_meet : iter 64 209936740114 = iter 64 1889430661025 := by
  decide +kernel
/-- Cell 28 at j = 695: u = 409824419 + 695*452984832 = 315234282659, B = 181574946811666, arrivals 260/141. -/
theorem cell28_arrivals :
    iter 260 181574946811666 = 1 ∧ iter 141 1634174521304993 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 181574946811666 ↔ P 1634174521304993 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 181574946811666 ≠ iter k 1634174521304993 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 10 opposite-parity cells at j = 695: [0, 1, 2, 6, 7, 11, 13, 14, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 800722 ≠ iter k 7206497 ∧
    iter k 1601938 ≠ iter k 14417441 ∧
    iter k 3206674 ≠ iter k 28860065 ∧
    iter k 51298066 ≠ iter k 461682593 ∧
    iter k 102502162 ≠ iter k 922519457 ∧
    iter k 1640394514 ≠ iter k 14763550625 ∧
    iter k 6560706322 ≠ iter k 59046356897 ∧
    iter k 13124267794 ≠ iter k 118118410145 ∧
    iter k 105070751506 ≠ iter k 945636763553 ∧
    iter k 181574946811666 ≠ iter k 1634174521304993 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell6_never_meet k, cell7_never_meet k, cell11_never_meet k, cell13_never_meet k, cell14_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ695
