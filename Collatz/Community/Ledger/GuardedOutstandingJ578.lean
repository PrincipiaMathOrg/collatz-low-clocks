set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 578.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 578, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 578 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 578.  For the 12 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ578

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










/-- Cell 0 at j = 578: u = 0 + 578*2 = 1156, B = 665938, arrivals 56/186. -/
theorem cell0_arrivals :
    iter 56 665938 = 1 ∧ iter 186 5993441 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 665938 ↔ P 5993441 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 185, value 2. -/
theorem cell0_meet : iter 185 665938 = iter 185 5993441 := by
  decide +kernel
/-- Cell 1 at j = 578: u = 1 + 578*4 = 2313, B = 1332370, arrivals 95/122. -/
theorem cell1_arrivals :
    iter 95 1332370 = 1 ∧ iter 122 11991329 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1332370 ↔ P 11991329 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 1332370 ≠ iter k 11991329 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 578: u = 7 + 578*8 = 4631, B = 2667538, arrivals 207/169. -/
theorem cell2_arrivals :
    iter 207 2667538 = 1 ∧ iter 169 24007841 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2667538 ↔ P 24007841 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 206, value 2. -/
theorem cell2_meet : iter 206 2667538 = iter 206 24007841 := by
  decide +kernel
/-- Cell 3 at j = 578: u = 11 + 578*16 = 9259, B = 5333266, arrivals 170/81. -/
theorem cell3_arrivals :
    iter 170 5333266 = 1 ∧ iter 81 47999393 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5333266 ↔ P 47999393 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 5333266 ≠ iter k 47999393 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 578: u = 19 + 578*32 = 18515, B = 10664722, arrivals 171/152. -/
theorem cell4_arrivals :
    iter 171 10664722 = 1 ∧ iter 152 95982497 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10664722 ↔ P 95982497 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 10664722 ≠ iter k 95982497 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 578: u = 3 + 578*64 = 36995, B = 21309202, arrivals 167/145. -/
theorem cell5_arrivals :
    iter 167 21309202 = 1 ∧ iter 145 191782817 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21309202 ↔ P 191782817 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 166, value 2. -/
theorem cell5_meet : iter 166 21309202 = iter 166 191782817 := by
  decide +kernel
/-- Cell 6 at j = 578: u = 99 + 578*128 = 74083, B = 42671890, arrivals 173/184. -/
theorem cell6_arrivals :
    iter 173 42671890 = 1 ∧ iter 184 384047009 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 42671890 ↔ P 384047009 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 42671890 ≠ iter k 384047009 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 578: u = 35 + 578*256 = 148003, B = 85249810, arrivals 120/85. -/
theorem cell7_arrivals :
    iter 120 85249810 = 1 ∧ iter 85 767248289 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 85249810 ↔ P 767248289 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 85249810 ≠ iter k 767248289 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 578: u = 419 + 578*512 = 296355, B = 170700562, arrivals 137/102. -/
theorem cell8_arrivals :
    iter 137 170700562 = 1 ∧ iter 102 1536305057 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 170700562 ↔ P 1536305057 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 170700562 ≠ iter k 1536305057 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 578: u = 675 + 578*1024 = 592547, B = 341307154, arrivals 176/176. -/
theorem cell9_arrivals :
    iter 176 341307154 = 1 ∧ iter 176 3071764385 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 341307154 ↔ P 3071764385 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 31, value 6841568. -/
theorem cell9_meet : iter 31 341307154 = iter 31 3071764385 := by
  decide +kernel
/-- Cell 10 at j = 578: u = 163 + 578*2048 = 1183907, B = 681930514, arrivals 158/172. -/
theorem cell10_arrivals :
    iter 158 681930514 = 1 ∧ iter 172 6137374625 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 681930514 ↔ P 6137374625 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 171, value 2. -/
theorem cell10_meet : iter 171 681930514 = iter 171 6137374625 := by
  decide +kernel
/-- Cell 11 at j = 578: u = 1187 + 578*4096 = 2368675, B = 1364356882, arrivals 124/159. -/
theorem cell11_arrivals :
    iter 124 1364356882 = 1 ∧ iter 159 12279211937 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1364356882 ↔ P 12279211937 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 1364356882 ≠ iter k 12279211937 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 578: u = 7331 + 578*8192 = 4742307, B = 2731568914, arrivals 95/152. -/
theorem cell12_arrivals :
    iter 95 2731568914 = 1 ∧ iter 152 24584120225 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2731568914 ↔ P 24584120225 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 2731568914 ≠ iter k 24584120225 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 578: u = 3235 + 578*16384 = 9473187, B = 5456555794, arrivals 161/302. -/
theorem cell13_arrivals :
    iter 161 5456555794 = 1 ∧ iter 302 49109002145 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5456555794 ↔ P 49109002145 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 5456555794 ≠ iter k 49109002145 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 578: u = 11427 + 578*32768 = 18951331, B = 10915966738, arrivals 154/154. -/
theorem cell14_arrivals :
    iter 154 10915966738 = 1 ∧ iter 154 98243700641 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10915966738 ↔ P 98243700641 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 40, value 1282106. -/
theorem cell14_meet : iter 40 10915966738 = iter 40 98243700641 := by
  decide +kernel
/-- Cell 16 at j = 578: u = 27811 + 578*131072 = 75787427, B = 43653558034, arrivals 137/164. -/
theorem cell16_arrivals :
    iter 137 43653558034 = 1 ∧ iter 164 392882022305 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 43653558034 ↔ P 392882022305 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 43653558034 ≠ iter k 392882022305 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 578: u = 224419 + 578*262144 = 151743651, B = 87404343058, arrivals 157/130. -/
theorem cell17_arrivals :
    iter 157 87404343058 = 1 ∧ iter 130 786639087521 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 87404343058 ↔ P 786639087521 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 87404343058 ≠ iter k 786639087521 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 578: u = 93347 + 578*524288 = 303131811, B = 174603923218, arrivals 196/147. -/
theorem cell18_arrivals :
    iter 196 174603923218 = 1 ∧ iter 147 1571435308961 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 174603923218 ↔ P 1571435308961 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 174603923218 ≠ iter k 1571435308961 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 578: u = 409824419 + 578*452984832 = 262235057315, B = 151047393013522, arrivals 220/220. -/
theorem cell28_arrivals :
    iter 220 151047393013522 = 1 ∧ iter 220 1359426537121697 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 151047393013522 ↔ P 1359426537121697 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 126, value 493831856. -/
theorem cell28_meet : iter 126 151047393013522 = iter 126 1359426537121697 := by
  decide +kernel
/-- The 12 opposite-parity cells at j = 578: [1, 3, 4, 6, 7, 8, 11, 12, 13, 16, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1332370 ≠ iter k 11991329 ∧
    iter k 5333266 ≠ iter k 47999393 ∧
    iter k 10664722 ≠ iter k 95982497 ∧
    iter k 42671890 ≠ iter k 384047009 ∧
    iter k 85249810 ≠ iter k 767248289 ∧
    iter k 170700562 ≠ iter k 1536305057 ∧
    iter k 1364356882 ≠ iter k 12279211937 ∧
    iter k 2731568914 ≠ iter k 24584120225 ∧
    iter k 5456555794 ≠ iter k 49109002145 ∧
    iter k 43653558034 ≠ iter k 392882022305 ∧
    iter k 87404343058 ≠ iter k 786639087521 ∧
    iter k 174603923218 ≠ iter k 1571435308961 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell4_never_meet k, cell6_never_meet k, cell7_never_meet k, cell8_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k, cell16_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ578
