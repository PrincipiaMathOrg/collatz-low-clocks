set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1473.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1473, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1473 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1473.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1473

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










/-- Cell 0 at j = 1473: u = 0 + 1473*2 = 2946, B = 1696978, arrivals 108/170. -/
theorem cell0_arrivals :
    iter 108 1696978 = 1 ∧ iter 170 15272801 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1696978 ↔ P 15272801 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 169, value 2. -/
theorem cell0_meet : iter 169 1696978 = iter 169 15272801 := by
  decide +kernel
/-- Cell 1 at j = 1473: u = 1 + 1473*4 = 5893, B = 3394450, arrivals 90/87. -/
theorem cell1_arrivals :
    iter 90 3394450 = 1 ∧ iter 87 30550049 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3394450 ↔ P 30550049 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 3394450 ≠ iter k 30550049 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1473: u = 7 + 1473*8 = 11791, B = 6791698, arrivals 145/118. -/
theorem cell2_arrivals :
    iter 145 6791698 = 1 ∧ iter 118 61125281 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6791698 ↔ P 61125281 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 6791698 ≠ iter k 61125281 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1473: u = 11 + 1473*16 = 23579, B = 13581586, arrivals 108/92. -/
theorem cell3_arrivals :
    iter 108 13581586 = 1 ∧ iter 92 122234273 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13581586 ↔ P 122234273 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 107, value 2. -/
theorem cell3_meet : iter 107 13581586 = iter 107 122234273 := by
  decide +kernel
/-- Cell 4 at j = 1473: u = 19 + 1473*32 = 47155, B = 27161362, arrivals 101/112. -/
theorem cell4_arrivals :
    iter 101 27161362 = 1 ∧ iter 112 244452257 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27161362 ↔ P 244452257 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 27161362 ≠ iter k 244452257 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1473: u = 3 + 1473*64 = 94275, B = 54302482, arrivals 167/113. -/
theorem cell5_arrivals :
    iter 167 54302482 = 1 ∧ iter 113 488722337 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 54302482 ↔ P 488722337 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 166, value 2. -/
theorem cell5_meet : iter 166 54302482 = iter 166 488722337 := by
  decide +kernel
/-- Cell 6 at j = 1473: u = 99 + 1473*128 = 188643, B = 108658450, arrivals 168/103. -/
theorem cell6_arrivals :
    iter 168 108658450 = 1 ∧ iter 103 977926049 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 108658450 ↔ P 977926049 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 108658450 ≠ iter k 977926049 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1473: u = 35 + 1473*256 = 377123, B = 217222930, arrivals 80/80. -/
theorem cell7_arrivals :
    iter 80 217222930 = 1 ∧ iter 80 1955006369 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 217222930 ↔ P 1955006369 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 32620232. -/
theorem cell7_meet : iter 17 217222930 = iter 17 1955006369 := by
  decide +kernel
/-- Cell 8 at j = 1473: u = 419 + 1473*512 = 754595, B = 434646802, arrivals 170/189. -/
theorem cell8_arrivals :
    iter 170 434646802 = 1 ∧ iter 189 3911821217 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 434646802 ↔ P 3911821217 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 434646802 ≠ iter k 3911821217 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1473: u = 675 + 1473*1024 = 1509027, B = 869199634, arrivals 152/152. -/
theorem cell9_arrivals :
    iter 152 869199634 = 1 ∧ iter 152 7822796705 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 869199634 ↔ P 7822796705 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 25, value 123898835. -/
theorem cell9_meet : iter 25 869199634 = iter 25 7822796705 := by
  decide +kernel
/-- Cell 10 at j = 1473: u = 163 + 1473*2048 = 3016867, B = 1737715474, arrivals 83/153. -/
theorem cell10_arrivals :
    iter 83 1737715474 = 1 ∧ iter 153 15639439265 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1737715474 ↔ P 15639439265 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 152, value 2. -/
theorem cell10_meet : iter 152 1737715474 = iter 152 15639439265 := by
  decide +kernel
/-- Cell 11 at j = 1473: u = 1187 + 1473*4096 = 6034595, B = 3475926802, arrivals 116/211. -/
theorem cell11_arrivals :
    iter 116 3475926802 = 1 ∧ iter 211 31283341217 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3475926802 ↔ P 31283341217 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 3475926802 ≠ iter k 31283341217 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1473: u = 7331 + 1473*8192 = 12074147, B = 6954708754, arrivals 155/220. -/
theorem cell12_arrivals :
    iter 155 6954708754 = 1 ∧ iter 220 62592378785 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6954708754 ↔ P 62592378785 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 6954708754 ≠ iter k 62592378785 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1473: u = 3235 + 1473*16384 = 24136867, B = 13902835474, arrivals 118/183. -/
theorem cell13_arrivals :
    iter 118 13902835474 = 1 ∧ iter 183 125125519265 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13902835474 ↔ P 125125519265 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 13902835474 ≠ iter k 125125519265 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1473: u = 11427 + 1473*32768 = 48278691, B = 27808526098, arrivals 195/195. -/
theorem cell14_arrivals :
    iter 195 27808526098 = 1 ∧ iter 195 250276734881 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27808526098 ↔ P 250276734881 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 67, value 1047539. -/
theorem cell14_meet : iter 67 27808526098 = iter 67 250276734881 := by
  decide +kernel
/-- Cell 16 at j = 1473: u = 27811 + 1473*131072 = 193096867, B = 111223795474, arrivals 113/113. -/
theorem cell16_arrivals :
    iter 113 111223795474 = 1 ∧ iter 113 1001014159265 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 111223795474 ↔ P 1001014159265 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 37, value 104507921. -/
theorem cell16_meet : iter 37 111223795474 = iter 37 1001014159265 := by
  decide +kernel
/-- Cell 17 at j = 1473: u = 224419 + 1473*262144 = 386362531, B = 222544817938, arrivals 125/160. -/
theorem cell17_arrivals :
    iter 125 222544817938 = 1 ∧ iter 160 2002903361441 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 222544817938 ↔ P 2002903361441 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 222544817938 ≠ iter k 2002903361441 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1473: u = 93347 + 1473*524288 = 772369571, B = 444884872978, arrivals 115/310. -/
theorem cell18_arrivals :
    iter 115 444884872978 = 1 ∧ iter 310 4003963856801 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 444884872978 ↔ P 4003963856801 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 444884872978 ≠ iter k 4003963856801 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1473: u = 409824419 + 1473*452984832 = 667656481955, B = 384570133606162, arrivals 131/245. -/
theorem cell28_arrivals :
    iter 131 384570133606162 = 1 ∧ iter 245 3461131202455457 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 384570133606162 ↔ P 3461131202455457 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 244, value 2. -/
theorem cell28_meet : iter 244 384570133606162 = iter 244 3461131202455457 := by
  decide +kernel
/-- The 10 opposite-parity cells at j = 1473: [1, 2, 4, 6, 8, 11, 12, 13, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3394450 ≠ iter k 30550049 ∧
    iter k 6791698 ≠ iter k 61125281 ∧
    iter k 27161362 ≠ iter k 244452257 ∧
    iter k 108658450 ≠ iter k 977926049 ∧
    iter k 434646802 ≠ iter k 3911821217 ∧
    iter k 3475926802 ≠ iter k 31283341217 ∧
    iter k 6954708754 ≠ iter k 62592378785 ∧
    iter k 13902835474 ≠ iter k 125125519265 ∧
    iter k 222544817938 ≠ iter k 2002903361441 ∧
    iter k 444884872978 ≠ iter k 4003963856801 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell4_never_meet k, cell6_never_meet k, cell8_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1473
