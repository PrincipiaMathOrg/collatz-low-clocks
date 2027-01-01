set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1690.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1690, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1690 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1690.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1690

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










/-- Cell 0 at j = 1690: u = 0 + 1690*2 = 3380, B = 1946962, arrivals 132/167. -/
theorem cell0_arrivals :
    iter 132 1946962 = 1 ∧ iter 167 17522657 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1946962 ↔ P 17522657 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1946962 ≠ iter k 17522657 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1690: u = 1 + 1690*4 = 6761, B = 3894418, arrivals 122/122. -/
theorem cell1_arrivals :
    iter 122 3894418 = 1 ∧ iter 122 35049761 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3894418 ↔ P 35049761 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 22, value 493445. -/
theorem cell1_meet : iter 22 3894418 = iter 22 35049761 := by
  decide +kernel
/-- Cell 2 at j = 1690: u = 7 + 1690*8 = 13527, B = 7791634, arrivals 66/107. -/
theorem cell2_arrivals :
    iter 66 7791634 = 1 ∧ iter 107 70124705 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7791634 ↔ P 70124705 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 7791634 ≠ iter k 70124705 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1690: u = 11 + 1690*16 = 27051, B = 15581458, arrivals 151/151. -/
theorem cell3_arrivals :
    iter 151 15581458 = 1 ∧ iter 151 140233121 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15581458 ↔ P 140233121 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 56, value 400691. -/
theorem cell3_meet : iter 56 15581458 = iter 56 140233121 := by
  decide +kernel
/-- Cell 4 at j = 1690: u = 19 + 1690*32 = 54099, B = 31161106, arrivals 136/79. -/
theorem cell4_arrivals :
    iter 136 31161106 = 1 ∧ iter 79 280449953 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31161106 ↔ P 280449953 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 31161106 ≠ iter k 280449953 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1690: u = 3 + 1690*64 = 108163, B = 62301970, arrivals 137/137. -/
theorem cell5_arrivals :
    iter 137 62301970 = 1 ∧ iter 137 560717729 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 62301970 ↔ P 560717729 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 108, value 911. -/
theorem cell5_meet : iter 108 62301970 = iter 108 560717729 := by
  decide +kernel
/-- Cell 6 at j = 1690: u = 99 + 1690*128 = 216419, B = 124657426, arrivals 146/154. -/
theorem cell6_arrivals :
    iter 146 124657426 = 1 ∧ iter 154 1121916833 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 124657426 ↔ P 1121916833 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 153, value 2. -/
theorem cell6_meet : iter 153 124657426 = iter 153 1121916833 := by
  decide +kernel
/-- Cell 7 at j = 1690: u = 35 + 1690*256 = 432675, B = 249220882, arrivals 139/109. -/
theorem cell7_arrivals :
    iter 139 249220882 = 1 ∧ iter 109 2242987937 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 249220882 ↔ P 2242987937 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 138, value 2. -/
theorem cell7_meet : iter 138 249220882 = iter 138 2242987937 := by
  decide +kernel
/-- Cell 8 at j = 1690: u = 419 + 1690*512 = 865699, B = 498642706, arrivals 124/140. -/
theorem cell8_arrivals :
    iter 124 498642706 = 1 ∧ iter 140 4487784353 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 498642706 ↔ P 4487784353 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 139, value 2. -/
theorem cell8_meet : iter 139 498642706 = iter 139 4487784353 := by
  decide +kernel
/-- Cell 9 at j = 1690: u = 675 + 1690*1024 = 1731235, B = 997191442, arrivals 141/241. -/
theorem cell9_arrivals :
    iter 141 997191442 = 1 ∧ iter 241 8974722977 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 997191442 ↔ P 8974722977 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 240, value 2. -/
theorem cell9_meet : iter 240 997191442 = iter 240 8974722977 := by
  decide +kernel
/-- Cell 10 at j = 1690: u = 163 + 1690*2048 = 3461283, B = 1993699090, arrivals 123/142. -/
theorem cell10_arrivals :
    iter 123 1993699090 = 1 ∧ iter 142 17943291809 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1993699090 ↔ P 17943291809 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1993699090 ≠ iter k 17943291809 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1690: u = 1187 + 1690*4096 = 6923427, B = 3987894034, arrivals 124/143. -/
theorem cell11_arrivals :
    iter 124 3987894034 = 1 ∧ iter 143 35891046305 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3987894034 ↔ P 35891046305 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 3987894034 ≠ iter k 35891046305 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1690: u = 7331 + 1690*8192 = 13851811, B = 7978643218, arrivals 114/182. -/
theorem cell12_arrivals :
    iter 114 7978643218 = 1 ∧ iter 182 71807788961 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7978643218 ↔ P 71807788961 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 181, value 2. -/
theorem cell12_meet : iter 181 7978643218 = iter 181 71807788961 := by
  decide +kernel
/-- Cell 13 at j = 1690: u = 3235 + 1690*16384 = 27692195, B = 15950704402, arrivals 145/191. -/
theorem cell13_arrivals :
    iter 145 15950704402 = 1 ∧ iter 191 143556339617 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15950704402 ↔ P 143556339617 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 190, value 2. -/
theorem cell13_meet : iter 190 15950704402 = iter 190 143556339617 := by
  decide +kernel
/-- Cell 14 at j = 1690: u = 11427 + 1690*32768 = 55389347, B = 31904263954, arrivals 257/165. -/
theorem cell14_arrivals :
    iter 257 31904263954 = 1 ∧ iter 165 287138375585 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31904263954 ↔ P 287138375585 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 256, value 2. -/
theorem cell14_meet : iter 256 31904263954 = iter 256 287138375585 := by
  decide +kernel
/-- Cell 16 at j = 1690: u = 27811 + 1690*131072 = 221539491, B = 127606746898, arrivals 137/148. -/
theorem cell16_arrivals :
    iter 137 127606746898 = 1 ∧ iter 148 1148460722081 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 127606746898 ↔ P 1148460722081 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 127606746898 ≠ iter k 1148460722081 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1690: u = 224419 + 1690*262144 = 443247779, B = 255310720786, arrivals 122/222. -/
theorem cell17_arrivals :
    iter 122 255310720786 = 1 ∧ iter 222 2297796487073 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 255310720786 ↔ P 2297796487073 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 221, value 2. -/
theorem cell17_meet : iter 221 255310720786 = iter 221 2297796487073 := by
  decide +kernel
/-- Cell 18 at j = 1690: u = 93347 + 1690*524288 = 886140067, B = 510416678674, arrivals 120/185. -/
theorem cell18_arrivals :
    iter 120 510416678674 = 1 ∧ iter 185 4593750108065 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 510416678674 ↔ P 4593750108065 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 510416678674 ≠ iter k 4593750108065 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1690: u = 409824419 + 1690*452984832 = 765954190499, B = 441189613727506, arrivals 255/174. -/
theorem cell28_arrivals :
    iter 255 441189613727506 = 1 ∧ iter 174 3970706523547553 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 441189613727506 ↔ P 3970706523547553 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 441189613727506 ≠ iter k 3970706523547553 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 1690: [0, 2, 4, 10, 11, 16, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1946962 ≠ iter k 17522657 ∧
    iter k 7791634 ≠ iter k 70124705 ∧
    iter k 31161106 ≠ iter k 280449953 ∧
    iter k 1993699090 ≠ iter k 17943291809 ∧
    iter k 3987894034 ≠ iter k 35891046305 ∧
    iter k 127606746898 ≠ iter k 1148460722081 ∧
    iter k 510416678674 ≠ iter k 4593750108065 ∧
    iter k 441189613727506 ≠ iter k 3970706523547553 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell4_never_meet k, cell10_never_meet k, cell11_never_meet k, cell16_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1690
