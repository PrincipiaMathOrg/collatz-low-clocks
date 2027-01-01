set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3690.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3690, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3690 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3690.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3690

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










/-- Cell 0 at j = 3690: u = 0 + 3690*2 = 7380, B = 4250962, arrivals 138/149. -/
theorem cell0_arrivals :
    iter 138 4250962 = 1 ∧ iter 149 38258657 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4250962 ↔ P 38258657 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4250962 ≠ iter k 38258657 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3690: u = 1 + 3690*4 = 14761, B = 8502418, arrivals 104/131. -/
theorem cell1_arrivals :
    iter 104 8502418 = 1 ∧ iter 131 76521761 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8502418 ↔ P 76521761 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 8502418 ≠ iter k 76521761 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3690: u = 7 + 3690*8 = 29527, B = 17007634, arrivals 113/243. -/
theorem cell2_arrivals :
    iter 113 17007634 = 1 ∧ iter 243 153068705 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17007634 ↔ P 153068705 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 242, value 2. -/
theorem cell2_meet : iter 242 17007634 = iter 242 153068705 := by
  decide +kernel
/-- Cell 3 at j = 3690: u = 11 + 3690*16 = 59051, B = 34013458, arrivals 95/141. -/
theorem cell3_arrivals :
    iter 95 34013458 = 1 ∧ iter 141 306121121 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34013458 ↔ P 306121121 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 140, value 2. -/
theorem cell3_meet : iter 140 34013458 = iter 140 306121121 := by
  decide +kernel
/-- Cell 4 at j = 3690: u = 19 + 3690*32 = 118099, B = 68025106, arrivals 96/134. -/
theorem cell4_arrivals :
    iter 96 68025106 = 1 ∧ iter 134 612225953 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 68025106 ↔ P 612225953 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 133, value 2. -/
theorem cell4_meet : iter 133 68025106 = iter 133 612225953 := by
  decide +kernel
/-- Cell 5 at j = 3690: u = 3 + 3690*64 = 236163, B = 136029970, arrivals 143/154. -/
theorem cell5_arrivals :
    iter 143 136029970 = 1 ∧ iter 154 1224269729 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 136029970 ↔ P 1224269729 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 136029970 ≠ iter k 1224269729 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3690: u = 99 + 3690*128 = 472419, B = 272113426, arrivals 109/109. -/
theorem cell6_arrivals :
    iter 109 272113426 = 1 ∧ iter 109 2449020833 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 272113426 ↔ P 2449020833 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 26, value 174546110. -/
theorem cell6_meet : iter 26 272113426 = iter 26 2449020833 := by
  decide +kernel
/-- Cell 7 at j = 3690: u = 35 + 3690*256 = 944675, B = 544132882, arrivals 194/107. -/
theorem cell7_arrivals :
    iter 194 544132882 = 1 ∧ iter 107 4897195937 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 544132882 ↔ P 4897195937 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 544132882 ≠ iter k 4897195937 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 3690: u = 419 + 3690*512 = 1889699, B = 1088466706, arrivals 176/176. -/
theorem cell8_arrivals :
    iter 176 1088466706 = 1 ∧ iter 176 9796200353 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1088466706 ↔ P 9796200353 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 21, value 275829239. -/
theorem cell8_meet : iter 21 1088466706 = iter 21 9796200353 := by
  decide +kernel
/-- Cell 9 at j = 3690: u = 675 + 3690*1024 = 3779235, B = 2176839442, arrivals 177/166. -/
theorem cell9_arrivals :
    iter 177 2176839442 = 1 ∧ iter 166 19591554977 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2176839442 ↔ P 19591554977 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2176839442 ≠ iter k 19591554977 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3690: u = 163 + 3690*2048 = 7557283, B = 4352995090, arrivals 148/178. -/
theorem cell10_arrivals :
    iter 148 4352995090 = 1 ∧ iter 178 39176955809 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4352995090 ↔ P 39176955809 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 177, value 2. -/
theorem cell10_meet : iter 177 4352995090 = iter 177 39176955809 := by
  decide +kernel
/-- Cell 11 at j = 3690: u = 1187 + 3690*4096 = 15115427, B = 8706486034, arrivals 114/160. -/
theorem cell11_arrivals :
    iter 114 8706486034 = 1 ∧ iter 160 78358374305 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8706486034 ↔ P 78358374305 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 159, value 2. -/
theorem cell11_meet : iter 159 8706486034 = iter 159 78358374305 := by
  decide +kernel
/-- Cell 12 at j = 3690: u = 7331 + 3690*8192 = 30235811, B = 17415827218, arrivals 169/150. -/
theorem cell12_arrivals :
    iter 169 17415827218 = 1 ∧ iter 150 156742444961 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17415827218 ↔ P 156742444961 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 17415827218 ≠ iter k 156742444961 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3690: u = 3235 + 3690*16384 = 60460195, B = 34825072402, arrivals 143/273. -/
theorem cell13_arrivals :
    iter 143 34825072402 = 1 ∧ iter 273 313425651617 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34825072402 ↔ P 313425651617 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 272, value 2. -/
theorem cell13_meet : iter 272 34825072402 = iter 272 313425651617 := by
  decide +kernel
/-- Cell 14 at j = 3690: u = 11427 + 3690*32768 = 120925347, B = 69652999954, arrivals 201/166. -/
theorem cell14_arrivals :
    iter 201 69652999954 = 1 ∧ iter 166 626876999585 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 69652999954 ↔ P 626876999585 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 69652999954 ≠ iter k 626876999585 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3690: u = 27811 + 3690*131072 = 483683491, B = 278601690898, arrivals 173/146. -/
theorem cell16_arrivals :
    iter 173 278601690898 = 1 ∧ iter 146 2507415218081 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 278601690898 ↔ P 2507415218081 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 278601690898 ≠ iter k 2507415218081 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3690: u = 224419 + 3690*262144 = 967535779, B = 557300608786, arrivals 90/185. -/
theorem cell17_arrivals :
    iter 90 557300608786 = 1 ∧ iter 185 5015705479073 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 557300608786 ↔ P 5015705479073 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 557300608786 ≠ iter k 5015705479073 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3690: u = 93347 + 3690*524288 = 1934716067, B = 1114396454674, arrivals 167/167. -/
theorem cell18_arrivals :
    iter 167 1114396454674 = 1 ∧ iter 167 10029568092065 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1114396454674 ↔ P 10029568092065 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 54, value 157243457. -/
theorem cell18_meet : iter 54 1114396454674 = iter 54 10029568092065 := by
  decide +kernel
/-- Cell 28 at j = 3690: u = 409824419 + 3690*452984832 = 1671923854499, B = 963028140191506, arrivals 175/256. -/
theorem cell28_arrivals :
    iter 175 963028140191506 = 1 ∧ iter 256 8667253261723553 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 963028140191506 ↔ P 8667253261723553 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 963028140191506 ≠ iter k 8667253261723553 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 10 opposite-parity cells at j = 3690: [0, 1, 5, 7, 9, 12, 14, 16, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4250962 ≠ iter k 38258657 ∧
    iter k 8502418 ≠ iter k 76521761 ∧
    iter k 136029970 ≠ iter k 1224269729 ∧
    iter k 544132882 ≠ iter k 4897195937 ∧
    iter k 2176839442 ≠ iter k 19591554977 ∧
    iter k 17415827218 ≠ iter k 156742444961 ∧
    iter k 69652999954 ≠ iter k 626876999585 ∧
    iter k 278601690898 ≠ iter k 2507415218081 ∧
    iter k 557300608786 ≠ iter k 5015705479073 ∧
    iter k 963028140191506 ≠ iter k 8667253261723553 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell5_never_meet k, cell7_never_meet k, cell9_never_meet k, cell12_never_meet k, cell14_never_meet k, cell16_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3690
