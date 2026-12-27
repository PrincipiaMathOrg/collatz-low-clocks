set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3339.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3339, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3339 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3339.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3339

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










/-- Cell 0 at j = 3339: u = 0 + 3339*2 = 6678, B = 3846610, arrivals 68/103. -/
theorem cell0_arrivals :
    iter 68 3846610 = 1 ∧ iter 103 34619489 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3846610 ↔ P 34619489 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3846610 ≠ iter k 34619489 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3339: u = 1 + 3339*4 = 13357, B = 7693714, arrivals 161/161. -/
theorem cell1_arrivals :
    iter 161 7693714 = 1 ∧ iter 161 69243425 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7693714 ↔ P 69243425 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 56, value 65951. -/
theorem cell1_meet : iter 56 7693714 = iter 56 69243425 := by
  decide +kernel
/-- Cell 2 at j = 3339: u = 7 + 3339*8 = 26719, B = 15390226, arrivals 124/124. -/
theorem cell2_arrivals :
    iter 124 15390226 = 1 ∧ iter 124 138512033 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15390226 ↔ P 138512033 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 25, value 2193779. -/
theorem cell2_meet : iter 25 15390226 = iter 25 138512033 := by
  decide +kernel
/-- Cell 3 at j = 3339: u = 11 + 3339*16 = 53435, B = 30778642, arrivals 155/155. -/
theorem cell3_arrivals :
    iter 155 30778642 = 1 ∧ iter 155 277007777 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30778642 ↔ P 277007777 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 36, value 173522. -/
theorem cell3_meet : iter 36 30778642 = iter 36 277007777 := by
  decide +kernel
/-- Cell 4 at j = 3339: u = 19 + 3339*32 = 106867, B = 61555474, arrivals 91/172. -/
theorem cell4_arrivals :
    iter 91 61555474 = 1 ∧ iter 172 553999265 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 61555474 ↔ P 553999265 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 61555474 ≠ iter k 553999265 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3339: u = 3 + 3339*64 = 213699, B = 123090706, arrivals 127/89. -/
theorem cell5_arrivals :
    iter 127 123090706 = 1 ∧ iter 89 1107816353 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 123090706 ↔ P 1107816353 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 126, value 2. -/
theorem cell5_meet : iter 126 123090706 = iter 126 1107816353 := by
  decide +kernel
/-- Cell 6 at j = 3339: u = 99 + 3339*128 = 427491, B = 246234898, arrivals 128/166. -/
theorem cell6_arrivals :
    iter 128 246234898 = 1 ∧ iter 166 2216114081 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 246234898 ↔ P 2216114081 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 165, value 2. -/
theorem cell6_meet : iter 165 246234898 = iter 165 2216114081 := by
  decide +kernel
/-- Cell 7 at j = 3339: u = 35 + 3339*256 = 854819, B = 492375826, arrivals 159/143. -/
theorem cell7_arrivals :
    iter 159 492375826 = 1 ∧ iter 143 4431382433 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 492375826 ↔ P 4431382433 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 158, value 2. -/
theorem cell7_meet : iter 158 492375826 = iter 158 4431382433 := by
  decide +kernel
/-- Cell 8 at j = 3339: u = 419 + 3339*512 = 1709987, B = 984952594, arrivals 92/111. -/
theorem cell8_arrivals :
    iter 92 984952594 = 1 ∧ iter 111 8864573345 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 984952594 ↔ P 8864573345 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 984952594 ≠ iter k 8864573345 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3339: u = 675 + 3339*1024 = 3419811, B = 1969811218, arrivals 150/150. -/
theorem cell9_arrivals :
    iter 150 1969811218 = 1 ∧ iter 150 17728300961 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1969811218 ↔ P 17728300961 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 62, value 29315. -/
theorem cell9_meet : iter 62 1969811218 = iter 62 17728300961 := by
  decide +kernel
/-- Cell 10 at j = 3339: u = 163 + 3339*2048 = 6838435, B = 3938938642, arrivals 146/132. -/
theorem cell10_arrivals :
    iter 146 3938938642 = 1 ∧ iter 132 35450447777 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3938938642 ↔ P 35450447777 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 145, value 2. -/
theorem cell10_meet : iter 145 3938938642 = iter 145 35450447777 := by
  decide +kernel
/-- Cell 11 at j = 3339: u = 1187 + 3339*4096 = 13677731, B = 7878373138, arrivals 152/79. -/
theorem cell11_arrivals :
    iter 152 7878373138 = 1 ∧ iter 79 70905358241 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7878373138 ↔ P 70905358241 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 7878373138 ≠ iter k 70905358241 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3339: u = 7331 + 3339*8192 = 27360419, B = 15759601426, arrivals 172/172. -/
theorem cell12_arrivals :
    iter 172 15759601426 = 1 ∧ iter 172 141836412833 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15759601426 ↔ P 141836412833 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 41, value 24988520. -/
theorem cell12_meet : iter 41 15759601426 = iter 41 141836412833 := by
  decide +kernel
/-- Cell 13 at j = 3339: u = 3235 + 3339*16384 = 54709411, B = 31512620818, arrivals 173/149. -/
theorem cell13_arrivals :
    iter 173 31512620818 = 1 ∧ iter 149 283613587361 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31512620818 ↔ P 283613587361 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 172, value 2. -/
theorem cell13_meet : iter 172 31512620818 = iter 172 283613587361 := by
  decide +kernel
/-- Cell 14 at j = 3339: u = 11427 + 3339*32768 = 109423779, B = 63028096786, arrivals 150/174. -/
theorem cell14_arrivals :
    iter 150 63028096786 = 1 ∧ iter 174 567252871073 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 63028096786 ↔ P 567252871073 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 173, value 2. -/
theorem cell14_meet : iter 173 63028096786 = iter 173 567252871073 := by
  decide +kernel
/-- Cell 16 at j = 3339: u = 27811 + 3339*131072 = 437677219, B = 252102078226, arrivals 138/130. -/
theorem cell16_arrivals :
    iter 138 252102078226 = 1 ∧ iter 130 2268918704033 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 252102078226 ↔ P 2268918704033 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 137, value 2. -/
theorem cell16_meet : iter 137 252102078226 = iter 137 2268918704033 := by
  decide +kernel
/-- Cell 17 at j = 3339: u = 224419 + 3339*262144 = 875523235, B = 504301383442, arrivals 177/345. -/
theorem cell17_arrivals :
    iter 177 504301383442 = 1 ∧ iter 345 4538712450977 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 504301383442 ↔ P 4538712450977 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 344, value 2. -/
theorem cell17_meet : iter 344 504301383442 = iter 344 4538712450977 := by
  decide +kernel
/-- Cell 18 at j = 3339: u = 93347 + 3339*524288 = 1750690979, B = 1008398003986, arrivals 178/140. -/
theorem cell18_arrivals :
    iter 178 1008398003986 = 1 ∧ iter 140 9075582035873 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1008398003986 ↔ P 9075582035873 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 177, value 2. -/
theorem cell18_meet : iter 177 1008398003986 = iter 177 9075582035873 := by
  decide +kernel
/-- Cell 28 at j = 3339: u = 409824419 + 3339*452984832 = 1512926178467, B = 871445478797074, arrivals 248/229. -/
theorem cell28_arrivals :
    iter 248 871445478797074 = 1 ∧ iter 229 7843009309173665 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 871445478797074 ↔ P 7843009309173665 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 871445478797074 ≠ iter k 7843009309173665 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 5 opposite-parity cells at j = 3339: [0, 4, 8, 11, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3846610 ≠ iter k 34619489 ∧
    iter k 61555474 ≠ iter k 553999265 ∧
    iter k 984952594 ≠ iter k 8864573345 ∧
    iter k 7878373138 ≠ iter k 70905358241 ∧
    iter k 871445478797074 ≠ iter k 7843009309173665 :=
  ⟨cell0_never_meet k, cell4_never_meet k, cell8_never_meet k, cell11_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3339
