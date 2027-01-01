set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3838.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3838, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3838 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3838.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3838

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










/-- Cell 0 at j = 3838: u = 0 + 3838*2 = 7676, B = 4421458, arrivals 119/119. -/
theorem cell0_arrivals :
    iter 119 4421458 = 1 ∧ iter 119 39793121 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4421458 ↔ P 39793121 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 49, value 179678. -/
theorem cell0_meet : iter 49 4421458 = iter 49 39793121 := by
  decide +kernel
/-- Cell 1 at j = 3838: u = 1 + 3838*4 = 15353, B = 8843410, arrivals 101/55. -/
theorem cell1_arrivals :
    iter 101 8843410 = 1 ∧ iter 55 79590689 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8843410 ↔ P 79590689 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 100, value 2. -/
theorem cell1_meet : iter 100 8843410 = iter 100 79590689 := by
  decide +kernel
/-- Cell 2 at j = 3838: u = 7 + 3838*8 = 30711, B = 17689618, arrivals 83/186. -/
theorem cell2_arrivals :
    iter 83 17689618 = 1 ∧ iter 186 159206561 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17689618 ↔ P 159206561 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 17689618 ≠ iter k 159206561 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3838: u = 11 + 3838*16 = 61419, B = 35377426, arrivals 168/187. -/
theorem cell3_arrivals :
    iter 168 35377426 = 1 ∧ iter 187 318396833 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35377426 ↔ P 318396833 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 35377426 ≠ iter k 318396833 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3838: u = 19 + 3838*32 = 122835, B = 70753042, arrivals 245/69. -/
theorem cell4_arrivals :
    iter 245 70753042 = 1 ∧ iter 69 636777377 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 70753042 ↔ P 636777377 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 244, value 2. -/
theorem cell4_meet : iter 244 70753042 = iter 244 636777377 := by
  decide +kernel
/-- Cell 5 at j = 3838: u = 3 + 3838*64 = 245635, B = 141485842, arrivals 208/208. -/
theorem cell5_arrivals :
    iter 208 141485842 = 1 ∧ iter 208 1273372577 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 141485842 ↔ P 1273372577 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 79, value 691517. -/
theorem cell5_meet : iter 79 141485842 = iter 79 1273372577 := by
  decide +kernel
/-- Cell 6 at j = 3838: u = 99 + 3838*128 = 491363, B = 283025170, arrivals 163/87. -/
theorem cell6_arrivals :
    iter 163 283025170 = 1 ∧ iter 87 2547226529 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 283025170 ↔ P 2547226529 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 162, value 2. -/
theorem cell6_meet : iter 162 283025170 = iter 162 2547226529 := by
  decide +kernel
/-- Cell 7 at j = 3838: u = 35 + 3838*256 = 982563, B = 565956370, arrivals 107/126. -/
theorem cell7_arrivals :
    iter 107 565956370 = 1 ∧ iter 126 5093607329 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 565956370 ↔ P 5093607329 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 565956370 ≠ iter k 5093607329 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 3838: u = 419 + 3838*512 = 1965475, B = 1132113682, arrivals 89/89. -/
theorem cell8_arrivals :
    iter 89 1132113682 = 1 ∧ iter 89 10189023137 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1132113682 ↔ P 10189023137 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 127506602. -/
theorem cell8_meet : iter 19 1132113682 = iter 19 10189023137 := by
  decide +kernel
/-- Cell 9 at j = 3838: u = 675 + 3838*1024 = 3930787, B = 2264133394, arrivals 212/188. -/
theorem cell9_arrivals :
    iter 212 2264133394 = 1 ∧ iter 188 20377200545 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2264133394 ↔ P 20377200545 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 211, value 2. -/
theorem cell9_meet : iter 211 2264133394 = iter 211 20377200545 := by
  decide +kernel
/-- Cell 10 at j = 3838: u = 163 + 3838*2048 = 7860387, B = 4527582994, arrivals 91/213. -/
theorem cell10_arrivals :
    iter 91 4527582994 = 1 ∧ iter 213 40748246945 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4527582994 ↔ P 40748246945 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 212, value 2. -/
theorem cell10_meet : iter 212 4527582994 = iter 212 40748246945 := by
  decide +kernel
/-- Cell 11 at j = 3838: u = 1187 + 3838*4096 = 15721635, B = 9055661842, arrivals 111/111. -/
theorem cell11_arrivals :
    iter 111 9055661842 = 1 ∧ iter 111 81500956577 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9055661842 ↔ P 81500956577 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 45, value 2692259. -/
theorem cell11_meet : iter 45 9055661842 = iter 45 81500956577 := by
  decide +kernel
/-- Cell 12 at j = 3838: u = 7331 + 3838*8192 = 31448227, B = 18114178834, arrivals 150/253. -/
theorem cell12_arrivals :
    iter 150 18114178834 = 1 ∧ iter 253 163027609505 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18114178834 ↔ P 163027609505 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 18114178834 ≠ iter k 163027609505 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3838: u = 3235 + 3838*16384 = 62885027, B = 36221775634, arrivals 178/140. -/
theorem cell13_arrivals :
    iter 178 36221775634 = 1 ∧ iter 140 325995980705 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36221775634 ↔ P 325995980705 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 177, value 2. -/
theorem cell13_meet : iter 177 36221775634 = iter 177 325995980705 := by
  decide +kernel
/-- Cell 14 at j = 3838: u = 11427 + 3838*32768 = 125775011, B = 72446406418, arrivals 114/198. -/
theorem cell14_arrivals :
    iter 114 72446406418 = 1 ∧ iter 198 652017657761 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 72446406418 ↔ P 652017657761 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 197, value 2. -/
theorem cell14_meet : iter 197 72446406418 = iter 197 652017657761 := by
  decide +kernel
/-- Cell 16 at j = 3838: u = 27811 + 3838*131072 = 503082147, B = 289775316754, arrivals 116/265. -/
theorem cell16_arrivals :
    iter 116 289775316754 = 1 ∧ iter 265 2607977850785 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 289775316754 ↔ P 2607977850785 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 289775316754 ≠ iter k 2607977850785 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3838: u = 224419 + 3838*262144 = 1006333091, B = 579647860498, arrivals 98/228. -/
theorem cell17_arrivals :
    iter 98 579647860498 = 1 ∧ iter 228 5216830744481 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 579647860498 ↔ P 5216830744481 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 227, value 2. -/
theorem cell17_meet : iter 227 579647860498 = iter 227 5216830744481 := by
  decide +kernel
/-- Cell 18 at j = 3838: u = 93347 + 3838*524288 = 2012310691, B = 1159090958098, arrivals 175/175. -/
theorem cell18_arrivals :
    iter 175 1159090958098 = 1 ∧ iter 175 10431818622881 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1159090958098 ↔ P 10431818622881 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 45, value 344599040. -/
theorem cell18_meet : iter 45 1159090958098 = iter 45 10431818622881 := by
  decide +kernel
/-- Cell 28 at j = 3838: u = 409824419 + 3838*452984832 = 1738965609635, B = 1001644191149842, arrivals 207/226. -/
theorem cell28_arrivals :
    iter 207 1001644191149842 = 1 ∧ iter 226 9014797720348577 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1001644191149842 ↔ P 9014797720348577 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 1001644191149842 ≠ iter k 9014797720348577 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 6 opposite-parity cells at j = 3838: [2, 3, 7, 12, 16, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 17689618 ≠ iter k 159206561 ∧
    iter k 35377426 ≠ iter k 318396833 ∧
    iter k 565956370 ≠ iter k 5093607329 ∧
    iter k 18114178834 ≠ iter k 163027609505 ∧
    iter k 289775316754 ≠ iter k 2607977850785 ∧
    iter k 1001644191149842 ≠ iter k 9014797720348577 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell7_never_meet k, cell12_never_meet k, cell16_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3838
