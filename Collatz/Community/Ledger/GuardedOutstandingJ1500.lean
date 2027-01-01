set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1500.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1500, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1500 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1500.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1500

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










/-- Cell 0 at j = 1500: u = 0 + 1500*2 = 3000, B = 1728082, arrivals 124/162. -/
theorem cell0_arrivals :
    iter 124 1728082 = 1 ∧ iter 162 15552737 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1728082 ↔ P 15552737 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 161, value 2. -/
theorem cell0_meet : iter 161 1728082 = iter 161 15552737 := by
  decide +kernel
/-- Cell 1 at j = 1500: u = 1 + 1500*4 = 6001, B = 3456658, arrivals 117/68. -/
theorem cell1_arrivals :
    iter 117 3456658 = 1 ∧ iter 68 31109921 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3456658 ↔ P 31109921 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 3456658 ≠ iter k 31109921 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1500: u = 7 + 1500*8 = 12007, B = 6916114, arrivals 107/183. -/
theorem cell2_arrivals :
    iter 107 6916114 = 1 ∧ iter 183 62245025 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6916114 ↔ P 62245025 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 182, value 2. -/
theorem cell2_meet : iter 182 6916114 = iter 182 62245025 := by
  decide +kernel
/-- Cell 3 at j = 1500: u = 11 + 1500*16 = 24011, B = 13830418, arrivals 230/73. -/
theorem cell3_arrivals :
    iter 230 13830418 = 1 ∧ iter 73 124473761 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13830418 ↔ P 124473761 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 13830418 ≠ iter k 124473761 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1500: u = 19 + 1500*32 = 48019, B = 27659026, arrivals 123/74. -/
theorem cell4_arrivals :
    iter 123 27659026 = 1 ∧ iter 74 248931233 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27659026 ↔ P 248931233 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 27659026 ≠ iter k 248931233 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1500: u = 3 + 1500*64 = 96003, B = 55297810, arrivals 124/148. -/
theorem cell5_arrivals :
    iter 124 55297810 = 1 ∧ iter 148 497680289 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 55297810 ↔ P 497680289 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 147, value 2. -/
theorem cell5_meet : iter 147 55297810 = iter 147 497680289 := by
  decide +kernel
/-- Cell 6 at j = 1500: u = 99 + 1500*128 = 192099, B = 110649106, arrivals 73/125. -/
theorem cell6_arrivals :
    iter 73 110649106 = 1 ∧ iter 125 995841953 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 110649106 ↔ P 995841953 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 124, value 2. -/
theorem cell6_meet : iter 124 110649106 = iter 124 995841953 := by
  decide +kernel
/-- Cell 7 at j = 1500: u = 35 + 1500*256 = 384035, B = 221204242, arrivals 126/126. -/
theorem cell7_arrivals :
    iter 126 221204242 = 1 ∧ iter 126 1990838177 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 221204242 ↔ P 1990838177 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 22145402. -/
theorem cell7_meet : iter 16 221204242 = iter 16 1990838177 := by
  decide +kernel
/-- Cell 8 at j = 1500: u = 419 + 1500*512 = 768419, B = 442609426, arrivals 113/132. -/
theorem cell8_arrivals :
    iter 113 442609426 = 1 ∧ iter 132 3983484833 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 442609426 ↔ P 3983484833 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 442609426 ≠ iter k 3983484833 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1500: u = 675 + 1500*1024 = 1536675, B = 885124882, arrivals 171/171. -/
theorem cell9_arrivals :
    iter 171 885124882 = 1 ∧ iter 171 7966123937 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 885124882 ↔ P 7966123937 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 75, value 94952. -/
theorem cell9_meet : iter 75 885124882 = iter 75 7966123937 := by
  decide +kernel
/-- Cell 10 at j = 1500: u = 163 + 1500*2048 = 3072163, B = 1769565970, arrivals 77/107. -/
theorem cell10_arrivals :
    iter 77 1769565970 = 1 ∧ iter 107 15926093729 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1769565970 ↔ P 15926093729 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 106, value 2. -/
theorem cell10_meet : iter 106 1769565970 = iter 106 15926093729 := by
  decide +kernel
/-- Cell 11 at j = 1500: u = 1187 + 1500*4096 = 6145187, B = 3539627794, arrivals 154/238. -/
theorem cell11_arrivals :
    iter 154 3539627794 = 1 ∧ iter 238 31856650145 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3539627794 ↔ P 31856650145 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 237, value 2. -/
theorem cell11_meet : iter 237 3539627794 = iter 237 31856650145 := by
  decide +kernel
/-- Cell 12 at j = 1500: u = 7331 + 1500*8192 = 12295331, B = 7082110738, arrivals 117/174. -/
theorem cell12_arrivals :
    iter 117 7082110738 = 1 ∧ iter 174 63738996641 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7082110738 ↔ P 63738996641 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 7082110738 ≠ iter k 63738996641 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1500: u = 3235 + 1500*16384 = 24579235, B = 14157639442, arrivals 156/202. -/
theorem cell13_arrivals :
    iter 156 14157639442 = 1 ∧ iter 202 127418754977 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14157639442 ↔ P 127418754977 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 201, value 2. -/
theorem cell13_meet : iter 201 14157639442 = iter 201 127418754977 := by
  decide +kernel
/-- Cell 14 at j = 1500: u = 11427 + 1500*32768 = 49163427, B = 28318134034, arrivals 241/195. -/
theorem cell14_arrivals :
    iter 241 28318134034 = 1 ∧ iter 195 254863206305 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28318134034 ↔ P 254863206305 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 240, value 2. -/
theorem cell14_meet : iter 240 28318134034 = iter 240 254863206305 := by
  decide +kernel
/-- Cell 16 at j = 1500: u = 27811 + 1500*131072 = 196635811, B = 113262227218, arrivals 159/167. -/
theorem cell16_arrivals :
    iter 159 113262227218 = 1 ∧ iter 167 1019360044961 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 113262227218 ↔ P 1019360044961 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 166, value 2. -/
theorem cell16_meet : iter 166 113262227218 = iter 166 1019360044961 := by
  decide +kernel
/-- Cell 17 at j = 1500: u = 224419 + 1500*262144 = 393440419, B = 226621681426, arrivals 152/187. -/
theorem cell17_arrivals :
    iter 152 226621681426 = 1 ∧ iter 187 2039595132833 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 226621681426 ↔ P 2039595132833 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 226621681426 ≠ iter k 2039595132833 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1500: u = 93347 + 1500*524288 = 786525347, B = 453038599954, arrivals 161/245. -/
theorem cell18_arrivals :
    iter 161 453038599954 = 1 ∧ iter 245 4077347399585 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 453038599954 ↔ P 4077347399585 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 244, value 2. -/
theorem cell18_meet : iter 244 453038599954 = iter 244 4077347399585 := by
  decide +kernel
/-- Cell 28 at j = 1500: u = 409824419 + 1500*452984832 = 679887072419, B = 391614953713426, arrivals 315/204. -/
theorem cell28_arrivals :
    iter 315 391614953713426 = 1 ∧ iter 204 3524534583420833 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 391614953713426 ↔ P 3524534583420833 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 391614953713426 ≠ iter k 3524534583420833 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 1500: [1, 3, 4, 8, 12, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3456658 ≠ iter k 31109921 ∧
    iter k 13830418 ≠ iter k 124473761 ∧
    iter k 27659026 ≠ iter k 248931233 ∧
    iter k 442609426 ≠ iter k 3983484833 ∧
    iter k 7082110738 ≠ iter k 63738996641 ∧
    iter k 226621681426 ≠ iter k 2039595132833 ∧
    iter k 391614953713426 ≠ iter k 3524534583420833 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell4_never_meet k, cell8_never_meet k, cell12_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1500
