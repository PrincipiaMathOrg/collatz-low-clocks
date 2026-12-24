set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 929.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 929, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 929 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 929.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ929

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










/-- Cell 0 at j = 929: u = 0 + 929*2 = 1858, B = 1070290, arrivals 98/193. -/
theorem cell0_arrivals :
    iter 98 1070290 = 1 ∧ iter 193 9632609 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1070290 ↔ P 9632609 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1070290 ≠ iter k 9632609 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 929: u = 1 + 929*4 = 3717, B = 2141074, arrivals 53/99. -/
theorem cell1_arrivals :
    iter 53 2141074 = 1 ∧ iter 99 19269665 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2141074 ↔ P 19269665 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 98, value 2. -/
theorem cell1_meet : iter 98 2141074 = iter 98 19269665 := by
  decide +kernel
/-- Cell 2 at j = 929: u = 7 + 929*8 = 7439, B = 4284946, arrivals 84/138. -/
theorem cell2_arrivals :
    iter 84 4284946 = 1 ∧ iter 138 38564513 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4284946 ↔ P 38564513 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 137, value 2. -/
theorem cell2_meet : iter 137 4284946 = iter 137 38564513 := by
  decide +kernel
/-- Cell 3 at j = 929: u = 11 + 929*16 = 14875, B = 8568082, arrivals 101/280. -/
theorem cell3_arrivals :
    iter 101 8568082 = 1 ∧ iter 280 77112737 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8568082 ↔ P 77112737 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 8568082 ≠ iter k 77112737 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 929: u = 19 + 929*32 = 29747, B = 17134354, arrivals 102/102. -/
theorem cell4_arrivals :
    iter 102 17134354 = 1 ∧ iter 102 154209185 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17134354 ↔ P 154209185 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 78, value 692. -/
theorem cell4_meet : iter 78 17134354 = iter 78 154209185 := by
  decide +kernel
/-- Cell 5 at j = 929: u = 3 + 929*64 = 59459, B = 34248466, arrivals 141/141. -/
theorem cell5_arrivals :
    iter 141 34248466 = 1 ∧ iter 141 308236193 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34248466 ↔ P 308236193 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 66, value 7742. -/
theorem cell5_meet : iter 66 34248466 = iter 66 308236193 := by
  decide +kernel
/-- Cell 6 at j = 929: u = 99 + 929*128 = 119011, B = 68550418, arrivals 161/96. -/
theorem cell6_arrivals :
    iter 161 68550418 = 1 ∧ iter 96 616953761 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 68550418 ↔ P 616953761 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 68550418 ≠ iter k 616953761 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 929: u = 35 + 929*256 = 237859, B = 137006866, arrivals 162/162. -/
theorem cell7_arrivals :
    iter 162 137006866 = 1 ∧ iter 162 1233061793 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 137006866 ↔ P 1233061793 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 20574236. -/
theorem cell7_meet : iter 17 137006866 = iter 17 1233061793 := by
  decide +kernel
/-- Cell 8 at j = 929: u = 419 + 929*512 = 476067, B = 274214674, arrivals 106/106. -/
theorem cell8_arrivals :
    iter 106 274214674 = 1 ∧ iter 106 2467932065 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 274214674 ↔ P 2467932065 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 22, value 34744484. -/
theorem cell8_meet : iter 22 274214674 = iter 22 2467932065 := by
  decide +kernel
/-- Cell 9 at j = 929: u = 675 + 929*1024 = 951971, B = 548335378, arrivals 240/240. -/
theorem cell9_arrivals :
    iter 240 548335378 = 1 ∧ iter 240 4935018401 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 548335378 ↔ P 4935018401 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 31, value 3663830. -/
theorem cell9_meet : iter 31 548335378 = iter 31 4935018401 := by
  decide +kernel
/-- Cell 10 at j = 929: u = 163 + 929*2048 = 1902755, B = 1095986962, arrivals 108/249. -/
theorem cell10_arrivals :
    iter 108 1095986962 = 1 ∧ iter 249 9863882657 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1095986962 ↔ P 9863882657 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1095986962 ≠ iter k 9863882657 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 929: u = 1187 + 929*4096 = 3806371, B = 2192469778, arrivals 166/166. -/
theorem cell11_arrivals :
    iter 166 2192469778 = 1 ∧ iter 166 19732228001 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2192469778 ↔ P 19732228001 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 39, value 41716721. -/
theorem cell11_meet : iter 39 2192469778 = iter 39 19732228001 := by
  decide +kernel
/-- Cell 12 at j = 929: u = 7331 + 929*8192 = 7617699, B = 4387794706, arrivals 102/148. -/
theorem cell12_arrivals :
    iter 102 4387794706 = 1 ∧ iter 148 39490152353 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4387794706 ↔ P 39490152353 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 147, value 2. -/
theorem cell12_meet : iter 147 4387794706 = iter 147 39490152353 := by
  decide +kernel
/-- Cell 13 at j = 929: u = 3235 + 929*16384 = 15223971, B = 8769007378, arrivals 252/168. -/
theorem cell13_arrivals :
    iter 252 8769007378 = 1 ∧ iter 168 78921066401 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8769007378 ↔ P 78921066401 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 251, value 2. -/
theorem cell13_meet : iter 251 8769007378 = iter 251 78921066401 := by
  decide +kernel
/-- Cell 14 at j = 929: u = 11427 + 929*32768 = 30452899, B = 17540869906, arrivals 80/142. -/
theorem cell14_arrivals :
    iter 80 17540869906 = 1 ∧ iter 142 157867829153 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17540869906 ↔ P 157867829153 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 141, value 2. -/
theorem cell14_meet : iter 141 17540869906 = iter 141 157867829153 := by
  decide +kernel
/-- Cell 16 at j = 929: u = 27811 + 929*131072 = 121793699, B = 70153170706, arrivals 114/144. -/
theorem cell16_arrivals :
    iter 114 70153170706 = 1 ∧ iter 144 631378536353 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 70153170706 ↔ P 631378536353 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 143, value 2. -/
theorem cell16_meet : iter 143 70153170706 = iter 143 631378536353 := by
  decide +kernel
/-- Cell 17 at j = 929: u = 224419 + 929*262144 = 243756195, B = 140403568402, arrivals 153/107. -/
theorem cell17_arrivals :
    iter 153 140403568402 = 1 ∧ iter 107 1263632115617 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 140403568402 ↔ P 1263632115617 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 152, value 2. -/
theorem cell17_meet : iter 152 140403568402 = iter 152 1263632115617 := by
  decide +kernel
/-- Cell 18 at j = 929: u = 93347 + 929*524288 = 487156899, B = 280602373906, arrivals 116/200. -/
theorem cell18_arrivals :
    iter 116 280602373906 = 1 ∧ iter 200 2525421365153 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 280602373906 ↔ P 2525421365153 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 199, value 2. -/
theorem cell18_meet : iter 199 280602373906 = iter 199 2525421365153 := by
  decide +kernel
/-- Cell 28 at j = 929: u = 409824419 + 929*452984832 = 421232733347, B = 242630054407954, arrivals 216/300. -/
theorem cell28_arrivals :
    iter 216 242630054407954 = 1 ∧ iter 300 2183670489671585 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 242630054407954 ↔ P 2183670489671585 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 299, value 2. -/
theorem cell28_meet : iter 299 242630054407954 = iter 299 2183670489671585 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 929: [0, 3, 6, 10]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1070290 ≠ iter k 9632609 ∧
    iter k 8568082 ≠ iter k 77112737 ∧
    iter k 68550418 ≠ iter k 616953761 ∧
    iter k 1095986962 ≠ iter k 9863882657 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell6_never_meet k, cell10_never_meet k⟩

end GuardedOutstandingJ929
