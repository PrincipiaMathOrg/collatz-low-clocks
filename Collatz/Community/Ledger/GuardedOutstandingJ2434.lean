set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2434.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2434, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2434 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2434.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2434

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










/-- Cell 0 at j = 2434: u = 0 + 2434*2 = 4868, B = 2804050, arrivals 112/104. -/
theorem cell0_arrivals :
    iter 112 2804050 = 1 ∧ iter 104 25236449 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2804050 ↔ P 25236449 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 111, value 2. -/
theorem cell0_meet : iter 111 2804050 = iter 111 25236449 := by
  decide +kernel
/-- Cell 1 at j = 2434: u = 1 + 2434*4 = 9737, B = 5608594, arrivals 159/113. -/
theorem cell1_arrivals :
    iter 159 5608594 = 1 ∧ iter 113 50477345 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5608594 ↔ P 50477345 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 158, value 2. -/
theorem cell1_meet : iter 158 5608594 = iter 158 50477345 := by
  decide +kernel
/-- Cell 2 at j = 2434: u = 7 + 2434*8 = 19479, B = 11219986, arrivals 76/141. -/
theorem cell2_arrivals :
    iter 76 11219986 = 1 ∧ iter 141 100979873 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11219986 ↔ P 100979873 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 11219986 ≠ iter k 100979873 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2434: u = 11 + 2434*16 = 38955, B = 22438162, arrivals 77/172. -/
theorem cell3_arrivals :
    iter 77 22438162 = 1 ∧ iter 172 201943457 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22438162 ↔ P 201943457 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 22438162 ≠ iter k 201943457 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2434: u = 19 + 2434*32 = 77907, B = 44874514, arrivals 78/162. -/
theorem cell4_arrivals :
    iter 78 44874514 = 1 ∧ iter 162 403870625 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 44874514 ↔ P 403870625 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 161, value 2. -/
theorem cell4_meet : iter 161 44874514 = iter 161 403870625 := by
  decide +kernel
/-- Cell 5 at j = 2434: u = 3 + 2434*64 = 155779, B = 89728786, arrivals 193/109. -/
theorem cell5_arrivals :
    iter 193 89728786 = 1 ∧ iter 109 807559073 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 89728786 ↔ P 807559073 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 192, value 2. -/
theorem cell5_meet : iter 192 89728786 = iter 192 807559073 := by
  decide +kernel
/-- Cell 6 at j = 2434: u = 99 + 2434*128 = 311651, B = 179511058, arrivals 145/118. -/
theorem cell6_arrivals :
    iter 145 179511058 = 1 ∧ iter 118 1615599521 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 179511058 ↔ P 1615599521 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 179511058 ≠ iter k 1615599521 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2434: u = 35 + 2434*256 = 623139, B = 358928146, arrivals 195/165. -/
theorem cell7_arrivals :
    iter 195 358928146 = 1 ∧ iter 165 3230353313 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 358928146 ↔ P 3230353313 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 194, value 2. -/
theorem cell7_meet : iter 194 358928146 = iter 194 3230353313 := by
  decide +kernel
/-- Cell 8 at j = 2434: u = 419 + 2434*512 = 1246627, B = 718057234, arrivals 147/166. -/
theorem cell8_arrivals :
    iter 147 718057234 = 1 ∧ iter 166 6462515105 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 718057234 ↔ P 6462515105 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 718057234 ≠ iter k 6462515105 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2434: u = 675 + 2434*1024 = 2493091, B = 1436020498, arrivals 129/129. -/
theorem cell9_arrivals :
    iter 129 1436020498 = 1 ∧ iter 129 12924184481 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1436020498 ↔ P 12924184481 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 99, value 4880. -/
theorem cell9_meet : iter 99 1436020498 = iter 99 12924184481 := by
  decide +kernel
/-- Cell 10 at j = 2434: u = 163 + 2434*2048 = 4984995, B = 2871357202, arrivals 122/179. -/
theorem cell10_arrivals :
    iter 122 2871357202 = 1 ∧ iter 179 25842214817 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2871357202 ↔ P 25842214817 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2871357202 ≠ iter k 25842214817 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2434: u = 1187 + 2434*4096 = 9970851, B = 5743210258, arrivals 99/199. -/
theorem cell11_arrivals :
    iter 99 5743210258 = 1 ∧ iter 199 51688892321 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5743210258 ↔ P 51688892321 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 198, value 2. -/
theorem cell11_meet : iter 198 5743210258 = iter 198 51688892321 := by
  decide +kernel
/-- Cell 12 at j = 2434: u = 7331 + 2434*8192 = 19946659, B = 11489275666, arrivals 200/200. -/
theorem cell12_arrivals :
    iter 200 11489275666 = 1 ∧ iter 200 103403480993 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11489275666 ↔ P 103403480993 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 117, value 8795. -/
theorem cell12_meet : iter 117 11489275666 = iter 117 103403480993 := by
  decide +kernel
/-- Cell 13 at j = 2434: u = 3235 + 2434*16384 = 39881891, B = 22971969298, arrivals 125/220. -/
theorem cell13_arrivals :
    iter 125 22971969298 = 1 ∧ iter 220 206747723681 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22971969298 ↔ P 206747723681 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 22971969298 ≠ iter k 206747723681 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2434: u = 11427 + 2434*32768 = 79768739, B = 45946793746, arrivals 134/118. -/
theorem cell14_arrivals :
    iter 134 45946793746 = 1 ∧ iter 118 413521143713 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 45946793746 ↔ P 413521143713 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 133, value 2. -/
theorem cell14_meet : iter 133 45946793746 = iter 133 413521143713 := by
  decide +kernel
/-- Cell 16 at j = 2434: u = 27811 + 2434*131072 = 319057059, B = 183776866066, arrivals 136/136. -/
theorem cell16_arrivals :
    iter 136 183776866066 = 1 ∧ iter 136 1653991794593 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 183776866066 ↔ P 1653991794593 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 30, value 272877221. -/
theorem cell16_meet : iter 30 183776866066 = iter 30 1653991794593 := by
  decide +kernel
/-- Cell 17 at j = 2434: u = 224419 + 2434*262144 = 638282915, B = 367650959122, arrivals 205/243. -/
theorem cell17_arrivals :
    iter 205 367650959122 = 1 ∧ iter 243 3308858632097 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 367650959122 ↔ P 3308858632097 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 242, value 2. -/
theorem cell17_meet : iter 242 367650959122 = iter 242 3308858632097 := by
  decide +kernel
/-- Cell 18 at j = 2434: u = 93347 + 2434*524288 = 1276210339, B = 735097155346, arrivals 138/149. -/
theorem cell18_arrivals :
    iter 138 735097155346 = 1 ∧ iter 149 6615874398113 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 735097155346 ↔ P 6615874398113 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 735097155346 ≠ iter k 6615874398113 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2434: u = 409824419 + 2434*452984832 = 1102974905507, B = 635313545572114, arrivals 181/154. -/
theorem cell28_arrivals :
    iter 181 635313545572114 = 1 ∧ iter 154 5717821910149025 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 635313545572114 ↔ P 5717821910149025 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 635313545572114 ≠ iter k 5717821910149025 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 2434: [2, 3, 6, 8, 10, 13, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 11219986 ≠ iter k 100979873 ∧
    iter k 22438162 ≠ iter k 201943457 ∧
    iter k 179511058 ≠ iter k 1615599521 ∧
    iter k 718057234 ≠ iter k 6462515105 ∧
    iter k 2871357202 ≠ iter k 25842214817 ∧
    iter k 22971969298 ≠ iter k 206747723681 ∧
    iter k 735097155346 ≠ iter k 6615874398113 ∧
    iter k 635313545572114 ≠ iter k 5717821910149025 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell6_never_meet k, cell8_never_meet k, cell10_never_meet k, cell13_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2434
