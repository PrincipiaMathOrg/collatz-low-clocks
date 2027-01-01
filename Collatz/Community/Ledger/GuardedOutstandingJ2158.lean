set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2158.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2158, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2158 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2158.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2158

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










/-- Cell 0 at j = 2158: u = 0 + 2158*2 = 4316, B = 2486098, arrivals 115/180. -/
theorem cell0_arrivals :
    iter 115 2486098 = 1 ∧ iter 180 22374881 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2486098 ↔ P 22374881 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2486098 ≠ iter k 22374881 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2158: u = 1 + 2158*4 = 8633, B = 4972690, arrivals 97/62. -/
theorem cell1_arrivals :
    iter 97 4972690 = 1 ∧ iter 62 44754209 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4972690 ↔ P 44754209 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 4972690 ≠ iter k 44754209 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2158: u = 7 + 2158*8 = 17271, B = 9948178, arrivals 98/239. -/
theorem cell2_arrivals :
    iter 98 9948178 = 1 ∧ iter 239 89533601 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9948178 ↔ P 89533601 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 9948178 ≠ iter k 89533601 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2158: u = 11 + 2158*16 = 34539, B = 19894546, arrivals 99/99. -/
theorem cell3_arrivals :
    iter 99 19894546 = 1 ∧ iter 99 179050913 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19894546 ↔ P 179050913 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 48, value 538976. -/
theorem cell3_meet : iter 48 19894546 = iter 48 179050913 := by
  decide +kernel
/-- Cell 4 at j = 2158: u = 19 + 2158*32 = 69075, B = 39787282, arrivals 65/130. -/
theorem cell4_arrivals :
    iter 65 39787282 = 1 ∧ iter 130 358085537 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39787282 ↔ P 358085537 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 39787282 ≠ iter k 358085537 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2158: u = 3 + 2158*64 = 138115, B = 79554322, arrivals 128/204. -/
theorem cell5_arrivals :
    iter 128 79554322 = 1 ∧ iter 204 715988897 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 79554322 ↔ P 715988897 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 203, value 2. -/
theorem cell5_meet : iter 203 79554322 = iter 203 715988897 := by
  decide +kernel
/-- Cell 6 at j = 2158: u = 99 + 2158*128 = 276323, B = 159162130, arrivals 121/205. -/
theorem cell6_arrivals :
    iter 121 159162130 = 1 ∧ iter 205 1432459169 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 159162130 ↔ P 1432459169 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 204, value 2. -/
theorem cell6_meet : iter 204 159162130 = iter 204 1432459169 := by
  decide +kernel
/-- Cell 7 at j = 2158: u = 35 + 2158*256 = 552483, B = 318230290, arrivals 122/84. -/
theorem cell7_arrivals :
    iter 122 318230290 = 1 ∧ iter 84 2864072609 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 318230290 ↔ P 2864072609 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 121, value 2. -/
theorem cell7_meet : iter 121 318230290 = iter 121 2864072609 := by
  decide +kernel
/-- Cell 8 at j = 2158: u = 419 + 2158*512 = 1105315, B = 636661522, arrivals 104/104. -/
theorem cell8_arrivals :
    iter 104 636661522 = 1 ∧ iter 104 5729953697 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 636661522 ↔ P 5729953697 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 71705297. -/
theorem cell8_meet : iter 19 636661522 = iter 19 5729953697 := by
  decide +kernel
/-- Cell 9 at j = 2158: u = 675 + 2158*1024 = 2210467, B = 1273229074, arrivals 105/170. -/
theorem cell9_arrivals :
    iter 105 1273229074 = 1 ∧ iter 170 11459061665 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1273229074 ↔ P 11459061665 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1273229074 ≠ iter k 11459061665 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2158: u = 163 + 2158*2048 = 4419747, B = 2545774354, arrivals 144/133. -/
theorem cell10_arrivals :
    iter 144 2545774354 = 1 ∧ iter 133 22911969185 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2545774354 ↔ P 22911969185 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2545774354 ≠ iter k 22911969185 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2158: u = 1187 + 2158*4096 = 8840355, B = 5092044562, arrivals 164/164. -/
theorem cell11_arrivals :
    iter 164 5092044562 = 1 ∧ iter 164 45828401057 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5092044562 ↔ P 45828401057 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 158, value 20. -/
theorem cell11_meet : iter 158 5092044562 = iter 158 45828401057 := by
  decide +kernel
/-- Cell 12 at j = 2158: u = 7331 + 2158*8192 = 17685667, B = 10186944274, arrivals 211/165. -/
theorem cell12_arrivals :
    iter 211 10186944274 = 1 ∧ iter 165 91682498465 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10186944274 ↔ P 91682498465 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 210, value 2. -/
theorem cell12_meet : iter 210 10186944274 = iter 210 91682498465 := by
  decide +kernel
/-- Cell 13 at j = 2158: u = 3235 + 2158*16384 = 35359907, B = 20367306514, arrivals 188/269. -/
theorem cell13_arrivals :
    iter 188 20367306514 = 1 ∧ iter 269 183305758625 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20367306514 ↔ P 183305758625 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 20367306514 ≠ iter k 183305758625 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2158: u = 11427 + 2158*32768 = 70724771, B = 40737468178, arrivals 140/167. -/
theorem cell14_arrivals :
    iter 140 40737468178 = 1 ∧ iter 167 366637213601 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 40737468178 ↔ P 366637213601 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 40737468178 ≠ iter k 366637213601 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2158: u = 27811 + 2158*131072 = 282881187, B = 162939563794, arrivals 139/215. -/
theorem cell16_arrivals :
    iter 139 162939563794 = 1 ∧ iter 215 1466456074145 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 162939563794 ↔ P 1466456074145 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 214, value 2. -/
theorem cell16_meet : iter 214 162939563794 = iter 214 1466456074145 := by
  decide +kernel
/-- Cell 17 at j = 2158: u = 224419 + 2158*262144 = 565931171, B = 325976354578, arrivals 113/178. -/
theorem cell17_arrivals :
    iter 113 325976354578 = 1 ∧ iter 178 2933787191201 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 325976354578 ↔ P 2933787191201 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 325976354578 ≠ iter k 2933787191201 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2158: u = 93347 + 2158*524288 = 1131506851, B = 651747946258, arrivals 198/144. -/
theorem cell18_arrivals :
    iter 198 651747946258 = 1 ∧ iter 144 5865731516321 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 651747946258 ↔ P 5865731516321 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 197, value 2. -/
theorem cell18_meet : iter 197 651747946258 = iter 197 5865731516321 := by
  decide +kernel
/-- Cell 28 at j = 2158: u = 409824419 + 2158*452984832 = 977951091875, B = 563299828920082, arrivals 222/222. -/
theorem cell28_arrivals :
    iter 222 563299828920082 = 1 ∧ iter 222 5069698460280737 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 563299828920082 ↔ P 5069698460280737 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 141, value 695. -/
theorem cell28_meet : iter 141 563299828920082 = iter 141 5069698460280737 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 2158: [0, 1, 2, 4, 9, 10, 13, 14, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2486098 ≠ iter k 22374881 ∧
    iter k 4972690 ≠ iter k 44754209 ∧
    iter k 9948178 ≠ iter k 89533601 ∧
    iter k 39787282 ≠ iter k 358085537 ∧
    iter k 1273229074 ≠ iter k 11459061665 ∧
    iter k 2545774354 ≠ iter k 22911969185 ∧
    iter k 20367306514 ≠ iter k 183305758625 ∧
    iter k 40737468178 ≠ iter k 366637213601 ∧
    iter k 325976354578 ≠ iter k 2933787191201 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell4_never_meet k, cell9_never_meet k, cell10_never_meet k, cell13_never_meet k, cell14_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ2158
