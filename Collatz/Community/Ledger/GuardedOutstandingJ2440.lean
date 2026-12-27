set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2440.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2440, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2440 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2440.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2440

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










/-- Cell 0 at j = 2440: u = 0 + 2440*2 = 4880, B = 2810962, arrivals 77/215. -/
theorem cell0_arrivals :
    iter 77 2810962 = 1 ∧ iter 215 25298657 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2810962 ↔ P 25298657 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 214, value 2. -/
theorem cell0_meet : iter 214 2810962 = iter 214 25298657 := by
  decide +kernel
/-- Cell 1 at j = 2440: u = 1 + 2440*4 = 9761, B = 5622418, arrivals 121/121. -/
theorem cell1_arrivals :
    iter 121 5622418 = 1 ∧ iter 121 50601761 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5622418 ↔ P 50601761 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 39, value 320942. -/
theorem cell1_meet : iter 39 5622418 = iter 39 50601761 := by
  decide +kernel
/-- Cell 2 at j = 2440: u = 7 + 2440*8 = 19527, B = 11247634, arrivals 141/76. -/
theorem cell2_arrivals :
    iter 141 11247634 = 1 ∧ iter 76 101228705 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11247634 ↔ P 101228705 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 11247634 ≠ iter k 101228705 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2440: u = 11 + 2440*16 = 39051, B = 22493458, arrivals 80/145. -/
theorem cell3_arrivals :
    iter 80 22493458 = 1 ∧ iter 145 202441121 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22493458 ↔ P 202441121 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 22493458 ≠ iter k 202441121 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2440: u = 19 + 2440*32 = 78099, B = 44985106, arrivals 181/81. -/
theorem cell4_arrivals :
    iter 181 44985106 = 1 ∧ iter 81 404865953 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 44985106 ↔ P 404865953 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 180, value 2. -/
theorem cell4_meet : iter 180 44985106 = iter 180 404865953 := by
  decide +kernel
/-- Cell 5 at j = 2440: u = 3 + 2440*64 = 156163, B = 89949970, arrivals 247/247. -/
theorem cell5_arrivals :
    iter 247 89949970 = 1 ∧ iter 247 809549729 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 89949970 ↔ P 809549729 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 25, value 4273931. -/
theorem cell5_meet : iter 25 89949970 = iter 25 809549729 := by
  decide +kernel
/-- Cell 6 at j = 2440: u = 99 + 2440*128 = 312419, B = 179953426, arrivals 202/202. -/
theorem cell6_arrivals :
    iter 202 179953426 = 1 ∧ iter 202 1619580833 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 179953426 ↔ P 1619580833 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 22, value 7600358. -/
theorem cell6_meet : iter 22 179953426 = iter 22 1619580833 := by
  decide +kernel
/-- Cell 7 at j = 2440: u = 35 + 2440*256 = 624675, B = 359812882, arrivals 119/119. -/
theorem cell7_arrivals :
    iter 119 359812882 = 1 ∧ iter 119 3238315937 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 359812882 ↔ P 3238315937 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 36021917. -/
theorem cell7_meet : iter 16 359812882 = iter 16 3238315937 := by
  decide +kernel
/-- Cell 8 at j = 2440: u = 419 + 2440*512 = 1249699, B = 719826706, arrivals 204/204. -/
theorem cell8_arrivals :
    iter 204 719826706 = 1 ∧ iter 204 6478440353 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 719826706 ↔ P 6478440353 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 54047963. -/
theorem cell8_meet : iter 18 719826706 = iter 18 6478440353 := by
  decide +kernel
/-- Cell 9 at j = 2440: u = 675 + 2440*1024 = 2499235, B = 1439559442, arrivals 213/213. -/
theorem cell9_arrivals :
    iter 213 1439559442 = 1 ∧ iter 213 12956034977 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1439559442 ↔ P 12956034977 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 23, value 30399995. -/
theorem cell9_meet : iter 23 1439559442 = iter 23 12956034977 := by
  decide +kernel
/-- Cell 10 at j = 2440: u = 163 + 2440*2048 = 4997283, B = 2878435090, arrivals 114/214. -/
theorem cell10_arrivals :
    iter 114 2878435090 = 1 ∧ iter 214 25905915809 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2878435090 ↔ P 25905915809 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 213, value 2. -/
theorem cell10_meet : iter 213 2878435090 = iter 213 25905915809 := by
  decide +kernel
/-- Cell 11 at j = 2440: u = 1187 + 2440*4096 = 9995427, B = 5757366034, arrivals 131/169. -/
theorem cell11_arrivals :
    iter 131 5757366034 = 1 ∧ iter 169 51816294305 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5757366034 ↔ P 51816294305 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 168, value 2. -/
theorem cell11_meet : iter 168 5757366034 = iter 168 51816294305 := by
  decide +kernel
/-- Cell 12 at j = 2440: u = 7331 + 2440*8192 = 19995811, B = 11517587218, arrivals 86/89. -/
theorem cell12_arrivals :
    iter 86 11517587218 = 1 ∧ iter 89 103658284961 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11517587218 ↔ P 103658284961 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 11517587218 ≠ iter k 103658284961 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2440: u = 3235 + 2440*16384 = 39980195, B = 23028592402, arrivals 155/155. -/
theorem cell13_arrivals :
    iter 155 23028592402 = 1 ∧ iter 155 207257331617 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23028592402 ↔ P 207257331617 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 88, value 53418386. -/
theorem cell13_meet : iter 88 23028592402 = iter 88 207257331617 := by
  decide +kernel
/-- Cell 14 at j = 2440: u = 11427 + 2440*32768 = 79965347, B = 46060039954, arrivals 134/91. -/
theorem cell14_arrivals :
    iter 134 46060039954 = 1 ∧ iter 91 414540359585 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 46060039954 ↔ P 414540359585 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 46060039954 ≠ iter k 414540359585 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2440: u = 27811 + 2440*131072 = 319843491, B = 184229850898, arrivals 93/158. -/
theorem cell16_arrivals :
    iter 93 184229850898 = 1 ∧ iter 158 1658068658081 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 184229850898 ↔ P 1658068658081 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 184229850898 ≠ iter k 1658068658081 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2440: u = 224419 + 2440*262144 = 639855779, B = 368556928786, arrivals 232/232. -/
theorem cell17_arrivals :
    iter 232 368556928786 = 1 ∧ iter 232 3317012359073 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 368556928786 ↔ P 3317012359073 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 58, value 29252297. -/
theorem cell17_meet : iter 58 368556928786 = iter 58 3317012359073 := by
  decide +kernel
/-- Cell 18 at j = 2440: u = 93347 + 2440*524288 = 1279356067, B = 736909094674, arrivals 233/130. -/
theorem cell18_arrivals :
    iter 233 736909094674 = 1 ∧ iter 130 6632181852065 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 736909094674 ↔ P 6632181852065 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 736909094674 ≠ iter k 6632181852065 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2440: u = 409824419 + 2440*452984832 = 1105692814499, B = 636879061151506, arrivals 195/195. -/
theorem cell28_arrivals :
    iter 195 636879061151506 = 1 ∧ iter 195 5731911550363553 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 636879061151506 ↔ P 5731911550363553 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 63, value 127952093171. -/
theorem cell28_meet : iter 63 636879061151506 = iter 63 5731911550363553 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 2440: [2, 3, 12, 14, 16, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 11247634 ≠ iter k 101228705 ∧
    iter k 22493458 ≠ iter k 202441121 ∧
    iter k 11517587218 ≠ iter k 103658284961 ∧
    iter k 46060039954 ≠ iter k 414540359585 ∧
    iter k 184229850898 ≠ iter k 1658068658081 ∧
    iter k 736909094674 ≠ iter k 6632181852065 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell12_never_meet k, cell14_never_meet k, cell16_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2440
