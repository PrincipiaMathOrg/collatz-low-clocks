set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3368.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3368, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3368 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3368.  For the 1 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3368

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










/-- Cell 0 at j = 3368: u = 0 + 3368*2 = 6736, B = 3880018, arrivals 141/179. -/
theorem cell0_arrivals :
    iter 141 3880018 = 1 ∧ iter 179 34920161 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3880018 ↔ P 34920161 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 178, value 2. -/
theorem cell0_meet : iter 178 3880018 = iter 178 34920161 := by
  decide +kernel
/-- Cell 1 at j = 3368: u = 1 + 3368*4 = 13473, B = 7760530, arrivals 58/118. -/
theorem cell1_arrivals :
    iter 58 7760530 = 1 ∧ iter 118 69844769 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7760530 ↔ P 69844769 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 117, value 2. -/
theorem cell1_meet : iter 117 7760530 = iter 117 69844769 := by
  decide +kernel
/-- Cell 2 at j = 3368: u = 7 + 3368*8 = 26951, B = 15523858, arrivals 97/189. -/
theorem cell2_arrivals :
    iter 97 15523858 = 1 ∧ iter 189 139714721 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15523858 ↔ P 139714721 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 188, value 2. -/
theorem cell2_meet : iter 188 15523858 = iter 188 139714721 := by
  decide +kernel
/-- Cell 3 at j = 3368: u = 11 + 3368*16 = 53899, B = 31045906, arrivals 98/106. -/
theorem cell3_arrivals :
    iter 98 31045906 = 1 ∧ iter 106 279413153 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31045906 ↔ P 279413153 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 105, value 2. -/
theorem cell3_meet : iter 105 31045906 = iter 105 279413153 := by
  decide +kernel
/-- Cell 4 at j = 3368: u = 19 + 3368*32 = 107795, B = 62090002, arrivals 191/191. -/
theorem cell4_arrivals :
    iter 191 62090002 = 1 ∧ iter 191 558810017 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 62090002 ↔ P 558810017 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 31, value 11201456. -/
theorem cell4_meet : iter 31 62090002 = iter 31 558810017 := by
  decide +kernel
/-- Cell 5 at j = 3368: u = 3 + 3368*64 = 215555, B = 124159762, arrivals 108/108. -/
theorem cell5_arrivals :
    iter 108 124159762 = 1 ∧ iter 108 1117437857 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 124159762 ↔ P 1117437857 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 27, value 13273634. -/
theorem cell5_meet : iter 27 124159762 = iter 27 1117437857 := by
  decide +kernel
/-- Cell 6 at j = 3368: u = 99 + 3368*128 = 431203, B = 248373010, arrivals 147/147. -/
theorem cell6_arrivals :
    iter 147 248373010 = 1 ∧ iter 147 2235357089 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 248373010 ↔ P 2235357089 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 25, value 3933776. -/
theorem cell6_meet : iter 25 248373010 = iter 25 2235357089 := by
  decide +kernel
/-- Cell 7 at j = 3368: u = 35 + 3368*256 = 862243, B = 496652050, arrivals 121/121. -/
theorem cell7_arrivals :
    iter 121 496652050 = 1 ∧ iter 121 4469868449 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 496652050 ↔ P 4469868449 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 49721285. -/
theorem cell7_meet : iter 16 496652050 = iter 16 4469868449 := by
  decide +kernel
/-- Cell 8 at j = 3368: u = 419 + 3368*512 = 1724835, B = 993505042, arrivals 149/149. -/
theorem cell8_arrivals :
    iter 149 993505042 = 1 ∧ iter 149 8941545377 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 993505042 ↔ P 8941545377 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 74597015. -/
theorem cell8_meet : iter 18 993505042 = iter 18 8941545377 := by
  decide +kernel
/-- Cell 9 at j = 3368: u = 675 + 3368*1024 = 3449507, B = 1986916114, arrivals 196/196. -/
theorem cell9_arrivals :
    iter 196 1986916114 = 1 ∧ iter 196 17882245025 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1986916114 ↔ P 17882245025 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 25, value 94407383. -/
theorem cell9_meet : iter 25 1986916114 = iter 25 17882245025 := by
  decide +kernel
/-- Cell 10 at j = 3368: u = 163 + 3368*2048 = 6897827, B = 3973148434, arrivals 151/189. -/
theorem cell10_arrivals :
    iter 151 3973148434 = 1 ∧ iter 189 35758335905 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3973148434 ↔ P 35758335905 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 188, value 2. -/
theorem cell10_meet : iter 188 3973148434 = iter 188 35758335905 := by
  decide +kernel
/-- Cell 11 at j = 3368: u = 1187 + 3368*4096 = 13796515, B = 7946792722, arrivals 106/106. -/
theorem cell11_arrivals :
    iter 106 7946792722 = 1 ∧ iter 106 71521134497 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7946792722 ↔ P 71521134497 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 27, value 31465676. -/
theorem cell11_meet : iter 27 7946792722 = iter 27 71521134497 := by
  decide +kernel
/-- Cell 12 at j = 3368: u = 7331 + 3368*8192 = 27597987, B = 15896440594, arrivals 199/191. -/
theorem cell12_arrivals :
    iter 199 15896440594 = 1 ∧ iter 191 143067965345 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15896440594 ↔ P 143067965345 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 198, value 2. -/
theorem cell12_meet : iter 198 15896440594 = iter 198 143067965345 := by
  decide +kernel
/-- Cell 13 at j = 3368: u = 3235 + 3368*16384 = 55184547, B = 31786299154, arrivals 238/238. -/
theorem cell13_arrivals :
    iter 238 31786299154 = 1 ∧ iter 238 286076692385 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31786299154 ↔ P 286076692385 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 157, value 695. -/
theorem cell13_meet : iter 157 31786299154 = iter 157 286076692385 := by
  decide +kernel
/-- Cell 14 at j = 3368: u = 11427 + 3368*32768 = 110374051, B = 63575453458, arrivals 163/136. -/
theorem cell14_arrivals :
    iter 163 63575453458 = 1 ∧ iter 136 572179081121 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 63575453458 ↔ P 572179081121 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 63575453458 ≠ iter k 572179081121 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3368: u = 27811 + 3368*131072 = 441478307, B = 254291504914, arrivals 119/241. -/
theorem cell16_arrivals :
    iter 119 254291504914 = 1 ∧ iter 241 2288623544225 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 254291504914 ↔ P 2288623544225 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 240, value 2. -/
theorem cell16_meet : iter 240 254291504914 = iter 240 2288623544225 := by
  decide +kernel
/-- Cell 17 at j = 3368: u = 224419 + 3368*262144 = 883125411, B = 508680236818, arrivals 204/166. -/
theorem cell17_arrivals :
    iter 204 508680236818 = 1 ∧ iter 166 4578122131361 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 508680236818 ↔ P 4578122131361 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 203, value 2. -/
theorem cell17_meet : iter 203 508680236818 = iter 203 4578122131361 := by
  decide +kernel
/-- Cell 18 at j = 3368: u = 93347 + 3368*524288 = 1765895331, B = 1017155710738, arrivals 197/197. -/
theorem cell18_arrivals :
    iter 197 1017155710738 = 1 ∧ iter 197 9154401396641 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1017155710738 ↔ P 9154401396641 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 86, value 159833. -/
theorem cell18_meet : iter 86 1017155710738 = iter 86 9154401396641 := by
  decide +kernel
/-- Cell 28 at j = 3368: u = 409824419 + 3368*452984832 = 1526062738595, B = 879012137430802, arrivals 267/267. -/
theorem cell28_arrivals :
    iter 267 879012137430802 = 1 ∧ iter 267 7911109236877217 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 879012137430802 ↔ P 7911109236877217 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 38, value 412967968103. -/
theorem cell28_meet : iter 38 879012137430802 = iter 38 7911109236877217 := by
  decide +kernel
/-- The 1 opposite-parity cells at j = 3368: [14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 63575453458 ≠ iter k 572179081121 :=
  cell14_never_meet k

end GuardedOutstandingJ3368
