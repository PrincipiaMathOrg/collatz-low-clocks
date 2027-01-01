set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2561.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2561, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2561 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2561.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2561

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










/-- Cell 0 at j = 2561: u = 0 + 2561*2 = 5122, B = 2950354, arrivals 74/185. -/
theorem cell0_arrivals :
    iter 74 2950354 = 1 ∧ iter 185 26553185 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2950354 ↔ P 26553185 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2950354 ≠ iter k 26553185 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2561: u = 1 + 2561*4 = 10245, B = 5901202, arrivals 64/113. -/
theorem cell1_arrivals :
    iter 64 5901202 = 1 ∧ iter 113 53110817 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5901202 ↔ P 53110817 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 5901202 ≠ iter k 53110817 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2561: u = 7 + 2561*8 = 20495, B = 11805202, arrivals 84/160. -/
theorem cell2_arrivals :
    iter 84 11805202 = 1 ∧ iter 160 106246817 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11805202 ↔ P 106246817 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 159, value 2. -/
theorem cell2_meet : iter 159 11805202 = iter 159 106246817 := by
  decide +kernel
/-- Cell 3 at j = 2561: u = 11 + 2561*16 = 40987, B = 23608594, arrivals 77/104. -/
theorem cell3_arrivals :
    iter 77 23608594 = 1 ∧ iter 104 212477345 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23608594 ↔ P 212477345 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 23608594 ≠ iter k 212477345 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2561: u = 19 + 2561*32 = 81971, B = 47215378, arrivals 105/227. -/
theorem cell4_arrivals :
    iter 105 47215378 = 1 ∧ iter 227 424938401 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 47215378 ↔ P 424938401 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 226, value 2. -/
theorem cell4_meet : iter 226 47215378 = iter 226 424938401 := by
  decide +kernel
/-- Cell 5 at j = 2561: u = 3 + 2561*64 = 163907, B = 94410514, arrivals 101/136. -/
theorem cell5_arrivals :
    iter 101 94410514 = 1 ∧ iter 136 849694625 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 94410514 ↔ P 849694625 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 94410514 ≠ iter k 849694625 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2561: u = 99 + 2561*128 = 327907, B = 188874514, arrivals 88/164. -/
theorem cell6_arrivals :
    iter 88 188874514 = 1 ∧ iter 164 1699870625 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 188874514 ↔ P 1699870625 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 163, value 2. -/
theorem cell6_meet : iter 163 188874514 = iter 163 1699870625 := by
  decide +kernel
/-- Cell 7 at j = 2561: u = 35 + 2561*256 = 655651, B = 377655058, arrivals 165/165. -/
theorem cell7_arrivals :
    iter 165 377655058 = 1 ∧ iter 165 3398895521 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 377655058 ↔ P 3398895521 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 56712224. -/
theorem cell7_meet : iter 17 377655058 = iter 17 3398895521 := by
  decide +kernel
/-- Cell 8 at j = 2561: u = 419 + 2561*512 = 1311651, B = 755511058, arrivals 185/82. -/
theorem cell8_arrivals :
    iter 185 755511058 = 1 ∧ iter 82 6799599521 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 755511058 ↔ P 6799599521 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 755511058 ≠ iter k 6799599521 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2561: u = 675 + 2561*1024 = 2623139, B = 1510928146, arrivals 194/194. -/
theorem cell9_arrivals :
    iter 194 1510928146 = 1 ∧ iter 194 13598353313 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1510928146 ↔ P 13598353313 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 24, value 143582078. -/
theorem cell9_meet : iter 24 1510928146 = iter 24 13598353313 := by
  decide +kernel
/-- Cell 10 at j = 2561: u = 163 + 2561*2048 = 5245091, B = 3021172498, arrivals 176/141. -/
theorem cell10_arrivals :
    iter 176 3021172498 = 1 ∧ iter 141 27190552481 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3021172498 ↔ P 27190552481 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3021172498 ≠ iter k 27190552481 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2561: u = 1187 + 2561*4096 = 10491043, B = 6042840850, arrivals 191/107. -/
theorem cell11_arrivals :
    iter 191 6042840850 = 1 ∧ iter 107 54385567649 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6042840850 ↔ P 54385567649 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 190, value 2. -/
theorem cell11_meet : iter 190 6042840850 = iter 190 54385567649 := by
  decide +kernel
/-- Cell 12 at j = 2561: u = 7331 + 2561*8192 = 20987043, B = 12088536850, arrivals 94/235. -/
theorem cell12_arrivals :
    iter 94 12088536850 = 1 ∧ iter 235 108796831649 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12088536850 ↔ P 108796831649 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 12088536850 ≠ iter k 108796831649 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2561: u = 3235 + 2561*16384 = 41962659, B = 24170491666, arrivals 198/171. -/
theorem cell13_arrivals :
    iter 198 24170491666 = 1 ∧ iter 171 217534424993 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24170491666 ↔ P 217534424993 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 24170491666 ≠ iter k 217534424993 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2561: u = 11427 + 2561*32768 = 83930275, B = 48343838482, arrivals 134/134. -/
theorem cell14_arrivals :
    iter 134 48343838482 = 1 ∧ iter 134 435094546337 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 48343838482 ↔ P 435094546337 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 50, value 4042316. -/
theorem cell14_meet : iter 50 48343838482 = iter 50 435094546337 := by
  decide +kernel
/-- Cell 16 at j = 2561: u = 27811 + 2561*131072 = 335703203, B = 193365045010, arrivals 112/112. -/
theorem cell16_arrivals :
    iter 112 193365045010 = 1 ∧ iter 112 1740285405089 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 193365045010 ↔ P 1740285405089 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 52, value 36378902. -/
theorem cell16_meet : iter 52 193365045010 = iter 52 1740285405089 := by
  decide +kernel
/-- Cell 17 at j = 2561: u = 224419 + 2561*262144 = 671575203, B = 386827317010, arrivals 129/129. -/
theorem cell17_arrivals :
    iter 129 386827317010 = 1 ∧ iter 129 3481445853089 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 386827317010 ↔ P 3481445853089 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 70, value 202385. -/
theorem cell17_meet : iter 70 386827317010 = iter 70 3481445853089 := by
  decide +kernel
/-- Cell 18 at j = 2561: u = 93347 + 2561*524288 = 1342794915, B = 773449871122, arrivals 214/176. -/
theorem cell18_arrivals :
    iter 214 773449871122 = 1 ∧ iter 176 6961048840097 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 773449871122 ↔ P 6961048840097 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 213, value 2. -/
theorem cell18_meet : iter 213 773449871122 = iter 213 6961048840097 := by
  decide +kernel
/-- Cell 28 at j = 2561: u = 409824419 + 2561*452984832 = 1160503979171, B = 668450292002578, arrivals 219/219. -/
theorem cell28_arrivals :
    iter 219 668450292002578 = 1 ∧ iter 219 6016052628023201 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 668450292002578 ↔ P 6016052628023201 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 43, value 29441632592. -/
theorem cell28_meet : iter 43 668450292002578 = iter 43 6016052628023201 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 2561: [0, 1, 3, 5, 8, 10, 12, 13]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2950354 ≠ iter k 26553185 ∧
    iter k 5901202 ≠ iter k 53110817 ∧
    iter k 23608594 ≠ iter k 212477345 ∧
    iter k 94410514 ≠ iter k 849694625 ∧
    iter k 755511058 ≠ iter k 6799599521 ∧
    iter k 3021172498 ≠ iter k 27190552481 ∧
    iter k 12088536850 ≠ iter k 108796831649 ∧
    iter k 24170491666 ≠ iter k 217534424993 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell3_never_meet k, cell5_never_meet k, cell8_never_meet k, cell10_never_meet k, cell12_never_meet k, cell13_never_meet k⟩

end GuardedOutstandingJ2561
