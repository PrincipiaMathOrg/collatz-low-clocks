set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2627.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2627, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2627 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2627.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2627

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










/-- Cell 0 at j = 2627: u = 0 + 2627*2 = 5254, B = 3026386, arrivals 147/120. -/
theorem cell0_arrivals :
    iter 147 3026386 = 1 ∧ iter 120 27237473 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3026386 ↔ P 27237473 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3026386 ≠ iter k 27237473 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2627: u = 1 + 2627*4 = 10509, B = 6053266, arrivals 91/91. -/
theorem cell1_arrivals :
    iter 91 6053266 = 1 ∧ iter 91 54479393 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6053266 ↔ P 54479393 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 54, value 7688. -/
theorem cell1_meet : iter 54 6053266 = iter 54 54479393 := by
  decide +kernel
/-- Cell 2 at j = 2627: u = 7 + 2627*8 = 21023, B = 12109330, arrivals 122/130. -/
theorem cell2_arrivals :
    iter 122 12109330 = 1 ∧ iter 130 108983969 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12109330 ↔ P 108983969 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 129, value 2. -/
theorem cell2_meet : iter 129 12109330 = iter 129 108983969 := by
  decide +kernel
/-- Cell 3 at j = 2627: u = 11 + 2627*16 = 42043, B = 24216850, arrivals 215/96. -/
theorem cell3_arrivals :
    iter 215 24216850 = 1 ∧ iter 96 217951649 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24216850 ↔ P 217951649 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 24216850 ≠ iter k 217951649 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2627: u = 19 + 2627*32 = 84083, B = 48431890, arrivals 146/151. -/
theorem cell4_arrivals :
    iter 146 48431890 = 1 ∧ iter 151 435887009 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 48431890 ↔ P 435887009 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 48431890 ≠ iter k 435887009 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2627: u = 3 + 2627*64 = 168131, B = 96843538, arrivals 144/147. -/
theorem cell5_arrivals :
    iter 144 96843538 = 1 ∧ iter 147 871591841 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 96843538 ↔ P 871591841 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 96843538 ≠ iter k 871591841 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2627: u = 99 + 2627*128 = 336355, B = 193740562, arrivals 148/172. -/
theorem cell6_arrivals :
    iter 148 193740562 = 1 ∧ iter 172 1743665057 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 193740562 ↔ P 1743665057 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 171, value 2. -/
theorem cell6_meet : iter 171 193740562 = iter 171 1743665057 := by
  decide +kernel
/-- Cell 7 at j = 2627: u = 35 + 2627*256 = 672547, B = 387387154, arrivals 100/100. -/
theorem cell7_arrivals :
    iter 100 387387154 = 1 ∧ iter 100 3486484385 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 387387154 ↔ P 3486484385 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 33, value 5823938. -/
theorem cell7_meet : iter 33 387387154 = iter 33 3486484385 := by
  decide +kernel
/-- Cell 8 at j = 2627: u = 419 + 2627*512 = 1345443, B = 774975250, arrivals 101/150. -/
theorem cell8_arrivals :
    iter 101 774975250 = 1 ∧ iter 150 6974777249 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 774975250 ↔ P 6974777249 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 774975250 ≠ iter k 6974777249 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2627: u = 675 + 2627*1024 = 2690723, B = 1549856530, arrivals 156/240. -/
theorem cell9_arrivals :
    iter 156 1549856530 = 1 ∧ iter 240 13948708769 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1549856530 ↔ P 13948708769 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 239, value 2. -/
theorem cell9_meet : iter 239 1549856530 = iter 239 13948708769 := by
  decide +kernel
/-- Cell 10 at j = 2627: u = 163 + 2627*2048 = 5380259, B = 3099029266, arrivals 130/130. -/
theorem cell10_arrivals :
    iter 130 3099029266 = 1 ∧ iter 130 27891263393 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3099029266 ↔ P 27891263393 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 39, value 58966076. -/
theorem cell10_meet : iter 39 3099029266 = iter 39 27891263393 := by
  decide +kernel
/-- Cell 11 at j = 2627: u = 1187 + 2627*4096 = 10761379, B = 6198554386, arrivals 101/215. -/
theorem cell11_arrivals :
    iter 101 6198554386 = 1 ∧ iter 215 55786989473 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6198554386 ↔ P 55786989473 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 214, value 2. -/
theorem cell11_meet : iter 214 6198554386 = iter 214 55786989473 := by
  decide +kernel
/-- Cell 12 at j = 2627: u = 7331 + 2627*8192 = 21527715, B = 12399963922, arrivals 132/327. -/
theorem cell12_arrivals :
    iter 132 12399963922 = 1 ∧ iter 327 111599675297 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12399963922 ↔ P 111599675297 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 12399963922 ≠ iter k 111599675297 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2627: u = 3235 + 2627*16384 = 43044003, B = 24793345810, arrivals 152/155. -/
theorem cell13_arrivals :
    iter 152 24793345810 = 1 ∧ iter 155 223140112289 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24793345810 ↔ P 223140112289 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 24793345810 ≠ iter k 223140112289 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2627: u = 11427 + 2627*32768 = 86092963, B = 49589546770, arrivals 218/134. -/
theorem cell14_arrivals :
    iter 218 49589546770 = 1 ∧ iter 134 446305920929 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 49589546770 ↔ P 446305920929 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 217, value 2. -/
theorem cell14_meet : iter 217 49589546770 = iter 217 446305920929 := by
  decide +kernel
/-- Cell 16 at j = 2627: u = 27811 + 2627*131072 = 344353955, B = 198347878162, arrivals 163/136. -/
theorem cell16_arrivals :
    iter 163 198347878162 = 1 ∧ iter 136 1785130903457 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 198347878162 ↔ P 1785130903457 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 198347878162 ≠ iter k 1785130903457 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2627: u = 224419 + 2627*262144 = 688876707, B = 396792983314, arrivals 145/221. -/
theorem cell17_arrivals :
    iter 145 396792983314 = 1 ∧ iter 221 3571136849825 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 396792983314 ↔ P 3571136849825 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 220, value 2. -/
theorem cell17_meet : iter 220 396792983314 = iter 220 3571136849825 := by
  decide +kernel
/-- Cell 18 at j = 2627: u = 93347 + 2627*524288 = 1377397923, B = 793381203730, arrivals 195/176. -/
theorem cell18_arrivals :
    iter 195 793381203730 = 1 ∧ iter 176 7140430833569 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 793381203730 ↔ P 7140430833569 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 793381203730 ≠ iter k 7140430833569 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2627: u = 409824419 + 2627*452984832 = 1190400978083, B = 685670963375890, arrivals 151/246. -/
theorem cell28_arrivals :
    iter 151 685670963375890 = 1 ∧ iter 246 6171038670383009 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 685670963375890 ↔ P 6171038670383009 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 685670963375890 ≠ iter k 6171038670383009 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 10 opposite-parity cells at j = 2627: [0, 3, 4, 5, 8, 12, 13, 16, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3026386 ≠ iter k 27237473 ∧
    iter k 24216850 ≠ iter k 217951649 ∧
    iter k 48431890 ≠ iter k 435887009 ∧
    iter k 96843538 ≠ iter k 871591841 ∧
    iter k 774975250 ≠ iter k 6974777249 ∧
    iter k 12399963922 ≠ iter k 111599675297 ∧
    iter k 24793345810 ≠ iter k 223140112289 ∧
    iter k 198347878162 ≠ iter k 1785130903457 ∧
    iter k 793381203730 ≠ iter k 7140430833569 ∧
    iter k 685670963375890 ≠ iter k 6171038670383009 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell8_never_meet k, cell12_never_meet k, cell13_never_meet k, cell16_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2627
