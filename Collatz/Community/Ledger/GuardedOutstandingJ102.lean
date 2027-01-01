set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 102.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 102, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 102 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 102.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ102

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










/-- Cell 0 at j = 102: u = 0 + 102*2 = 204, B = 117586, arrivals 128/71. -/
theorem cell0_arrivals :
    iter 128 117586 = 1 ∧ iter 71 1058273 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 117586 ↔ P 1058273 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 117586 ≠ iter k 1058273 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 102: u = 1 + 102*4 = 409, B = 235666, arrivals 129/72. -/
theorem cell1_arrivals :
    iter 129 235666 = 1 ∧ iter 72 2120993 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 235666 ↔ P 2120993 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 235666 ≠ iter k 2120993 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 102: u = 7 + 102*8 = 823, B = 474130, arrivals 68/157. -/
theorem cell2_arrivals :
    iter 68 474130 = 1 ∧ iter 157 4267169 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 474130 ↔ P 4267169 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 474130 ≠ iter k 4267169 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 102: u = 11 + 102*16 = 1643, B = 946450, arrivals 85/153. -/
theorem cell3_arrivals :
    iter 85 946450 = 1 ∧ iter 153 8518049 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 946450 ↔ P 8518049 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 152, value 2. -/
theorem cell3_meet : iter 152 946450 = iter 152 8518049 := by
  decide +kernel
/-- Cell 4 at j = 102: u = 19 + 102*32 = 3283, B = 1891090, arrivals 216/105. -/
theorem cell4_arrivals :
    iter 216 1891090 = 1 ∧ iter 105 17019809 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1891090 ↔ P 17019809 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 1891090 ≠ iter k 17019809 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 102: u = 3 + 102*64 = 6531, B = 3761938, arrivals 103/103. -/
theorem cell5_arrivals :
    iter 103 3761938 = 1 ∧ iter 103 33857441 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3761938 ↔ P 33857441 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 52, value 2126. -/
theorem cell5_meet : iter 52 3761938 = iter 52 33857441 := by
  decide +kernel
/-- Cell 6 at j = 102: u = 99 + 102*128 = 13155, B = 7577362, arrivals 72/199. -/
theorem cell6_arrivals :
    iter 72 7577362 = 1 ∧ iter 199 68196257 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7577362 ↔ P 68196257 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 7577362 ≠ iter k 68196257 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 102: u = 35 + 102*256 = 26147, B = 15060754, arrivals 108/78. -/
theorem cell7_arrivals :
    iter 108 15060754 = 1 ∧ iter 78 135546785 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15060754 ↔ P 135546785 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 107, value 2. -/
theorem cell7_meet : iter 107 15060754 = iter 107 135546785 := by
  decide +kernel
/-- Cell 8 at j = 102: u = 419 + 102*512 = 52643, B = 30322450, arrivals 106/52. -/
theorem cell8_arrivals :
    iter 106 30322450 = 1 ∧ iter 52 272902049 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30322450 ↔ P 272902049 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 105, value 2. -/
theorem cell8_meet : iter 105 30322450 = iter 105 272902049 := by
  decide +kernel
/-- Cell 9 at j = 102: u = 675 + 102*1024 = 105123, B = 60550930, arrivals 183/137. -/
theorem cell9_arrivals :
    iter 183 60550930 = 1 ∧ iter 137 544958369 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 60550930 ↔ P 544958369 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 182, value 2. -/
theorem cell9_meet : iter 182 60550930 = iter 182 544958369 := by
  decide +kernel
/-- Cell 10 at j = 102: u = 163 + 102*2048 = 209059, B = 120418066, arrivals 127/279. -/
theorem cell10_arrivals :
    iter 127 120418066 = 1 ∧ iter 279 1083762593 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 120418066 ↔ P 1083762593 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 278, value 2. -/
theorem cell10_meet : iter 278 120418066 = iter 278 1083762593 := by
  decide +kernel
/-- Cell 11 at j = 102: u = 1187 + 102*4096 = 418979, B = 241331986, arrivals 82/82. -/
theorem cell11_arrivals :
    iter 82 241331986 = 1 ∧ iter 82 2171987873 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 241331986 ↔ P 2171987873 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 29, value 2150021. -/
theorem cell11_meet : iter 29 241331986 = iter 29 2171987873 := by
  decide +kernel
/-- Cell 12 at j = 102: u = 7331 + 102*8192 = 842915, B = 485519122, arrivals 140/78. -/
theorem cell12_arrivals :
    iter 140 485519122 = 1 ∧ iter 78 4369672097 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 485519122 ↔ P 4369672097 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 139, value 2. -/
theorem cell12_meet : iter 139 485519122 = iter 139 4369672097 := by
  decide +kernel
/-- Cell 13 at j = 102: u = 3235 + 102*16384 = 1674403, B = 964456210, arrivals 133/130. -/
theorem cell13_arrivals :
    iter 133 964456210 = 1 ∧ iter 130 8680105889 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 964456210 ↔ P 8680105889 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 964456210 ≠ iter k 8680105889 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 102: u = 11427 + 102*32768 = 3353763, B = 1931767570, arrivals 150/188. -/
theorem cell14_arrivals :
    iter 150 1931767570 = 1 ∧ iter 188 17385908129 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1931767570 ↔ P 17385908129 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 187, value 2. -/
theorem cell14_meet : iter 187 1931767570 = iter 187 17385908129 := by
  decide +kernel
/-- Cell 16 at j = 102: u = 27811 + 102*131072 = 13397155, B = 7716761362, arrivals 274/133. -/
theorem cell16_arrivals :
    iter 274 7716761362 = 1 ∧ iter 133 69450852257 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7716761362 ↔ P 69450852257 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 7716761362 ≠ iter k 69450852257 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 102: u = 224419 + 102*262144 = 26963107, B = 15530749714, arrivals 83/153. -/
theorem cell17_arrivals :
    iter 83 15530749714 = 1 ∧ iter 153 139776747425 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15530749714 ↔ P 139776747425 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 152, value 2. -/
theorem cell17_meet : iter 152 15530749714 = iter 152 139776747425 := by
  decide +kernel
/-- Cell 18 at j = 102: u = 93347 + 102*524288 = 53570723, B = 30856736530, arrivals 211/138. -/
theorem cell18_arrivals :
    iter 211 30856736530 = 1 ∧ iter 138 277710628769 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30856736530 ↔ P 277710628769 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 30856736530 ≠ iter k 277710628769 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 102: u = 409824419 + 102*452984832 = 46614277283, B = 26849823715090, arrivals 140/262. -/
theorem cell28_arrivals :
    iter 140 26849823715090 = 1 ∧ iter 262 241648413435809 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26849823715090 ↔ P 241648413435809 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 261, value 2. -/
theorem cell28_meet : iter 261 26849823715090 = iter 261 241648413435809 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 102: [0, 1, 2, 4, 6, 13, 16, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 117586 ≠ iter k 1058273 ∧
    iter k 235666 ≠ iter k 2120993 ∧
    iter k 474130 ≠ iter k 4267169 ∧
    iter k 1891090 ≠ iter k 17019809 ∧
    iter k 7577362 ≠ iter k 68196257 ∧
    iter k 964456210 ≠ iter k 8680105889 ∧
    iter k 7716761362 ≠ iter k 69450852257 ∧
    iter k 30856736530 ≠ iter k 277710628769 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell4_never_meet k, cell6_never_meet k, cell13_never_meet k, cell16_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ102
