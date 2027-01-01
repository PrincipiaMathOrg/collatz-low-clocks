set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1288.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1288, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1288 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1288.  For the 1 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1288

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










/-- Cell 0 at j = 1288: u = 0 + 1288*2 = 2576, B = 1483858, arrivals 138/95. -/
theorem cell0_arrivals :
    iter 138 1483858 = 1 ∧ iter 95 13354721 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1483858 ↔ P 13354721 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1483858 ≠ iter k 13354721 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1288: u = 1 + 1288*4 = 5153, B = 2968210, arrivals 66/66. -/
theorem cell1_arrivals :
    iter 66 2968210 = 1 ∧ iter 66 26713889 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2968210 ↔ P 26713889 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 49, value 497. -/
theorem cell1_meet : iter 49 2968210 = iter 49 26713889 := by
  decide +kernel
/-- Cell 2 at j = 1288: u = 7 + 1288*8 = 10311, B = 5939218, arrivals 110/110. -/
theorem cell2_arrivals :
    iter 110 5939218 = 1 ∧ iter 110 53452961 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5939218 ↔ P 53452961 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 44, value 10595. -/
theorem cell2_meet : iter 44 5939218 = iter 44 53452961 := by
  decide +kernel
/-- Cell 3 at j = 1288: u = 11 + 1288*16 = 20619, B = 11876626, arrivals 122/206. -/
theorem cell3_arrivals :
    iter 122 11876626 = 1 ∧ iter 206 106889633 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11876626 ↔ P 106889633 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 205, value 2. -/
theorem cell3_meet : iter 205 11876626 = iter 205 106889633 := by
  decide +kernel
/-- Cell 4 at j = 1288: u = 19 + 1288*32 = 41235, B = 23751442, arrivals 69/123. -/
theorem cell4_arrivals :
    iter 69 23751442 = 1 ∧ iter 123 213762977 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23751442 ↔ P 213762977 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 122, value 2. -/
theorem cell4_meet : iter 122 23751442 = iter 122 213762977 := by
  decide +kernel
/-- Cell 5 at j = 1288: u = 3 + 1288*64 = 82435, B = 47482642, arrivals 100/154. -/
theorem cell5_arrivals :
    iter 100 47482642 = 1 ∧ iter 154 427343777 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 47482642 ↔ P 427343777 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 153, value 2. -/
theorem cell5_meet : iter 153 47482642 = iter 153 427343777 := by
  decide +kernel
/-- Cell 6 at j = 1288: u = 99 + 1288*128 = 164963, B = 95018770, arrivals 114/114. -/
theorem cell6_arrivals :
    iter 114 95018770 = 1 ∧ iter 114 855168929 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 95018770 ↔ P 855168929 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 23, value 6019697. -/
theorem cell6_meet : iter 23 95018770 = iter 23 855168929 := by
  decide +kernel
/-- Cell 7 at j = 1288: u = 35 + 1288*256 = 329763, B = 189943570, arrivals 72/72. -/
theorem cell7_arrivals :
    iter 72 189943570 = 1 ∧ iter 72 1709492129 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 189943570 ↔ P 1709492129 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 19015805. -/
theorem cell7_meet : iter 16 189943570 = iter 16 1709492129 := by
  decide +kernel
/-- Cell 8 at j = 1288: u = 419 + 1288*512 = 659875, B = 380088082, arrivals 135/135. -/
theorem cell8_arrivals :
    iter 135 380088082 = 1 ∧ iter 135 3420792737 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 380088082 ↔ P 3420792737 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 28538795. -/
theorem cell8_meet : iter 18 380088082 = iter 18 3420792737 := by
  decide +kernel
/-- Cell 9 at j = 1288: u = 675 + 1288*1024 = 1319587, B = 760082194, arrivals 136/136. -/
theorem cell9_arrivals :
    iter 136 760082194 = 1 ∧ iter 136 6840739745 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 760082194 ↔ P 6840739745 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 23, value 16051088. -/
theorem cell9_meet : iter 23 760082194 = iter 23 6840739745 := by
  decide +kernel
/-- Cell 10 at j = 1288: u = 163 + 1288*2048 = 2637987, B = 1519480594, arrivals 91/175. -/
theorem cell10_arrivals :
    iter 91 1519480594 = 1 ∧ iter 175 13675325345 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1519480594 ↔ P 13675325345 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 174, value 2. -/
theorem cell10_meet : iter 174 1519480594 = iter 174 13675325345 := by
  decide +kernel
/-- Cell 11 at j = 1288: u = 1187 + 1288*4096 = 5276835, B = 3039457042, arrivals 138/130. -/
theorem cell11_arrivals :
    iter 138 3039457042 = 1 ∧ iter 130 27355113377 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3039457042 ↔ P 27355113377 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 137, value 2. -/
theorem cell11_meet : iter 137 3039457042 = iter 137 27355113377 := by
  decide +kernel
/-- Cell 12 at j = 1288: u = 7331 + 1288*8192 = 10558627, B = 6081769234, arrivals 139/161. -/
theorem cell12_arrivals :
    iter 139 6081769234 = 1 ∧ iter 161 54735923105 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6081769234 ↔ P 54735923105 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 160, value 2. -/
theorem cell12_meet : iter 160 6081769234 = iter 160 54735923105 := by
  decide +kernel
/-- Cell 13 at j = 1288: u = 3235 + 1288*16384 = 21105827, B = 12156956434, arrivals 140/178. -/
theorem cell13_arrivals :
    iter 140 12156956434 = 1 ∧ iter 178 109412607905 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12156956434 ↔ P 109412607905 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 177, value 2. -/
theorem cell13_meet : iter 177 12156956434 = iter 177 109412607905 := by
  decide +kernel
/-- Cell 14 at j = 1288: u = 11427 + 1288*32768 = 42216611, B = 24316768018, arrivals 141/141. -/
theorem cell14_arrivals :
    iter 141 24316768018 = 1 ∧ iter 141 218850912161 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24316768018 ↔ P 218850912161 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 30, value 108318728. -/
theorem cell14_meet : iter 30 24316768018 = iter 30 218850912161 := by
  decide +kernel
/-- Cell 16 at j = 1288: u = 27811 + 1288*131072 = 168848547, B = 97256763154, arrivals 127/219. -/
theorem cell16_arrivals :
    iter 127 97256763154 = 1 ∧ iter 219 875310868385 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 97256763154 ↔ P 875310868385 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 218, value 2. -/
theorem cell16_meet : iter 218 97256763154 = iter 218 875310868385 := by
  decide +kernel
/-- Cell 17 at j = 1288: u = 224419 + 1288*262144 = 337865891, B = 194610753298, arrivals 128/128. -/
theorem cell17_arrivals :
    iter 128 194610753298 = 1 ∧ iter 128 1751496779681 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 194610753298 ↔ P 1751496779681 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 58, value 46338662. -/
theorem cell17_meet : iter 58 194610753298 = iter 58 1751496779681 := by
  decide +kernel
/-- Cell 18 at j = 1288: u = 93347 + 1288*524288 = 675376291, B = 389016743698, arrivals 145/213. -/
theorem cell18_arrivals :
    iter 145 389016743698 = 1 ∧ iter 213 3501150693281 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 389016743698 ↔ P 3501150693281 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 212, value 2. -/
theorem cell18_meet : iter 212 389016743698 = iter 212 3501150693281 := by
  decide +kernel
/-- Cell 28 at j = 1288: u = 409824419 + 1288*452984832 = 583854288035, B = 336300069908242, arrivals 272/202. -/
theorem cell28_arrivals :
    iter 272 336300069908242 = 1 ∧ iter 202 3026700629174177 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 336300069908242 ↔ P 3026700629174177 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 271, value 2. -/
theorem cell28_meet : iter 271 336300069908242 = iter 271 3026700629174177 := by
  decide +kernel
/-- The 1 opposite-parity cells at j = 1288: [0]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1483858 ≠ iter k 13354721 :=
  cell0_never_meet k

end GuardedOutstandingJ1288
