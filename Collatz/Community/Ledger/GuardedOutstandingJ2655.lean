set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2655.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2655, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2655 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2655.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2655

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










/-- Cell 0 at j = 2655: u = 0 + 2655*2 = 5310, B = 3058642, arrivals 128/74. -/
theorem cell0_arrivals :
    iter 128 3058642 = 1 ∧ iter 74 27527777 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3058642 ↔ P 27527777 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 127, value 2. -/
theorem cell0_meet : iter 127 3058642 = iter 127 27527777 := by
  decide +kernel
/-- Cell 1 at j = 2655: u = 1 + 2655*4 = 10621, B = 6117778, arrivals 102/156. -/
theorem cell1_arrivals :
    iter 102 6117778 = 1 ∧ iter 156 55060001 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6117778 ↔ P 55060001 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 155, value 2. -/
theorem cell1_meet : iter 155 6117778 = iter 155 55060001 := by
  decide +kernel
/-- Cell 2 at j = 2655: u = 7 + 2655*8 = 21247, B = 12238354, arrivals 130/130. -/
theorem cell2_arrivals :
    iter 130 12238354 = 1 ∧ iter 130 110145185 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12238354 ↔ P 110145185 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 28, value 218063. -/
theorem cell2_meet : iter 28 12238354 = iter 28 110145185 := by
  decide +kernel
/-- Cell 3 at j = 2655: u = 11 + 2655*16 = 42491, B = 24474898, arrivals 196/131. -/
theorem cell3_arrivals :
    iter 196 24474898 = 1 ∧ iter 131 220274081 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24474898 ↔ P 220274081 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 24474898 ≠ iter k 220274081 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2655: u = 19 + 2655*32 = 84979, B = 48947986, arrivals 132/132. -/
theorem cell4_arrivals :
    iter 132 48947986 = 1 ∧ iter 132 440531873 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 48947986 ↔ P 440531873 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 74, value 3503. -/
theorem cell4_meet : iter 74 48947986 = iter 74 440531873 := by
  decide +kernel
/-- Cell 5 at j = 2655: u = 3 + 2655*64 = 169923, B = 97875730, arrivals 133/160. -/
theorem cell5_arrivals :
    iter 133 97875730 = 1 ∧ iter 160 880881569 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 97875730 ↔ P 880881569 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 97875730 ≠ iter k 880881569 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2655: u = 99 + 2655*128 = 339939, B = 195804946, arrivals 96/80. -/
theorem cell6_arrivals :
    iter 96 195804946 = 1 ∧ iter 80 1762244513 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 195804946 ↔ P 1762244513 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 95, value 2. -/
theorem cell6_meet : iter 95 195804946 = iter 95 1762244513 := by
  decide +kernel
/-- Cell 7 at j = 2655: u = 35 + 2655*256 = 679715, B = 391515922, arrivals 154/154. -/
theorem cell7_arrivals :
    iter 154 391515922 = 1 ∧ iter 154 3523643297 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 391515922 ↔ P 3523643297 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 88190552. -/
theorem cell7_meet : iter 18 391515922 = iter 18 3523643297 := by
  decide +kernel
/-- Cell 8 at j = 2655: u = 419 + 2655*512 = 1359779, B = 783232786, arrivals 136/155. -/
theorem cell8_arrivals :
    iter 136 783232786 = 1 ∧ iter 155 7049095073 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 783232786 ↔ P 7049095073 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 783232786 ≠ iter k 7049095073 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2655: u = 675 + 2655*1024 = 2719395, B = 1566371602, arrivals 137/148. -/
theorem cell9_arrivals :
    iter 137 1566371602 = 1 ∧ iter 148 14097344417 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1566371602 ↔ P 14097344417 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1566371602 ≠ iter k 14097344417 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2655: u = 163 + 2655*2048 = 5437603, B = 3132059410, arrivals 214/157. -/
theorem cell10_arrivals :
    iter 214 3132059410 = 1 ∧ iter 157 28188534689 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3132059410 ↔ P 28188534689 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3132059410 ≠ iter k 28188534689 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2655: u = 1187 + 2655*4096 = 10876067, B = 6264614674, arrivals 104/166. -/
theorem cell11_arrivals :
    iter 104 6264614674 = 1 ∧ iter 166 56381532065 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6264614674 ↔ P 56381532065 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 165, value 2. -/
theorem cell11_meet : iter 165 6264614674 = iter 165 56381532065 := by
  decide +kernel
/-- Cell 12 at j = 2655: u = 7331 + 2655*8192 = 21757091, B = 12532084498, arrivals 178/197. -/
theorem cell12_arrivals :
    iter 178 12532084498 = 1 ∧ iter 197 112788760481 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12532084498 ↔ P 112788760481 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 12532084498 ≠ iter k 112788760481 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2655: u = 3235 + 2655*16384 = 43502755, B = 25057586962, arrivals 168/168. -/
theorem cell13_arrivals :
    iter 168 25057586962 = 1 ∧ iter 168 225518282657 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25057586962 ↔ P 225518282657 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 62, value 1118711. -/
theorem cell13_meet : iter 62 25057586962 = iter 62 225518282657 := by
  decide +kernel
/-- Cell 14 at j = 2655: u = 11427 + 2655*32768 = 87010467, B = 50118029074, arrivals 107/107. -/
theorem cell14_arrivals :
    iter 107 50118029074 = 1 ∧ iter 107 451062261665 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 50118029074 ↔ P 451062261665 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 50, value 37715996. -/
theorem cell14_meet : iter 50 50118029074 = iter 50 451062261665 := by
  decide +kernel
/-- Cell 16 at j = 2655: u = 27811 + 2655*131072 = 348023971, B = 200461807378, arrivals 144/247. -/
theorem cell16_arrivals :
    iter 144 200461807378 = 1 ∧ iter 247 1804156266401 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 200461807378 ↔ P 1804156266401 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 200461807378 ≠ iter k 1804156266401 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2655: u = 224419 + 2655*262144 = 696216739, B = 401020841746, arrivals 202/229. -/
theorem cell17_arrivals :
    iter 202 401020841746 = 1 ∧ iter 229 3609187575713 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 401020841746 ↔ P 3609187575713 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 401020841746 ≠ iter k 3609187575713 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2655: u = 93347 + 2655*524288 = 1392077987, B = 801836920594, arrivals 111/146. -/
theorem cell18_arrivals :
    iter 111 801836920594 = 1 ∧ iter 146 7216532285345 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 801836920594 ↔ P 7216532285345 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 801836920594 ≠ iter k 7216532285345 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2655: u = 409824419 + 2655*452984832 = 1203084553379, B = 692976702746386, arrivals 208/230. -/
theorem cell28_arrivals :
    iter 208 692976702746386 = 1 ∧ iter 230 6236790324717473 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 692976702746386 ↔ P 6236790324717473 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 229, value 2. -/
theorem cell28_meet : iter 229 692976702746386 = iter 229 6236790324717473 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 2655: [3, 5, 8, 9, 10, 12, 16, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 24474898 ≠ iter k 220274081 ∧
    iter k 97875730 ≠ iter k 880881569 ∧
    iter k 783232786 ≠ iter k 7049095073 ∧
    iter k 1566371602 ≠ iter k 14097344417 ∧
    iter k 3132059410 ≠ iter k 28188534689 ∧
    iter k 12532084498 ≠ iter k 112788760481 ∧
    iter k 200461807378 ≠ iter k 1804156266401 ∧
    iter k 401020841746 ≠ iter k 3609187575713 ∧
    iter k 801836920594 ≠ iter k 7216532285345 :=
  ⟨cell3_never_meet k, cell5_never_meet k, cell8_never_meet k, cell9_never_meet k, cell10_never_meet k, cell12_never_meet k, cell16_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2655
