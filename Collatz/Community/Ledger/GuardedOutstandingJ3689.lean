set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3689.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3689, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3689 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3689.  For the 11 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3689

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










/-- Cell 0 at j = 3689: u = 0 + 3689*2 = 7378, B = 4249810, arrivals 176/157. -/
theorem cell0_arrivals :
    iter 176 4249810 = 1 ∧ iter 157 38248289 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4249810 ↔ P 38248289 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4249810 ≠ iter k 38248289 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3689: u = 1 + 3689*4 = 14757, B = 8500114, arrivals 101/120. -/
theorem cell1_arrivals :
    iter 101 8500114 = 1 ∧ iter 120 76501025 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8500114 ↔ P 76501025 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 8500114 ≠ iter k 76501025 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3689: u = 7 + 3689*8 = 29519, B = 17003026, arrivals 102/105. -/
theorem cell2_arrivals :
    iter 102 17003026 = 1 ∧ iter 105 153027233 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17003026 ↔ P 153027233 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 17003026 ≠ iter k 153027233 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3689: u = 11 + 3689*16 = 59035, B = 34004242, arrivals 103/141. -/
theorem cell3_arrivals :
    iter 103 34004242 = 1 ∧ iter 141 306038177 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34004242 ↔ P 306038177 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 140, value 2. -/
theorem cell3_meet : iter 140 34004242 = iter 140 306038177 := by
  decide +kernel
/-- Cell 4 at j = 3689: u = 19 + 3689*32 = 118067, B = 68006674, arrivals 156/161. -/
theorem cell4_arrivals :
    iter 156 68006674 = 1 ∧ iter 161 612060065 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 68006674 ↔ P 612060065 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 68006674 ≠ iter k 612060065 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3689: u = 3 + 3689*64 = 236099, B = 135993106, arrivals 105/162. -/
theorem cell5_arrivals :
    iter 105 135993106 = 1 ∧ iter 162 1223937953 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 135993106 ↔ P 1223937953 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 135993106 ≠ iter k 1223937953 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3689: u = 99 + 3689*128 = 472291, B = 272039698, arrivals 228/79. -/
theorem cell6_arrivals :
    iter 228 272039698 = 1 ∧ iter 79 2448357281 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 272039698 ↔ P 2448357281 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 272039698 ≠ iter k 2448357281 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3689: u = 35 + 3689*256 = 944419, B = 543985426, arrivals 137/137. -/
theorem cell7_arrivals :
    iter 137 543985426 = 1 ∧ iter 137 4895868833 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 543985426 ↔ P 4895868833 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 81689951. -/
theorem cell7_meet : iter 17 543985426 = iter 17 4895868833 := by
  decide +kernel
/-- Cell 8 at j = 3689: u = 419 + 3689*512 = 1889187, B = 1088171794, arrivals 176/176. -/
theorem cell8_arrivals :
    iter 176 1088171794 = 1 ∧ iter 176 9793546145 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1088171794 ↔ P 9793546145 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 61278779. -/
theorem cell8_meet : iter 20 1088171794 = iter 20 9793546145 := by
  decide +kernel
/-- Cell 9 at j = 3689: u = 675 + 3689*1024 = 3778211, B = 2176249618, arrivals 177/177. -/
theorem cell9_arrivals :
    iter 177 2176249618 = 1 ∧ iter 177 19586246561 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2176249618 ↔ P 19586246561 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 21, value 61276133. -/
theorem cell9_meet : iter 21 2176249618 = iter 21 19586246561 := by
  decide +kernel
/-- Cell 10 at j = 3689: u = 163 + 3689*2048 = 7555235, B = 4351815442, arrivals 129/186. -/
theorem cell10_arrivals :
    iter 129 4351815442 = 1 ∧ iter 186 39166338977 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4351815442 ↔ P 39166338977 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4351815442 ≠ iter k 39166338977 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3689: u = 1187 + 3689*4096 = 15111331, B = 8704126738, arrivals 168/225. -/
theorem cell11_arrivals :
    iter 168 8704126738 = 1 ∧ iter 225 78337140641 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8704126738 ↔ P 78337140641 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 8704126738 ≠ iter k 78337140641 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3689: u = 7331 + 3689*8192 = 30227619, B = 17411108626, arrivals 112/310. -/
theorem cell12_arrivals :
    iter 112 17411108626 = 1 ∧ iter 310 156699977633 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17411108626 ↔ P 156699977633 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 309, value 2. -/
theorem cell12_meet : iter 309 17411108626 = iter 309 156699977633 := by
  decide +kernel
/-- Cell 13 at j = 3689: u = 3235 + 3689*16384 = 60443811, B = 34815635218, arrivals 132/132. -/
theorem cell13_arrivals :
    iter 132 34815635218 = 1 ∧ iter 132 313340716961 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34815635218 ↔ P 313340716961 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 105, value 5546. -/
theorem cell13_meet : iter 105 34815635218 = iter 105 313340716961 := by
  decide +kernel
/-- Cell 14 at j = 3689: u = 11427 + 3689*32768 = 120892579, B = 69634125586, arrivals 87/144. -/
theorem cell14_arrivals :
    iter 87 69634125586 = 1 ∧ iter 144 626707130273 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 69634125586 ↔ P 626707130273 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 69634125586 ≠ iter k 626707130273 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3689: u = 27811 + 3689*131072 = 483552419, B = 278526193426, arrivals 146/119. -/
theorem cell16_arrivals :
    iter 146 278526193426 = 1 ∧ iter 119 2506735740833 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 278526193426 ↔ P 2506735740833 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 278526193426 ≠ iter k 2506735740833 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3689: u = 224419 + 3689*262144 = 967273635, B = 557149613842, arrivals 120/147. -/
theorem cell17_arrivals :
    iter 120 557149613842 = 1 ∧ iter 147 5014346524577 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 557149613842 ↔ P 5014346524577 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 557149613842 ≠ iter k 5014346524577 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3689: u = 93347 + 3689*524288 = 1934191779, B = 1114094464786, arrivals 148/148. -/
theorem cell18_arrivals :
    iter 148 1114094464786 = 1 ∧ iter 148 10026850183073 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1114094464786 ↔ P 10026850183073 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 45, value 110407178. -/
theorem cell18_meet : iter 45 1114094464786 = iter 45 10026850183073 := by
  decide +kernel
/-- Cell 28 at j = 3689: u = 409824419 + 3689*452984832 = 1671470869667, B = 962767220928274, arrivals 175/153. -/
theorem cell28_arrivals :
    iter 175 962767220928274 = 1 ∧ iter 153 8664904988354465 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 962767220928274 ↔ P 8664904988354465 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 174, value 2. -/
theorem cell28_meet : iter 174 962767220928274 = iter 174 8664904988354465 := by
  decide +kernel
/-- The 11 opposite-parity cells at j = 3689: [0, 1, 2, 4, 5, 6, 10, 11, 14, 16, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4249810 ≠ iter k 38248289 ∧
    iter k 8500114 ≠ iter k 76501025 ∧
    iter k 17003026 ≠ iter k 153027233 ∧
    iter k 68006674 ≠ iter k 612060065 ∧
    iter k 135993106 ≠ iter k 1223937953 ∧
    iter k 272039698 ≠ iter k 2448357281 ∧
    iter k 4351815442 ≠ iter k 39166338977 ∧
    iter k 8704126738 ≠ iter k 78337140641 ∧
    iter k 69634125586 ≠ iter k 626707130273 ∧
    iter k 278526193426 ≠ iter k 2506735740833 ∧
    iter k 557149613842 ≠ iter k 5014346524577 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell4_never_meet k, cell5_never_meet k, cell6_never_meet k, cell10_never_meet k, cell11_never_meet k, cell14_never_meet k, cell16_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ3689
