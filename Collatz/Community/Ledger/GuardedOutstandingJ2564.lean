set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2564.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2564, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2564 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2564.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2564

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










/-- Cell 0 at j = 2564: u = 0 + 2564*2 = 5128, B = 2953810, arrivals 120/158. -/
theorem cell0_arrivals :
    iter 120 2953810 = 1 ∧ iter 158 26584289 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2953810 ↔ P 26584289 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 157, value 2. -/
theorem cell0_meet : iter 157 2953810 = iter 157 26584289 := by
  decide +kernel
/-- Cell 1 at j = 2564: u = 1 + 2564*4 = 10257, B = 5908114, arrivals 48/167. -/
theorem cell1_arrivals :
    iter 48 5908114 = 1 ∧ iter 167 53173025 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5908114 ↔ P 53173025 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 5908114 ≠ iter k 53173025 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2564: u = 7 + 2564*8 = 20519, B = 11819026, arrivals 84/168. -/
theorem cell2_arrivals :
    iter 84 11819026 = 1 ∧ iter 168 106371233 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11819026 ↔ P 106371233 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 167, value 2. -/
theorem cell2_meet : iter 167 11819026 = iter 167 106371233 := by
  decide +kernel
/-- Cell 3 at j = 2564: u = 11 + 2564*16 = 41035, B = 23636242, arrivals 131/169. -/
theorem cell3_arrivals :
    iter 131 23636242 = 1 ∧ iter 169 212726177 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23636242 ↔ P 212726177 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 168, value 2. -/
theorem cell3_meet : iter 168 23636242 = iter 168 212726177 := by
  decide +kernel
/-- Cell 4 at j = 2564: u = 19 + 2564*32 = 82067, B = 47270674, arrivals 170/162. -/
theorem cell4_arrivals :
    iter 170 47270674 = 1 ∧ iter 162 425436065 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 47270674 ↔ P 425436065 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 169, value 2. -/
theorem cell4_meet : iter 169 47270674 = iter 169 425436065 := by
  decide +kernel
/-- Cell 5 at j = 2564: u = 3 + 2564*64 = 164099, B = 94521106, arrivals 117/117. -/
theorem cell5_arrivals :
    iter 117 94521106 = 1 ∧ iter 117 850689953 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 94521106 ↔ P 850689953 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 42, value 54628796. -/
theorem cell5_meet : iter 42 94521106 = iter 42 850689953 := by
  decide +kernel
/-- Cell 6 at j = 2564: u = 99 + 2564*128 = 328291, B = 189095698, arrivals 88/134. -/
theorem cell6_arrivals :
    iter 88 189095698 = 1 ∧ iter 134 1701861281 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 189095698 ↔ P 1701861281 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 133, value 2. -/
theorem cell6_meet : iter 133 189095698 = iter 133 1701861281 := by
  decide +kernel
/-- Cell 7 at j = 2564: u = 35 + 2564*256 = 656419, B = 378097426, arrivals 89/89. -/
theorem cell7_arrivals :
    iter 89 378097426 = 1 ∧ iter 89 3402876833 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 378097426 ↔ P 3402876833 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 37852436. -/
theorem cell7_meet : iter 16 378097426 = iter 16 3402876833 := by
  decide +kernel
/-- Cell 8 at j = 2564: u = 419 + 2564*512 = 1313187, B = 756395794, arrivals 136/120. -/
theorem cell8_arrivals :
    iter 136 756395794 = 1 ∧ iter 120 6807562145 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 756395794 ↔ P 6807562145 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 135, value 2. -/
theorem cell8_meet : iter 135 756395794 = iter 135 6807562145 := by
  decide +kernel
/-- Cell 9 at j = 2564: u = 675 + 2564*1024 = 2626211, B = 1512697618, arrivals 91/137. -/
theorem cell9_arrivals :
    iter 91 1512697618 = 1 ∧ iter 137 13614278561 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1512697618 ↔ P 13614278561 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 136, value 2. -/
theorem cell9_meet : iter 136 1512697618 = iter 136 13614278561 := by
  decide +kernel
/-- Cell 10 at j = 2564: u = 163 + 2564*2048 = 5251235, B = 3024711442, arrivals 122/122. -/
theorem cell10_arrivals :
    iter 122 3024711442 = 1 ∧ iter 122 27222402977 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3024711442 ↔ P 27222402977 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 101, value 857. -/
theorem cell10_meet : iter 101 3024711442 = iter 101 27222402977 := by
  decide +kernel
/-- Cell 11 at j = 2564: u = 1187 + 2564*4096 = 10503331, B = 6049918738, arrivals 123/123. -/
theorem cell11_arrivals :
    iter 123 6049918738 = 1 ∧ iter 123 54449268641 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6049918738 ↔ P 54449268641 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 36, value 34107689. -/
theorem cell11_meet : iter 36 6049918738 = iter 36 54449268641 := by
  decide +kernel
/-- Cell 12 at j = 2564: u = 7331 + 2564*8192 = 21011619, B = 12102692626, arrivals 113/189. -/
theorem cell12_arrivals :
    iter 113 12102692626 = 1 ∧ iter 189 108924233633 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12102692626 ↔ P 108924233633 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 188, value 2. -/
theorem cell12_meet : iter 188 12102692626 = iter 188 108924233633 := by
  decide +kernel
/-- Cell 13 at j = 2564: u = 3235 + 2564*16384 = 42011811, B = 24198803218, arrivals 87/114. -/
theorem cell13_arrivals :
    iter 87 24198803218 = 1 ∧ iter 114 217789228961 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24198803218 ↔ P 217789228961 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 24198803218 ≠ iter k 217789228961 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2564: u = 11427 + 2564*32768 = 84028579, B = 48400461586, arrivals 153/142. -/
theorem cell14_arrivals :
    iter 153 48400461586 = 1 ∧ iter 142 435604154273 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 48400461586 ↔ P 435604154273 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 48400461586 ≠ iter k 435604154273 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2564: u = 27811 + 2564*131072 = 336096419, B = 193591537426, arrivals 193/144. -/
theorem cell16_arrivals :
    iter 193 193591537426 = 1 ∧ iter 144 1742323836833 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 193591537426 ↔ P 1742323836833 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 193591537426 ≠ iter k 1742323836833 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2564: u = 224419 + 2564*262144 = 672361635, B = 387280301842, arrivals 221/197. -/
theorem cell17_arrivals :
    iter 221 387280301842 = 1 ∧ iter 197 3485522716577 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 387280301842 ↔ P 3485522716577 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 220, value 2. -/
theorem cell17_meet : iter 220 387280301842 = iter 220 3485522716577 := by
  decide +kernel
/-- Cell 18 at j = 2564: u = 93347 + 2564*524288 = 1344367779, B = 774355840786, arrivals 130/130. -/
theorem cell18_arrivals :
    iter 130 774355840786 = 1 ∧ iter 130 6969202567073 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 774355840786 ↔ P 6969202567073 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 85, value 81119. -/
theorem cell18_meet : iter 85 774355840786 = iter 85 6969202567073 := by
  decide +kernel
/-- Cell 28 at j = 2564: u = 409824419 + 2564*452984832 = 1161862933667, B = 669233049792274, arrivals 257/189. -/
theorem cell28_arrivals :
    iter 257 669233049792274 = 1 ∧ iter 189 6023097448130465 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 669233049792274 ↔ P 6023097448130465 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 256, value 2. -/
theorem cell28_meet : iter 256 669233049792274 = iter 256 6023097448130465 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 2564: [1, 13, 14, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 5908114 ≠ iter k 53173025 ∧
    iter k 24198803218 ≠ iter k 217789228961 ∧
    iter k 48400461586 ≠ iter k 435604154273 ∧
    iter k 193591537426 ≠ iter k 1742323836833 :=
  ⟨cell1_never_meet k, cell13_never_meet k, cell14_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ2564
