set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 686.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 686, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 686 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 686.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ686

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










/-- Cell 0 at j = 686: u = 0 + 686*2 = 1372, B = 790354, arrivals 83/88. -/
theorem cell0_arrivals :
    iter 83 790354 = 1 ∧ iter 88 7113185 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 790354 ↔ P 7113185 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 790354 ≠ iter k 7113185 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 686: u = 1 + 686*4 = 2745, B = 1581202, arrivals 200/100. -/
theorem cell1_arrivals :
    iter 200 1581202 = 1 ∧ iter 100 14230817 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1581202 ↔ P 14230817 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 199, value 2. -/
theorem cell1_meet : iter 199 1581202 = iter 199 14230817 := by
  decide +kernel
/-- Cell 2 at j = 686: u = 7 + 686*8 = 5495, B = 3165202, arrivals 220/136. -/
theorem cell2_arrivals :
    iter 220 3165202 = 1 ∧ iter 136 28486817 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3165202 ↔ P 28486817 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 219, value 2. -/
theorem cell2_meet : iter 219 3165202 = iter 219 28486817 := by
  decide +kernel
/-- Cell 3 at j = 686: u = 11 + 686*16 = 10987, B = 6328594, arrivals 175/137. -/
theorem cell3_arrivals :
    iter 175 6328594 = 1 ∧ iter 137 56957345 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6328594 ↔ P 56957345 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 174, value 2. -/
theorem cell3_meet : iter 174 6328594 = iter 174 56957345 := by
  decide +kernel
/-- Cell 4 at j = 686: u = 19 + 686*32 = 21971, B = 12655378, arrivals 119/87. -/
theorem cell4_arrivals :
    iter 119 12655378 = 1 ∧ iter 87 113898401 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12655378 ↔ P 113898401 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 118, value 2. -/
theorem cell4_meet : iter 118 12655378 = iter 118 113898401 := by
  decide +kernel
/-- Cell 5 at j = 686: u = 3 + 686*64 = 43907, B = 25290514, arrivals 150/104. -/
theorem cell5_arrivals :
    iter 150 25290514 = 1 ∧ iter 104 227614625 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25290514 ↔ P 227614625 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 149, value 2. -/
theorem cell5_meet : iter 149 25290514 = iter 149 227614625 := by
  decide +kernel
/-- Cell 6 at j = 686: u = 99 + 686*128 = 87907, B = 50634514, arrivals 105/78. -/
theorem cell6_arrivals :
    iter 105 50634514 = 1 ∧ iter 78 455710625 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 50634514 ↔ P 455710625 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 50634514 ≠ iter k 455710625 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 686: u = 35 + 686*256 = 175651, B = 101175058, arrivals 144/133. -/
theorem cell7_arrivals :
    iter 144 101175058 = 1 ∧ iter 133 910575521 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 101175058 ↔ P 910575521 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 101175058 ≠ iter k 910575521 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 686: u = 419 + 686*512 = 351651, B = 202551058, arrivals 145/145. -/
theorem cell8_arrivals :
    iter 145 202551058 = 1 ∧ iter 145 1822959521 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 202551058 ↔ P 1822959521 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 22812725. -/
theorem cell8_meet : iter 19 202551058 = iter 19 1822959521 := by
  decide +kernel
/-- Cell 9 at j = 686: u = 675 + 686*1024 = 703139, B = 405008146, arrivals 124/124. -/
theorem cell9_arrivals :
    iter 124 405008146 = 1 ∧ iter 124 3645073313 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 405008146 ↔ P 3645073313 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 45, value 3251054. -/
theorem cell9_meet : iter 45 405008146 = iter 45 3645073313 := by
  decide +kernel
/-- Cell 10 at j = 686: u = 163 + 686*2048 = 1405091, B = 809332498, arrivals 109/193. -/
theorem cell10_arrivals :
    iter 109 809332498 = 1 ∧ iter 193 7283992481 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 809332498 ↔ P 7283992481 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 192, value 2. -/
theorem cell10_meet : iter 192 809332498 = iter 192 7283992481 := by
  decide +kernel
/-- Cell 11 at j = 686: u = 1187 + 686*4096 = 2811043, B = 1619160850, arrivals 118/83. -/
theorem cell11_arrivals :
    iter 118 1619160850 = 1 ∧ iter 83 14572447649 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1619160850 ↔ P 14572447649 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 1619160850 ≠ iter k 14572447649 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 686: u = 7331 + 686*8192 = 5627043, B = 3241176850, arrivals 111/146. -/
theorem cell12_arrivals :
    iter 111 3241176850 = 1 ∧ iter 146 29170591649 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3241176850 ↔ P 29170591649 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 3241176850 ≠ iter k 29170591649 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 686: u = 3235 + 686*16384 = 11242659, B = 6475771666, arrivals 112/158. -/
theorem cell13_arrivals :
    iter 112 6475771666 = 1 ∧ iter 158 58281944993 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6475771666 ↔ P 58281944993 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 157, value 2. -/
theorem cell13_meet : iter 157 6475771666 = iter 157 58281944993 := by
  decide +kernel
/-- Cell 14 at j = 686: u = 11427 + 686*32768 = 22490275, B = 12954398482, arrivals 167/129. -/
theorem cell14_arrivals :
    iter 167 12954398482 = 1 ∧ iter 129 116589586337 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12954398482 ↔ P 116589586337 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 166, value 2. -/
theorem cell14_meet : iter 166 12954398482 = iter 166 116589586337 := by
  decide +kernel
/-- Cell 16 at j = 686: u = 27811 + 686*131072 = 89943203, B = 51807285010, arrivals 123/123. -/
theorem cell16_arrivals :
    iter 123 51807285010 = 1 ∧ iter 123 466265565089 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 51807285010 ↔ P 466265565089 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 37, value 438111686. -/
theorem cell16_meet : iter 37 51807285010 = iter 37 466265565089 := by
  decide +kernel
/-- Cell 17 at j = 686: u = 224419 + 686*262144 = 180055203, B = 103711797010, arrivals 151/151. -/
theorem cell17_arrivals :
    iter 151 103711797010 = 1 ∧ iter 151 933406173089 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 103711797010 ↔ P 933406173089 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 129, value 524. -/
theorem cell17_meet : iter 129 103711797010 = iter 129 933406173089 := by
  decide +kernel
/-- Cell 18 at j = 686: u = 93347 + 686*524288 = 359754915, B = 207218831122, arrivals 228/117. -/
theorem cell18_arrivals :
    iter 228 207218831122 = 1 ∧ iter 117 1864969480097 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 207218831122 ↔ P 1864969480097 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 207218831122 ≠ iter k 1864969480097 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 686: u = 409824419 + 686*452984832 = 311157419171, B = 179226673442578, arrivals 271/233. -/
theorem cell28_arrivals :
    iter 271 179226673442578 = 1 ∧ iter 233 1613040060983201 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 179226673442578 ↔ P 1613040060983201 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 270, value 2. -/
theorem cell28_meet : iter 270 179226673442578 = iter 270 1613040060983201 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 686: [0, 6, 7, 11, 12, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 790354 ≠ iter k 7113185 ∧
    iter k 50634514 ≠ iter k 455710625 ∧
    iter k 101175058 ≠ iter k 910575521 ∧
    iter k 1619160850 ≠ iter k 14572447649 ∧
    iter k 3241176850 ≠ iter k 29170591649 ∧
    iter k 207218831122 ≠ iter k 1864969480097 :=
  ⟨cell0_never_meet k, cell6_never_meet k, cell7_never_meet k, cell11_never_meet k, cell12_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ686
