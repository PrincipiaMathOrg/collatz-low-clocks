set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3857.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3857, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3857 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3857.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3857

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










/-- Cell 0 at j = 3857: u = 0 + 3857*2 = 7714, B = 4443346, arrivals 184/184. -/
theorem cell0_arrivals :
    iter 184 4443346 = 1 ∧ iter 184 39990113 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4443346 ↔ P 39990113 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 25, value 211124. -/
theorem cell0_meet : iter 25 4443346 = iter 25 39990113 := by
  decide +kernel
/-- Cell 1 at j = 3857: u = 1 + 3857*4 = 15429, B = 8887186, arrivals 112/85. -/
theorem cell1_arrivals :
    iter 112 8887186 = 1 ∧ iter 85 79984673 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8887186 ↔ P 79984673 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 8887186 ≠ iter k 79984673 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3857: u = 7 + 3857*8 = 30863, B = 17777170, arrivals 113/148. -/
theorem cell2_arrivals :
    iter 113 17777170 = 1 ∧ iter 148 159994529 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17777170 ↔ P 159994529 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 17777170 ≠ iter k 159994529 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3857: u = 11 + 3857*16 = 61723, B = 35552530, arrivals 84/114. -/
theorem cell3_arrivals :
    iter 84 35552530 = 1 ∧ iter 114 319972769 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35552530 ↔ P 319972769 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 113, value 2. -/
theorem cell3_meet : iter 113 35552530 = iter 113 319972769 := by
  decide +kernel
/-- Cell 4 at j = 3857: u = 19 + 3857*32 = 123443, B = 71103250, arrivals 169/85. -/
theorem cell4_arrivals :
    iter 169 71103250 = 1 ∧ iter 85 639929249 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 71103250 ↔ P 639929249 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 168, value 2. -/
theorem cell4_meet : iter 168 71103250 = iter 168 639929249 := by
  decide +kernel
/-- Cell 5 at j = 3857: u = 3 + 3857*64 = 246851, B = 142186258, arrivals 208/86. -/
theorem cell5_arrivals :
    iter 208 142186258 = 1 ∧ iter 86 1279676321 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 142186258 ↔ P 1279676321 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 207, value 2. -/
theorem cell5_meet : iter 207 142186258 = iter 207 1279676321 := by
  decide +kernel
/-- Cell 6 at j = 3857: u = 99 + 3857*128 = 493795, B = 284426002, arrivals 133/87. -/
theorem cell6_arrivals :
    iter 133 284426002 = 1 ∧ iter 87 2559834017 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 284426002 ↔ P 2559834017 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 132, value 2. -/
theorem cell6_meet : iter 132 284426002 = iter 132 2559834017 := by
  decide +kernel
/-- Cell 7 at j = 3857: u = 35 + 3857*256 = 987427, B = 568758034, arrivals 91/91. -/
theorem cell7_arrivals :
    iter 91 568758034 = 1 ∧ iter 91 5118822305 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 568758034 ↔ P 5118822305 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 85410038. -/
theorem cell7_meet : iter 17 568758034 = iter 17 5118822305 := by
  decide +kernel
/-- Cell 8 at j = 3857: u = 419 + 3857*512 = 1975203, B = 1137717010, arrivals 135/135. -/
theorem cell8_arrivals :
    iter 135 1137717010 = 1 ∧ iter 135 10239453089 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1137717010 ↔ P 10239453089 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 29, value 10135892. -/
theorem cell8_meet : iter 29 1137717010 = iter 29 10239453089 := by
  decide +kernel
/-- Cell 9 at j = 3857: u = 675 + 3857*1024 = 3950243, B = 2275340050, arrivals 104/90. -/
theorem cell9_arrivals :
    iter 104 2275340050 = 1 ∧ iter 90 20478060449 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2275340050 ↔ P 20478060449 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 103, value 2. -/
theorem cell9_meet : iter 103 2275340050 = iter 103 20478060449 := by
  decide +kernel
/-- Cell 10 at j = 3857: u = 163 + 3857*2048 = 7899299, B = 4549996306, arrivals 91/121. -/
theorem cell10_arrivals :
    iter 91 4549996306 = 1 ∧ iter 121 40949966753 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4549996306 ↔ P 40949966753 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 120, value 2. -/
theorem cell10_meet : iter 120 4549996306 = iter 120 40949966753 := by
  decide +kernel
/-- Cell 11 at j = 3857: u = 1187 + 3857*4096 = 15799459, B = 9100488466, arrivals 95/157. -/
theorem cell11_arrivals :
    iter 95 9100488466 = 1 ∧ iter 157 81904396193 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9100488466 ↔ P 81904396193 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 156, value 2. -/
theorem cell11_meet : iter 156 9100488466 = iter 156 81904396193 := by
  decide +kernel
/-- Cell 12 at j = 3857: u = 7331 + 3857*8192 = 31603875, B = 18203832082, arrivals 177/107. -/
theorem cell12_arrivals :
    iter 177 18203832082 = 1 ∧ iter 107 163834488737 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18203832082 ↔ P 163834488737 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 176, value 2. -/
theorem cell12_meet : iter 176 18203832082 = iter 176 163834488737 := by
  decide +kernel
/-- Cell 13 at j = 3857: u = 3235 + 3857*16384 = 63196323, B = 36401082130, arrivals 159/108. -/
theorem cell13_arrivals :
    iter 159 36401082130 = 1 ∧ iter 108 327609739169 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36401082130 ↔ P 327609739169 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 36401082130 ≠ iter k 327609739169 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3857: u = 11427 + 3857*32768 = 126397603, B = 72805019410, arrivals 125/125. -/
theorem cell14_arrivals :
    iter 125 72805019410 = 1 ∧ iter 125 655245174689 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 72805019410 ↔ P 655245174689 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 119, value 20. -/
theorem cell14_meet : iter 119 72805019410 = iter 119 655245174689 := by
  decide +kernel
/-- Cell 16 at j = 3857: u = 27811 + 3857*131072 = 505572515, B = 291209768722, arrivals 311/100. -/
theorem cell16_arrivals :
    iter 311 291209768722 = 1 ∧ iter 100 2620887918497 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 291209768722 ↔ P 2620887918497 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 291209768722 ≠ iter k 2620887918497 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3857: u = 224419 + 3857*262144 = 1011313827, B = 582516764434, arrivals 201/144. -/
theorem cell17_arrivals :
    iter 201 582516764434 = 1 ∧ iter 144 5242650879905 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 582516764434 ↔ P 5242650879905 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 582516764434 ≠ iter k 5242650879905 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3857: u = 93347 + 3857*524288 = 2022272163, B = 1164828765970, arrivals 213/213. -/
theorem cell18_arrivals :
    iter 213 1164828765970 = 1 ∧ iter 213 10483458893729 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1164828765970 ↔ P 10483458893729 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 120, value 3009008. -/
theorem cell18_meet : iter 120 1164828765970 = iter 120 10483458893729 := by
  decide +kernel
/-- Cell 28 at j = 3857: u = 409824419 + 3857*452984832 = 1747572321443, B = 1006601657151250, arrivals 188/245. -/
theorem cell28_arrivals :
    iter 188 1006601657151250 = 1 ∧ iter 245 9059414914361249 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1006601657151250 ↔ P 9059414914361249 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 1006601657151250 ≠ iter k 9059414914361249 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 6 opposite-parity cells at j = 3857: [1, 2, 13, 16, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 8887186 ≠ iter k 79984673 ∧
    iter k 17777170 ≠ iter k 159994529 ∧
    iter k 36401082130 ≠ iter k 327609739169 ∧
    iter k 291209768722 ≠ iter k 2620887918497 ∧
    iter k 582516764434 ≠ iter k 5242650879905 ∧
    iter k 1006601657151250 ≠ iter k 9059414914361249 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell13_never_meet k, cell16_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3857
