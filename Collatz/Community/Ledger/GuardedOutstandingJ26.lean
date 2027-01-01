set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 26.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 26, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 26 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 26.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ26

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










/-- Cell 0 at j = 26: u = 0 + 26*2 = 52, B = 30034, arrivals 134/129. -/
theorem cell0_arrivals :
    iter 134 30034 = 1 ∧ iter 129 270305 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30034 ↔ P 270305 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 30034 ≠ iter k 270305 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 26: u = 1 + 26*4 = 105, B = 60562, arrivals 108/108. -/
theorem cell1_arrivals :
    iter 108 60562 = 1 ∧ iter 108 545057 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 60562 ↔ P 545057 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 45, value 1460. -/
theorem cell1_meet : iter 45 60562 = iter 45 545057 := by
  decide +kernel
/-- Cell 2 at j = 26: u = 7 + 26*8 = 215, B = 123922, arrivals 98/201. -/
theorem cell2_arrivals :
    iter 98 123922 = 1 ∧ iter 201 1115297 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 123922 ↔ P 1115297 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 123922 ≠ iter k 1115297 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 26: u = 11 + 26*16 = 427, B = 246034, arrivals 72/91. -/
theorem cell3_arrivals :
    iter 72 246034 = 1 ∧ iter 91 2214305 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 246034 ↔ P 2214305 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 246034 ≠ iter k 2214305 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 26: u = 19 + 26*32 = 851, B = 490258, arrivals 119/119. -/
theorem cell4_arrivals :
    iter 119 490258 = 1 ∧ iter 119 4412321 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 490258 ↔ P 4412321 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 53, value 47. -/
theorem cell4_meet : iter 53 490258 = iter 53 4412321 := by
  decide +kernel
/-- Cell 5 at j = 26: u = 3 + 26*64 = 1667, B = 960274, arrivals 66/150. -/
theorem cell5_arrivals :
    iter 66 960274 = 1 ∧ iter 150 8642465 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 960274 ↔ P 8642465 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 149, value 2. -/
theorem cell5_meet : iter 149 960274 = iter 149 8642465 := by
  decide +kernel
/-- Cell 6 at j = 26: u = 99 + 26*128 = 3427, B = 1974034, arrivals 83/159. -/
theorem cell6_arrivals :
    iter 83 1974034 = 1 ∧ iter 159 17766305 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1974034 ↔ P 17766305 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 158, value 2. -/
theorem cell6_meet : iter 158 1974034 = iter 158 17766305 := by
  decide +kernel
/-- Cell 7 at j = 26: u = 35 + 26*256 = 6691, B = 3854098, arrivals 103/103. -/
theorem cell7_arrivals :
    iter 103 3854098 = 1 ∧ iter 103 34686881 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3854098 ↔ P 34686881 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 38, value 48890. -/
theorem cell7_meet : iter 38 3854098 = iter 38 34686881 := by
  decide +kernel
/-- Cell 8 at j = 26: u = 419 + 26*512 = 13731, B = 7909138, arrivals 272/115. -/
theorem cell8_arrivals :
    iter 272 7909138 = 1 ∧ iter 115 71182241 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7909138 ↔ P 71182241 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 7909138 ≠ iter k 71182241 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 26: u = 675 + 26*1024 = 27299, B = 15724306, arrivals 116/116. -/
theorem cell9_arrivals :
    iter 116 15724306 = 1 ∧ iter 116 141518753 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15724306 ↔ P 141518753 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 70, value 668. -/
theorem cell9_meet : iter 70 15724306 = iter 70 141518753 := by
  decide +kernel
/-- Cell 10 at j = 26: u = 163 + 26*2048 = 53411, B = 30764818, arrivals 125/71. -/
theorem cell10_arrivals :
    iter 125 30764818 = 1 ∧ iter 71 276883361 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30764818 ↔ P 276883361 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 124, value 2. -/
theorem cell10_meet : iter 124 30764818 = iter 124 276883361 := by
  decide +kernel
/-- Cell 11 at j = 26: u = 1187 + 26*4096 = 107683, B = 62025490, arrivals 72/107. -/
theorem cell11_arrivals :
    iter 72 62025490 = 1 ∧ iter 107 558229409 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 62025490 ↔ P 558229409 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 62025490 ≠ iter k 558229409 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 26: u = 7331 + 26*8192 = 220323, B = 126906130, arrivals 73/119. -/
theorem cell12_arrivals :
    iter 73 126906130 = 1 ∧ iter 119 1142155169 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 126906130 ↔ P 1142155169 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 118, value 2. -/
theorem cell12_meet : iter 118 126906130 = iter 118 1142155169 := by
  decide +kernel
/-- Cell 13 at j = 26: u = 3235 + 26*16384 = 429219, B = 247230226, arrivals 90/166. -/
theorem cell13_arrivals :
    iter 90 247230226 = 1 ∧ iter 166 2225072033 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 247230226 ↔ P 2225072033 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 165, value 2. -/
theorem cell13_meet : iter 165 247230226 = iter 165 2225072033 := by
  decide +kernel
/-- Cell 14 at j = 26: u = 11427 + 26*32768 = 863395, B = 497315602, arrivals 148/110. -/
theorem cell14_arrivals :
    iter 148 497315602 = 1 ∧ iter 110 4475840417 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 497315602 ↔ P 4475840417 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 147, value 2. -/
theorem cell14_meet : iter 147 497315602 = iter 147 4475840417 := by
  decide +kernel
/-- Cell 16 at j = 26: u = 27811 + 26*131072 = 3435683, B = 1978953490, arrivals 131/150. -/
theorem cell16_arrivals :
    iter 131 1978953490 = 1 ∧ iter 150 17810581409 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1978953490 ↔ P 17810581409 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 1978953490 ≠ iter k 17810581409 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 26: u = 224419 + 26*262144 = 7040163, B = 4055133970, arrivals 94/94. -/
theorem cell17_arrivals :
    iter 94 4055133970 = 1 ∧ iter 94 36496205729 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4055133970 ↔ P 36496205729 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 84, value 11. -/
theorem cell17_meet : iter 84 4055133970 = iter 84 36496205729 := by
  decide +kernel
/-- Cell 18 at j = 26: u = 93347 + 26*524288 = 13724835, B = 7905505042, arrivals 163/144. -/
theorem cell18_arrivals :
    iter 163 7905505042 = 1 ∧ iter 144 71149545377 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7905505042 ↔ P 71149545377 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 7905505042 ≠ iter k 71149545377 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 26: u = 409824419 + 26*452984832 = 12187430051, B = 7019959709458, arrivals 119/233. -/
theorem cell28_arrivals :
    iter 119 7019959709458 = 1 ∧ iter 233 63179637385121 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7019959709458 ↔ P 63179637385121 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 232, value 2. -/
theorem cell28_meet : iter 232 7019959709458 = iter 232 63179637385121 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 26: [0, 2, 3, 8, 11, 16, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 30034 ≠ iter k 270305 ∧
    iter k 123922 ≠ iter k 1115297 ∧
    iter k 246034 ≠ iter k 2214305 ∧
    iter k 7909138 ≠ iter k 71182241 ∧
    iter k 62025490 ≠ iter k 558229409 ∧
    iter k 1978953490 ≠ iter k 17810581409 ∧
    iter k 7905505042 ≠ iter k 71149545377 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell3_never_meet k, cell8_never_meet k, cell11_never_meet k, cell16_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ26
