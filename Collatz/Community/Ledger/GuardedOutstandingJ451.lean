set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 451.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 451, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 451 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 451.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ451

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










/-- Cell 0 at j = 451: u = 0 + 451*2 = 902, B = 519634, arrivals 62/103. -/
theorem cell0_arrivals :
    iter 62 519634 = 1 ∧ iter 103 4676705 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 519634 ↔ P 4676705 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 519634 ≠ iter k 4676705 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 451: u = 1 + 451*4 = 1805, B = 1039762, arrivals 128/109. -/
theorem cell1_arrivals :
    iter 128 1039762 = 1 ∧ iter 109 9357857 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1039762 ↔ P 9357857 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 1039762 ≠ iter k 9357857 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 451: u = 7 + 451*8 = 3615, B = 2082322, arrivals 56/72. -/
theorem cell2_arrivals :
    iter 56 2082322 = 1 ∧ iter 72 18740897 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2082322 ↔ P 18740897 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 71, value 2. -/
theorem cell2_meet : iter 71 2082322 = iter 71 18740897 := by
  decide +kernel
/-- Cell 3 at j = 451: u = 11 + 451*16 = 7227, B = 4162834, arrivals 138/122. -/
theorem cell3_arrivals :
    iter 138 4162834 = 1 ∧ iter 122 37465505 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4162834 ↔ P 37465505 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 137, value 2. -/
theorem cell3_meet : iter 137 4162834 = iter 137 37465505 := by
  decide +kernel
/-- Cell 4 at j = 451: u = 19 + 451*32 = 14451, B = 8323858, arrivals 93/123. -/
theorem cell4_arrivals :
    iter 93 8323858 = 1 ∧ iter 123 74914721 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8323858 ↔ P 74914721 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 122, value 2. -/
theorem cell4_meet : iter 122 8323858 = iter 122 74914721 := by
  decide +kernel
/-- Cell 5 at j = 451: u = 3 + 451*64 = 28867, B = 16627474, arrivals 105/124. -/
theorem cell5_arrivals :
    iter 105 16627474 = 1 ∧ iter 124 149647265 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16627474 ↔ P 149647265 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 16627474 ≠ iter k 149647265 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 451: u = 99 + 451*128 = 57827, B = 33308434, arrivals 125/141. -/
theorem cell6_arrivals :
    iter 125 33308434 = 1 ∧ iter 141 299775905 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33308434 ↔ P 299775905 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 140, value 2. -/
theorem cell6_meet : iter 140 33308434 = iter 140 299775905 := by
  decide +kernel
/-- Cell 7 at j = 451: u = 35 + 451*256 = 115491, B = 66522898, arrivals 110/126. -/
theorem cell7_arrivals :
    iter 110 66522898 = 1 ∧ iter 126 598706081 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 66522898 ↔ P 598706081 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 125, value 2. -/
theorem cell7_meet : iter 125 66522898 = iter 125 598706081 := by
  decide +kernel
/-- Cell 8 at j = 451: u = 419 + 451*512 = 231331, B = 133246738, arrivals 135/97. -/
theorem cell8_arrivals :
    iter 135 133246738 = 1 ∧ iter 97 1199220641 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 133246738 ↔ P 1199220641 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 134, value 2. -/
theorem cell8_meet : iter 134 133246738 = iter 134 1199220641 := by
  decide +kernel
/-- Cell 9 at j = 451: u = 675 + 451*1024 = 462499, B = 266399506, arrivals 136/112. -/
theorem cell9_arrivals :
    iter 136 266399506 = 1 ∧ iter 112 2397595553 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 266399506 ↔ P 2397595553 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 135, value 2. -/
theorem cell9_meet : iter 135 266399506 = iter 135 2397595553 := by
  decide +kernel
/-- Cell 10 at j = 451: u = 163 + 451*2048 = 923811, B = 532115218, arrivals 113/202. -/
theorem cell10_arrivals :
    iter 113 532115218 = 1 ∧ iter 202 4789036961 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 532115218 ↔ P 4789036961 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 532115218 ≠ iter k 4789036961 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 451: u = 1187 + 451*4096 = 1848483, B = 1064726290, arrivals 130/168. -/
theorem cell11_arrivals :
    iter 130 1064726290 = 1 ∧ iter 168 9582536609 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1064726290 ↔ P 9582536609 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 167, value 2. -/
theorem cell11_meet : iter 167 1064726290 = iter 167 9582536609 := by
  decide +kernel
/-- Cell 12 at j = 451: u = 7331 + 451*8192 = 3701923, B = 2132307730, arrivals 82/131. -/
theorem cell12_arrivals :
    iter 82 2132307730 = 1 ∧ iter 131 19190769569 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2132307730 ↔ P 19190769569 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 2132307730 ≠ iter k 19190769569 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 451: u = 3235 + 451*16384 = 7392419, B = 4258033426, arrivals 289/102. -/
theorem cell13_arrivals :
    iter 289 4258033426 = 1 ∧ iter 102 38322300833 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4258033426 ↔ P 38322300833 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 4258033426 ≠ iter k 38322300833 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 451: u = 11427 + 451*32768 = 14789795, B = 8518922002, arrivals 117/106. -/
theorem cell14_arrivals :
    iter 117 8518922002 = 1 ∧ iter 106 76670298017 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8518922002 ↔ P 76670298017 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 8518922002 ≠ iter k 76670298017 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 451: u = 27811 + 451*131072 = 59141283, B = 34065379090, arrivals 105/105. -/
theorem cell16_arrivals :
    iter 105 34065379090 = 1 ∧ iter 105 306588411809 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34065379090 ↔ P 306588411809 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 56, value 44507. -/
theorem cell16_meet : iter 56 34065379090 = iter 56 306588411809 := by
  decide +kernel
/-- Cell 17 at j = 451: u = 224419 + 451*262144 = 118451363, B = 68227985170, arrivals 163/152. -/
theorem cell17_arrivals :
    iter 163 68227985170 = 1 ∧ iter 152 614051866529 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 68227985170 ↔ P 614051866529 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 68227985170 ≠ iter k 614051866529 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 451: u = 93347 + 451*524288 = 236547235, B = 136251207442, arrivals 137/126. -/
theorem cell18_arrivals :
    iter 137 136251207442 = 1 ∧ iter 126 1226260866977 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 136251207442 ↔ P 1226260866977 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 136251207442 ≠ iter k 1226260866977 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 451: u = 409824419 + 451*452984832 = 204705983651, B = 117910646583058, arrivals 188/318. -/
theorem cell28_arrivals :
    iter 188 117910646583058 = 1 ∧ iter 318 1061195819247521 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 117910646583058 ↔ P 1061195819247521 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 317, value 2. -/
theorem cell28_meet : iter 317 117910646583058 = iter 317 1061195819247521 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 451: [0, 1, 5, 10, 12, 13, 14, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 519634 ≠ iter k 4676705 ∧
    iter k 1039762 ≠ iter k 9357857 ∧
    iter k 16627474 ≠ iter k 149647265 ∧
    iter k 532115218 ≠ iter k 4789036961 ∧
    iter k 2132307730 ≠ iter k 19190769569 ∧
    iter k 4258033426 ≠ iter k 38322300833 ∧
    iter k 8518922002 ≠ iter k 76670298017 ∧
    iter k 68227985170 ≠ iter k 614051866529 ∧
    iter k 136251207442 ≠ iter k 1226260866977 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell5_never_meet k, cell10_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ451
