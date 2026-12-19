set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 52.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 52, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 52 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 52.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ52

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










/-- Cell 0 at j = 52: u = 0 + 52*2 = 104, B = 59986, arrivals 46/78. -/
theorem cell0_arrivals :
    iter 46 59986 = 1 ∧ iter 78 539873 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 59986 ↔ P 539873 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 77, value 2. -/
theorem cell0_meet : iter 77 59986 = iter 77 539873 := by
  decide +kernel
/-- Cell 1 at j = 52: u = 1 + 52*4 = 209, B = 120466, arrivals 79/36. -/
theorem cell1_arrivals :
    iter 79 120466 = 1 ∧ iter 36 1084193 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 120466 ↔ P 1084193 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 120466 ≠ iter k 1084193 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 52: u = 7 + 52*8 = 423, B = 243730, arrivals 118/99. -/
theorem cell2_arrivals :
    iter 118 243730 = 1 ∧ iter 99 2193569 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 243730 ↔ P 2193569 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 243730 ≠ iter k 2193569 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 52: u = 11 + 52*16 = 843, B = 485650, arrivals 138/130. -/
theorem cell3_arrivals :
    iter 138 485650 = 1 ∧ iter 130 4370849 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 485650 ↔ P 4370849 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 137, value 2. -/
theorem cell3_meet : iter 137 485650 = iter 137 4370849 := by
  decide +kernel
/-- Cell 4 at j = 52: u = 19 + 52*32 = 1683, B = 969490, arrivals 101/101. -/
theorem cell4_arrivals :
    iter 101 969490 = 1 ∧ iter 101 8725409 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 969490 ↔ P 8725409 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 25, value 15356. -/
theorem cell4_meet : iter 25 969490 = iter 25 8725409 := by
  decide +kernel
/-- Cell 5 at j = 52: u = 3 + 52*64 = 3331, B = 1918738, arrivals 140/75. -/
theorem cell5_arrivals :
    iter 140 1918738 = 1 ∧ iter 75 17268641 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1918738 ↔ P 17268641 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 1918738 ≠ iter k 17268641 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 52: u = 99 + 52*128 = 6755, B = 3890962, arrivals 95/141. -/
theorem cell6_arrivals :
    iter 95 3890962 = 1 ∧ iter 141 35018657 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3890962 ↔ P 35018657 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 140, value 2. -/
theorem cell6_meet : iter 140 3890962 = iter 140 35018657 := by
  decide +kernel
/-- Cell 7 at j = 52: u = 35 + 52*256 = 13347, B = 7687954, arrivals 115/115. -/
theorem cell7_arrivals :
    iter 115 7687954 = 1 ∧ iter 115 69191585 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7687954 ↔ P 69191585 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 769664. -/
theorem cell7_meet : iter 16 7687954 = iter 16 69191585 := by
  decide +kernel
/-- Cell 8 at j = 52: u = 419 + 52*512 = 27043, B = 15576850, arrivals 135/124. -/
theorem cell8_arrivals :
    iter 135 15576850 = 1 ∧ iter 124 140191649 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15576850 ↔ P 140191649 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 15576850 ≠ iter k 140191649 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 52: u = 675 + 52*1024 = 53923, B = 31059730, arrivals 136/98. -/
theorem cell9_arrivals :
    iter 136 31059730 = 1 ∧ iter 98 279537569 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31059730 ↔ P 279537569 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 135, value 2. -/
theorem cell9_meet : iter 135 31059730 = iter 135 279537569 := by
  decide +kernel
/-- Cell 10 at j = 52: u = 163 + 52*2048 = 106659, B = 61435666, arrivals 80/229. -/
theorem cell10_arrivals :
    iter 80 61435666 = 1 ∧ iter 229 552920993 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 61435666 ↔ P 552920993 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 61435666 ≠ iter k 552920993 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 52: u = 1187 + 52*4096 = 214179, B = 123367186, arrivals 119/119. -/
theorem cell11_arrivals :
    iter 119 123367186 = 1 ∧ iter 119 1110304673 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 123367186 ↔ P 1110304673 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 24, value 1302608. -/
theorem cell11_meet : iter 24 123367186 = iter 24 1110304673 := by
  decide +kernel
/-- Cell 12 at j = 52: u = 7331 + 52*8192 = 433315, B = 249589522, arrivals 109/155. -/
theorem cell12_arrivals :
    iter 109 249589522 = 1 ∧ iter 155 2246305697 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 249589522 ↔ P 2246305697 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 154, value 2. -/
theorem cell12_meet : iter 154 249589522 = iter 154 2246305697 := by
  decide +kernel
/-- Cell 13 at j = 52: u = 3235 + 52*16384 = 855203, B = 492597010, arrivals 148/129. -/
theorem cell13_arrivals :
    iter 148 492597010 = 1 ∧ iter 129 4433373089 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 492597010 ↔ P 4433373089 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 492597010 ≠ iter k 4433373089 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 52: u = 11427 + 52*32768 = 1715363, B = 988049170, arrivals 149/149. -/
theorem cell14_arrivals :
    iter 149 988049170 = 1 ∧ iter 149 8892442529 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 988049170 ↔ P 8892442529 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 42, value 261110. -/
theorem cell14_meet : iter 42 988049170 = iter 42 8892442529 := by
  decide +kernel
/-- Cell 16 at j = 52: u = 27811 + 52*131072 = 6843555, B = 3941887762, arrivals 97/151. -/
theorem cell16_arrivals :
    iter 97 3941887762 = 1 ∧ iter 151 35476989857 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3941887762 ↔ P 35476989857 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 150, value 2. -/
theorem cell16_meet : iter 150 3941887762 = iter 150 35476989857 := by
  decide +kernel
/-- Cell 17 at j = 52: u = 224419 + 52*262144 = 13855907, B = 7981002514, arrivals 152/114. -/
theorem cell17_arrivals :
    iter 152 7981002514 = 1 ∧ iter 114 71829022625 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7981002514 ↔ P 71829022625 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 151, value 2. -/
theorem cell17_meet : iter 151 7981002514 = iter 151 71829022625 := by
  decide +kernel
/-- Cell 18 at j = 52: u = 93347 + 52*524288 = 27356323, B = 15757242130, arrivals 153/172. -/
theorem cell18_arrivals :
    iter 153 15757242130 = 1 ∧ iter 172 141815179169 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15757242130 ↔ P 141815179169 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 15757242130 ≠ iter k 141815179169 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 52: u = 409824419 + 52*452984832 = 23965035683, B = 13803860553490, arrivals 204/250. -/
theorem cell28_arrivals :
    iter 204 13803860553490 = 1 ∧ iter 250 124234744981409 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13803860553490 ↔ P 124234744981409 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 249, value 2. -/
theorem cell28_meet : iter 249 13803860553490 = iter 249 124234744981409 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 52: [1, 2, 5, 8, 10, 13, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 120466 ≠ iter k 1084193 ∧
    iter k 243730 ≠ iter k 2193569 ∧
    iter k 1918738 ≠ iter k 17268641 ∧
    iter k 15576850 ≠ iter k 140191649 ∧
    iter k 61435666 ≠ iter k 552920993 ∧
    iter k 492597010 ≠ iter k 4433373089 ∧
    iter k 15757242130 ≠ iter k 141815179169 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell5_never_meet k, cell8_never_meet k, cell10_never_meet k, cell13_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ52
