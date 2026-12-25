set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1562.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1562, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1562 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1562.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1562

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










/-- Cell 0 at j = 1562: u = 0 + 1562*2 = 3124, B = 1799506, arrivals 97/113. -/
theorem cell0_arrivals :
    iter 97 1799506 = 1 ∧ iter 113 16195553 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1799506 ↔ P 16195553 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 112, value 2. -/
theorem cell0_meet : iter 112 1799506 = iter 112 16195553 := by
  decide +kernel
/-- Cell 1 at j = 1562: u = 1 + 1562*4 = 6249, B = 3599506, arrivals 125/106. -/
theorem cell1_arrivals :
    iter 125 3599506 = 1 ∧ iter 106 32395553 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3599506 ↔ P 32395553 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 3599506 ≠ iter k 32395553 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1562: u = 7 + 1562*8 = 12503, B = 7201810, arrivals 126/134. -/
theorem cell2_arrivals :
    iter 126 7201810 = 1 ∧ iter 134 64816289 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7201810 ↔ P 64816289 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 133, value 2. -/
theorem cell2_meet : iter 133 7201810 = iter 133 64816289 := by
  decide +kernel
/-- Cell 3 at j = 1562: u = 11 + 1562*16 = 25003, B = 14401810, arrivals 200/200. -/
theorem cell3_arrivals :
    iter 200 14401810 = 1 ∧ iter 200 129616289 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14401810 ↔ P 129616289 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 135, value 16292. -/
theorem cell3_meet : iter 135 14401810 = iter 135 129616289 := by
  decide +kernel
/-- Cell 4 at j = 1562: u = 19 + 1562*32 = 50003, B = 28801810, arrivals 239/82. -/
theorem cell4_arrivals :
    iter 239 28801810 = 1 ∧ iter 82 259216289 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28801810 ↔ P 259216289 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 28801810 ≠ iter k 259216289 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1562: u = 3 + 1562*64 = 99971, B = 57583378, arrivals 240/102. -/
theorem cell5_arrivals :
    iter 240 57583378 = 1 ∧ iter 102 518250401 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 57583378 ↔ P 518250401 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 239, value 2. -/
theorem cell5_meet : iter 239 57583378 = iter 239 518250401 := by
  decide +kernel
/-- Cell 6 at j = 1562: u = 99 + 1562*128 = 200035, B = 115220242, arrivals 176/119. -/
theorem cell6_arrivals :
    iter 176 115220242 = 1 ∧ iter 119 1036982177 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 115220242 ↔ P 1036982177 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 115220242 ≠ iter k 1036982177 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1562: u = 35 + 1562*256 = 399907, B = 230346514, arrivals 120/185. -/
theorem cell7_arrivals :
    iter 120 230346514 = 1 ∧ iter 185 2073118625 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 230346514 ↔ P 2073118625 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 230346514 ≠ iter k 2073118625 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 1562: u = 419 + 1562*512 = 800163, B = 460893970, arrivals 235/205. -/
theorem cell8_arrivals :
    iter 235 460893970 = 1 ∧ iter 205 4148045729 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 460893970 ↔ P 4148045729 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 234, value 2. -/
theorem cell8_meet : iter 234 460893970 = iter 234 4148045729 := by
  decide +kernel
/-- Cell 9 at j = 1562: u = 675 + 1562*1024 = 1600163, B = 921693970, arrivals 87/103. -/
theorem cell9_arrivals :
    iter 87 921693970 = 1 ∧ iter 103 8295245729 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 921693970 ↔ P 8295245729 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 102, value 2. -/
theorem cell9_meet : iter 102 921693970 = iter 102 8295245729 := by
  decide +kernel
/-- Cell 10 at j = 1562: u = 163 + 1562*2048 = 3199139, B = 1842704146, arrivals 153/153. -/
theorem cell10_arrivals :
    iter 153 1842704146 = 1 ∧ iter 153 16584337313 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1842704146 ↔ P 16584337313 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 83, value 6950. -/
theorem cell10_meet : iter 83 1842704146 = iter 83 16584337313 := by
  decide +kernel
/-- Cell 11 at j = 1562: u = 1187 + 1562*4096 = 6399139, B = 3685904146, arrivals 108/116. -/
theorem cell11_arrivals :
    iter 108 3685904146 = 1 ∧ iter 116 33173137313 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3685904146 ↔ P 33173137313 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 115, value 2. -/
theorem cell11_meet : iter 115 3685904146 = iter 115 33173137313 := by
  decide +kernel
/-- Cell 12 at j = 1562: u = 7331 + 1562*8192 = 12803235, B = 7374663442, arrivals 144/174. -/
theorem cell12_arrivals :
    iter 144 7374663442 = 1 ∧ iter 174 66371970977 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7374663442 ↔ P 66371970977 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 173, value 2. -/
theorem cell12_meet : iter 173 7374663442 = iter 173 66371970977 := by
  decide +kernel
/-- Cell 13 at j = 1562: u = 3235 + 1562*16384 = 25595043, B = 14742744850, arrivals 159/175. -/
theorem cell13_arrivals :
    iter 159 14742744850 = 1 ∧ iter 175 132684703649 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14742744850 ↔ P 132684703649 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 174, value 2. -/
theorem cell13_meet : iter 174 14742744850 = iter 174 132684703649 := by
  decide +kernel
/-- Cell 14 at j = 1562: u = 11427 + 1562*32768 = 51195043, B = 29488344850, arrivals 176/276. -/
theorem cell14_arrivals :
    iter 176 29488344850 = 1 ∧ iter 276 265395103649 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29488344850 ↔ P 265395103649 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 275, value 2. -/
theorem cell14_meet : iter 275 29488344850 = iter 275 265395103649 := by
  decide +kernel
/-- Cell 16 at j = 1562: u = 27811 + 1562*131072 = 204762275, B = 117943070482, arrivals 110/251. -/
theorem cell16_arrivals :
    iter 110 117943070482 = 1 ∧ iter 251 1061487634337 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 117943070482 ↔ P 1061487634337 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 117943070482 ≠ iter k 1061487634337 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1562: u = 224419 + 1562*262144 = 409693347, B = 235983367954, arrivals 114/355. -/
theorem cell17_arrivals :
    iter 114 235983367954 = 1 ∧ iter 355 2123850311585 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 235983367954 ↔ P 2123850311585 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 235983367954 ≠ iter k 2123850311585 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1562: u = 93347 + 1562*524288 = 819031203, B = 471761973010, arrivals 131/180. -/
theorem cell18_arrivals :
    iter 131 471761973010 = 1 ∧ iter 180 4245857757089 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 471761973010 ↔ P 4245857757089 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 471761973010 ≠ iter k 4245857757089 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1562: u = 409824419 + 1562*452984832 = 707972132003, B = 407791948033810, arrivals 220/220. -/
theorem cell28_arrivals :
    iter 220 407791948033810 = 1 ∧ iter 220 3670127532304289 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 407791948033810 ↔ P 3670127532304289 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 78, value 1822664207. -/
theorem cell28_meet : iter 78 407791948033810 = iter 78 3670127532304289 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 1562: [1, 4, 6, 7, 16, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3599506 ≠ iter k 32395553 ∧
    iter k 28801810 ≠ iter k 259216289 ∧
    iter k 115220242 ≠ iter k 1036982177 ∧
    iter k 230346514 ≠ iter k 2073118625 ∧
    iter k 117943070482 ≠ iter k 1061487634337 ∧
    iter k 235983367954 ≠ iter k 2123850311585 ∧
    iter k 471761973010 ≠ iter k 4245857757089 :=
  ⟨cell1_never_meet k, cell4_never_meet k, cell6_never_meet k, cell7_never_meet k, cell16_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1562
