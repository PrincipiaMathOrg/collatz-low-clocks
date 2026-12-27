set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 564.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 564, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 564 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 564.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ564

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










/-- Cell 0 at j = 564: u = 0 + 564*2 = 1128, B = 649810, arrivals 140/83. -/
theorem cell0_arrivals :
    iter 140 649810 = 1 ∧ iter 83 5848289 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 649810 ↔ P 5848289 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 649810 ≠ iter k 5848289 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 564: u = 1 + 564*4 = 2257, B = 1300114, arrivals 65/84. -/
theorem cell1_arrivals :
    iter 65 1300114 = 1 ∧ iter 84 11701025 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1300114 ↔ P 11701025 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 1300114 ≠ iter k 11701025 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 564: u = 7 + 564*8 = 4519, B = 2603026, arrivals 88/150. -/
theorem cell2_arrivals :
    iter 88 2603026 = 1 ∧ iter 150 23427233 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2603026 ↔ P 23427233 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 149, value 2. -/
theorem cell2_meet : iter 149 2603026 = iter 149 23427233 := by
  decide +kernel
/-- Cell 3 at j = 564: u = 11 + 564*16 = 9035, B = 5204242, arrivals 89/89. -/
theorem cell3_arrivals :
    iter 89 5204242 = 1 ∧ iter 89 46838177 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5204242 ↔ P 46838177 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 72, value 497. -/
theorem cell3_meet : iter 72 5204242 = iter 72 46838177 := by
  decide +kernel
/-- Cell 4 at j = 564: u = 19 + 564*32 = 18067, B = 10406674, arrivals 125/71. -/
theorem cell4_arrivals :
    iter 125 10406674 = 1 ∧ iter 71 93660065 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10406674 ↔ P 93660065 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 124, value 2. -/
theorem cell4_meet : iter 124 10406674 = iter 124 93660065 := by
  decide +kernel
/-- Cell 5 at j = 564: u = 3 + 564*64 = 36099, B = 20793106, arrivals 256/88. -/
theorem cell5_arrivals :
    iter 256 20793106 = 1 ∧ iter 88 187137953 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20793106 ↔ P 187137953 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 255, value 2. -/
theorem cell5_meet : iter 255 20793106 = iter 255 187137953 := by
  decide +kernel
/-- Cell 6 at j = 564: u = 99 + 564*128 = 72291, B = 41639698, arrivals 154/108. -/
theorem cell6_arrivals :
    iter 154 41639698 = 1 ∧ iter 108 374757281 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 41639698 ↔ P 374757281 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 153, value 2. -/
theorem cell6_meet : iter 153 41639698 = iter 153 374757281 := by
  decide +kernel
/-- Cell 7 at j = 564: u = 35 + 564*256 = 144419, B = 83185426, arrivals 128/128. -/
theorem cell7_arrivals :
    iter 128 83185426 = 1 ∧ iter 128 748668833 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 83185426 ↔ P 748668833 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 8327936. -/
theorem cell7_meet : iter 16 83185426 = iter 16 748668833 := by
  decide +kernel
/-- Cell 8 at j = 564: u = 419 + 564*512 = 289187, B = 166571794, arrivals 156/156. -/
theorem cell8_arrivals :
    iter 156 166571794 = 1 ∧ iter 156 1499146145 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 166571794 ↔ P 1499146145 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 101, value 3827. -/
theorem cell8_meet : iter 101 166571794 = iter 101 1499146145 := by
  decide +kernel
/-- Cell 9 at j = 564: u = 675 + 564*1024 = 578211, B = 333049618, arrivals 95/125. -/
theorem cell9_arrivals :
    iter 95 333049618 = 1 ∧ iter 125 2997446561 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 333049618 ↔ P 2997446561 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 124, value 2. -/
theorem cell9_meet : iter 124 333049618 = iter 124 2997446561 := by
  decide +kernel
/-- Cell 10 at j = 564: u = 163 + 564*2048 = 1155235, B = 665415442, arrivals 112/310. -/
theorem cell10_arrivals :
    iter 112 665415442 = 1 ∧ iter 310 5988738977 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 665415442 ↔ P 5988738977 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 309, value 2. -/
theorem cell10_meet : iter 309 665415442 = iter 309 5988738977 := by
  decide +kernel
/-- Cell 11 at j = 564: u = 1187 + 564*4096 = 2311331, B = 1331326738, arrivals 78/78. -/
theorem cell11_arrivals :
    iter 78 1331326738 = 1 ∧ iter 78 11981940641 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1331326738 ↔ P 11981940641 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 24, value 14057192. -/
theorem cell11_meet : iter 24 1331326738 = iter 24 11981940641 := by
  decide +kernel
/-- Cell 12 at j = 564: u = 7331 + 564*8192 = 4627619, B = 2665508626, arrivals 160/198. -/
theorem cell12_arrivals :
    iter 160 2665508626 = 1 ∧ iter 198 23989577633 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2665508626 ↔ P 23989577633 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 197, value 2. -/
theorem cell12_meet : iter 197 2665508626 = iter 197 23989577633 := by
  decide +kernel
/-- Cell 13 at j = 564: u = 3235 + 564*16384 = 9243811, B = 5324435218, arrivals 161/191. -/
theorem cell13_arrivals :
    iter 161 5324435218 = 1 ∧ iter 191 47919916961 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5324435218 ↔ P 47919916961 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 190, value 2. -/
theorem cell13_meet : iter 190 5324435218 = iter 190 47919916961 := by
  decide +kernel
/-- Cell 14 at j = 564: u = 11427 + 564*32768 = 18492579, B = 10651725586, arrivals 154/154. -/
theorem cell14_arrivals :
    iter 154 10651725586 = 1 ∧ iter 154 95865530273 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10651725586 ↔ P 95865530273 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 35, value 13344743. -/
theorem cell14_meet : iter 35 10651725586 = iter 35 95865530273 := by
  decide +kernel
/-- Cell 16 at j = 564: u = 27811 + 564*131072 = 73952419, B = 42596593426, arrivals 194/118. -/
theorem cell16_arrivals :
    iter 194 42596593426 = 1 ∧ iter 118 383369340833 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 42596593426 ↔ P 383369340833 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 193, value 2. -/
theorem cell16_meet : iter 193 42596593426 = iter 193 383369340833 := by
  decide +kernel
/-- Cell 17 at j = 564: u = 224419 + 564*262144 = 148073635, B = 85290413842, arrivals 103/165. -/
theorem cell17_arrivals :
    iter 103 85290413842 = 1 ∧ iter 165 767613724577 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 85290413842 ↔ P 767613724577 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 164, value 2. -/
theorem cell17_meet : iter 164 85290413842 = iter 164 767613724577 := by
  decide +kernel
/-- Cell 18 at j = 564: u = 93347 + 564*524288 = 295791779, B = 170376064786, arrivals 177/120. -/
theorem cell18_arrivals :
    iter 177 170376064786 = 1 ∧ iter 120 1533384583073 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 170376064786 ↔ P 1533384583073 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 170376064786 ≠ iter k 1533384583073 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 564: u = 409824419 + 564*452984832 = 255893269667, B = 147394523328274, arrivals 255/220. -/
theorem cell28_arrivals :
    iter 255 147394523328274 = 1 ∧ iter 220 1326550709954465 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 147394523328274 ↔ P 1326550709954465 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 147394523328274 ≠ iter k 1326550709954465 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 4 opposite-parity cells at j = 564: [0, 1, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 649810 ≠ iter k 5848289 ∧
    iter k 1300114 ≠ iter k 11701025 ∧
    iter k 170376064786 ≠ iter k 1533384583073 ∧
    iter k 147394523328274 ≠ iter k 1326550709954465 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ564
