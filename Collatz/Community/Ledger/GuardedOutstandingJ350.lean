set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 350.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 350, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 350 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 350.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ350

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










/-- Cell 0 at j = 350: u = 0 + 350*2 = 700, B = 403282, arrivals 79/52. -/
theorem cell0_arrivals :
    iter 79 403282 = 1 ∧ iter 52 3629537 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 403282 ↔ P 3629537 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 403282 ≠ iter k 3629537 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 350: u = 1 + 350*4 = 1401, B = 807058, arrivals 53/53. -/
theorem cell1_arrivals :
    iter 53 807058 = 1 ∧ iter 53 7263521 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 807058 ↔ P 7263521 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 38, value 3413. -/
theorem cell1_meet : iter 38 807058 = iter 38 7263521 := by
  decide +kernel
/-- Cell 2 at j = 350: u = 7 + 350*8 = 2807, B = 1616914, arrivals 108/116. -/
theorem cell2_arrivals :
    iter 108 1616914 = 1 ∧ iter 116 14552225 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1616914 ↔ P 14552225 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 115, value 2. -/
theorem cell2_meet : iter 115 1616914 = iter 115 14552225 := by
  decide +kernel
/-- Cell 3 at j = 350: u = 11 + 350*16 = 5611, B = 3232018, arrivals 147/136. -/
theorem cell3_arrivals :
    iter 147 3232018 = 1 ∧ iter 136 29088161 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3232018 ↔ P 29088161 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 3232018 ≠ iter k 29088161 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 350: u = 19 + 350*32 = 11219, B = 6462226, arrivals 80/118. -/
theorem cell4_arrivals :
    iter 80 6462226 = 1 ∧ iter 118 58160033 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6462226 ↔ P 58160033 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 117, value 2. -/
theorem cell4_meet : iter 117 6462226 = iter 117 58160033 := by
  decide +kernel
/-- Cell 5 at j = 350: u = 3 + 350*64 = 22403, B = 12904210, arrivals 81/84. -/
theorem cell5_arrivals :
    iter 81 12904210 = 1 ∧ iter 84 116137889 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12904210 ↔ P 116137889 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 12904210 ≠ iter k 116137889 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 350: u = 99 + 350*128 = 44899, B = 25861906, arrivals 82/85. -/
theorem cell6_arrivals :
    iter 82 25861906 = 1 ∧ iter 85 232757153 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25861906 ↔ P 232757153 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 25861906 ≠ iter k 232757153 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 350: u = 35 + 350*256 = 89635, B = 51629842, arrivals 159/159. -/
theorem cell7_arrivals :
    iter 159 51629842 = 1 ∧ iter 159 464668577 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 51629842 ↔ P 464668577 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 37, value 145538. -/
theorem cell7_meet : iter 37 51629842 = iter 37 464668577 := by
  decide +kernel
/-- Cell 8 at j = 350: u = 419 + 350*512 = 179619, B = 103460626, arrivals 160/160. -/
theorem cell8_arrivals :
    iter 160 103460626 = 1 ∧ iter 160 931145633 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 103460626 ↔ P 931145633 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 11652464. -/
theorem cell8_meet : iter 19 103460626 = iter 19 931145633 := by
  decide +kernel
/-- Cell 9 at j = 350: u = 675 + 350*1024 = 359075, B = 206827282, arrivals 77/104. -/
theorem cell9_arrivals :
    iter 77 206827282 = 1 ∧ iter 104 1861445537 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 206827282 ↔ P 1861445537 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 206827282 ≠ iter k 1861445537 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 350: u = 163 + 350*2048 = 716963, B = 412970770, arrivals 135/246. -/
theorem cell10_arrivals :
    iter 135 412970770 = 1 ∧ iter 246 3716736929 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 412970770 ↔ P 3716736929 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 412970770 ≠ iter k 3716736929 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 350: u = 1187 + 350*4096 = 1434787, B = 826437394, arrivals 90/90. -/
theorem cell11_arrivals :
    iter 90 826437394 = 1 ∧ iter 90 7437936545 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 826437394 ↔ P 7437936545 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 26, value 6544631. -/
theorem cell11_meet : iter 26 826437394 = iter 26 7437936545 := by
  decide +kernel
/-- Cell 12 at j = 350: u = 7331 + 350*8192 = 2874531, B = 1655729938, arrivals 145/183. -/
theorem cell12_arrivals :
    iter 145 1655729938 = 1 ∧ iter 183 14901569441 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1655729938 ↔ P 14901569441 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 182, value 2. -/
theorem cell12_meet : iter 182 1655729938 = iter 182 14901569441 := by
  decide +kernel
/-- Cell 13 at j = 350: u = 3235 + 350*16384 = 5737635, B = 3304877842, arrivals 165/249. -/
theorem cell13_arrivals :
    iter 165 3304877842 = 1 ∧ iter 249 29743900577 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3304877842 ↔ P 29743900577 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 248, value 2. -/
theorem cell13_meet : iter 248 3304877842 = iter 248 29743900577 := by
  decide +kernel
/-- Cell 14 at j = 350: u = 11427 + 350*32768 = 11480227, B = 6612610834, arrivals 139/231. -/
theorem cell14_arrivals :
    iter 139 6612610834 = 1 ∧ iter 231 59513497505 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6612610834 ↔ P 59513497505 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 230, value 2. -/
theorem cell14_meet : iter 230 6612610834 = iter 230 59513497505 := by
  decide +kernel
/-- Cell 16 at j = 350: u = 27811 + 350*131072 = 45903011, B = 26440134418, arrivals 130/149. -/
theorem cell16_arrivals :
    iter 130 26440134418 = 1 ∧ iter 149 237961209761 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26440134418 ↔ P 237961209761 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 26440134418 ≠ iter k 237961209761 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 350: u = 224419 + 350*262144 = 91974819, B = 52977495826, arrivals 150/161. -/
theorem cell17_arrivals :
    iter 150 52977495826 = 1 ∧ iter 161 476797462433 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 52977495826 ↔ P 476797462433 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 52977495826 ≠ iter k 476797462433 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 350: u = 93347 + 350*524288 = 183594147, B = 105750228754, arrivals 151/151. -/
theorem cell18_arrivals :
    iter 151 105750228754 = 1 ∧ iter 151 951752058785 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 105750228754 ↔ P 951752058785 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 54, value 134294024. -/
theorem cell18_meet : iter 54 105750228754 = iter 54 951752058785 := by
  decide +kernel
/-- Cell 28 at j = 350: u = 409824419 + 350*452984832 = 158954515619, B = 91557800996626, arrivals 194/194. -/
theorem cell28_arrivals :
    iter 194 91557800996626 = 1 ∧ iter 194 824020208969633 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 91557800996626 ↔ P 824020208969633 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 71, value 1940035052. -/
theorem cell28_meet : iter 71 91557800996626 = iter 71 824020208969633 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 350: [0, 3, 5, 6, 9, 10, 16, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 403282 ≠ iter k 3629537 ∧
    iter k 3232018 ≠ iter k 29088161 ∧
    iter k 12904210 ≠ iter k 116137889 ∧
    iter k 25861906 ≠ iter k 232757153 ∧
    iter k 206827282 ≠ iter k 1861445537 ∧
    iter k 412970770 ≠ iter k 3716736929 ∧
    iter k 26440134418 ≠ iter k 237961209761 ∧
    iter k 52977495826 ≠ iter k 476797462433 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell5_never_meet k, cell6_never_meet k, cell9_never_meet k, cell10_never_meet k, cell16_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ350
