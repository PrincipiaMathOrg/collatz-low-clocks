set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1713.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1713, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1713 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1713.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1713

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










/-- Cell 0 at j = 1713: u = 0 + 1713*2 = 3426, B = 1973458, arrivals 113/186. -/
theorem cell0_arrivals :
    iter 113 1973458 = 1 ∧ iter 186 17761121 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1973458 ↔ P 17761121 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1973458 ≠ iter k 17761121 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1713: u = 1 + 1713*4 = 6853, B = 3947410, arrivals 114/84. -/
theorem cell1_arrivals :
    iter 114 3947410 = 1 ∧ iter 84 35526689 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3947410 ↔ P 35526689 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 113, value 2. -/
theorem cell1_meet : iter 113 3947410 = iter 113 35526689 := by
  decide +kernel
/-- Cell 2 at j = 1713: u = 7 + 1713*8 = 13711, B = 7897618, arrivals 131/115. -/
theorem cell2_arrivals :
    iter 131 7897618 = 1 ∧ iter 115 71078561 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7897618 ↔ P 71078561 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 130, value 2. -/
theorem cell2_meet : iter 130 7897618 = iter 130 71078561 := by
  decide +kernel
/-- Cell 3 at j = 1713: u = 11 + 1713*16 = 27419, B = 15793426, arrivals 86/89. -/
theorem cell3_arrivals :
    iter 86 15793426 = 1 ∧ iter 89 142140833 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15793426 ↔ P 142140833 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 15793426 ≠ iter k 142140833 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1713: u = 19 + 1713*32 = 54835, B = 31585042, arrivals 87/117. -/
theorem cell4_arrivals :
    iter 87 31585042 = 1 ∧ iter 117 284265377 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31585042 ↔ P 284265377 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 116, value 2. -/
theorem cell4_meet : iter 116 31585042 = iter 116 284265377 := by
  decide +kernel
/-- Cell 5 at j = 1713: u = 3 + 1713*64 = 109635, B = 63149842, arrivals 118/118. -/
theorem cell5_arrivals :
    iter 118 63149842 = 1 ∧ iter 118 568348577 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 63149842 ↔ P 568348577 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 23, value 12002141. -/
theorem cell5_meet : iter 23 63149842 = iter 23 568348577 := by
  decide +kernel
/-- Cell 6 at j = 1713: u = 99 + 1713*128 = 219363, B = 126353170, arrivals 211/211. -/
theorem cell6_arrivals :
    iter 211 126353170 = 1 ∧ iter 211 1137178529 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 126353170 ↔ P 1137178529 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 29, value 91179857. -/
theorem cell6_meet : iter 29 126353170 = iter 29 1137178529 := by
  decide +kernel
/-- Cell 7 at j = 1713: u = 35 + 1713*256 = 438563, B = 252612370, arrivals 109/109. -/
theorem cell7_arrivals :
    iter 109 252612370 = 1 ∧ iter 109 2273511329 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 252612370 ↔ P 2273511329 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 37934642. -/
theorem cell7_meet : iter 17 252612370 = iter 17 2273511329 := by
  decide +kernel
/-- Cell 8 at j = 1713: u = 419 + 1713*512 = 877475, B = 505425682, arrivals 221/221. -/
theorem cell8_arrivals :
    iter 221 505425682 = 1 ∧ iter 221 4548831137 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 505425682 ↔ P 4548831137 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 21, value 42693446. -/
theorem cell8_meet : iter 21 505425682 = iter 21 4548831137 := by
  decide +kernel
/-- Cell 9 at j = 1713: u = 675 + 1713*1024 = 1754787, B = 1010757394, arrivals 122/122. -/
theorem cell9_arrivals :
    iter 122 1010757394 = 1 ∧ iter 122 9096816545 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1010757394 ↔ P 9096816545 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 22, value 42689477. -/
theorem cell9_meet : iter 22 1010757394 = iter 22 9096816545 := by
  decide +kernel
/-- Cell 10 at j = 1713: u = 163 + 1713*2048 = 3508387, B = 2020830994, arrivals 112/364. -/
theorem cell10_arrivals :
    iter 112 2020830994 = 1 ∧ iter 364 18187478945 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2020830994 ↔ P 18187478945 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 363, value 2. -/
theorem cell10_meet : iter 363 2020830994 = iter 363 18187478945 := by
  decide +kernel
/-- Cell 11 at j = 1713: u = 1187 + 1713*4096 = 7017635, B = 4042157842, arrivals 113/170. -/
theorem cell11_arrivals :
    iter 113 4042157842 = 1 ∧ iter 170 36379420577 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4042157842 ↔ P 36379420577 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 4042157842 ≠ iter k 36379420577 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1713: u = 7331 + 1713*8192 = 14040227, B = 8087170834, arrivals 141/95. -/
theorem cell12_arrivals :
    iter 141 8087170834 = 1 ∧ iter 95 72784537505 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8087170834 ↔ P 72784537505 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 140, value 2. -/
theorem cell12_meet : iter 140 8087170834 = iter 140 72784537505 := by
  decide +kernel
/-- Cell 13 at j = 1713: u = 3235 + 1713*16384 = 28069027, B = 16167759634, arrivals 161/161. -/
theorem cell13_arrivals :
    iter 161 16167759634 = 1 ∧ iter 161 145509836705 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16167759634 ↔ P 145509836705 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 145, value 74. -/
theorem cell13_meet : iter 145 16167759634 = iter 145 145509836705 := by
  decide +kernel
/-- Cell 14 at j = 1713: u = 11427 + 1713*32768 = 56143011, B = 32338374418, arrivals 111/257. -/
theorem cell14_arrivals :
    iter 111 32338374418 = 1 ∧ iter 257 291045369761 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32338374418 ↔ P 291045369761 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 256, value 2. -/
theorem cell14_meet : iter 256 32338374418 = iter 256 291045369761 := by
  decide +kernel
/-- Cell 16 at j = 1713: u = 27811 + 1713*131072 = 224554147, B = 129343188754, arrivals 175/113. -/
theorem cell16_arrivals :
    iter 175 129343188754 = 1 ∧ iter 113 1164088698785 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 129343188754 ↔ P 1164088698785 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 174, value 2. -/
theorem cell16_meet : iter 174 129343188754 = iter 174 1164088698785 := by
  decide +kernel
/-- Cell 17 at j = 1713: u = 224419 + 1713*262144 = 449277091, B = 258783604498, arrivals 103/130. -/
theorem cell17_arrivals :
    iter 103 258783604498 = 1 ∧ iter 130 2329052440481 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 258783604498 ↔ P 2329052440481 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 258783604498 ≠ iter k 2329052440481 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1713: u = 93347 + 1713*524288 = 898198691, B = 517362446098, arrivals 115/115. -/
theorem cell18_arrivals :
    iter 115 517362446098 = 1 ∧ iter 115 4656262014881 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 517362446098 ↔ P 4656262014881 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 58, value 4562552. -/
theorem cell18_meet : iter 58 517362446098 = iter 58 4656262014881 := by
  decide +kernel
/-- Cell 28 at j = 1713: u = 409824419 + 1713*452984832 = 776372841635, B = 447190756781842, arrivals 155/155. -/
theorem cell28_arrivals :
    iter 155 447190756781842 = 1 ∧ iter 155 4024716811036577 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 447190756781842 ↔ P 4024716811036577 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 40, value 157570740767. -/
theorem cell28_meet : iter 40 447190756781842 = iter 40 4024716811036577 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 1713: [0, 3, 11, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1973458 ≠ iter k 17761121 ∧
    iter k 15793426 ≠ iter k 142140833 ∧
    iter k 4042157842 ≠ iter k 36379420577 ∧
    iter k 258783604498 ≠ iter k 2329052440481 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell11_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ1713
