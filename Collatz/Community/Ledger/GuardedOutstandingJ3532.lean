set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3532.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3532, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3532 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3532.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3532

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










/-- Cell 0 at j = 3532: u = 0 + 3532*2 = 7064, B = 4068946, arrivals 141/168. -/
theorem cell0_arrivals :
    iter 141 4068946 = 1 ∧ iter 168 36620513 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4068946 ↔ P 36620513 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4068946 ≠ iter k 36620513 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3532: u = 1 + 3532*4 = 14129, B = 8138386, arrivals 123/131. -/
theorem cell1_arrivals :
    iter 123 8138386 = 1 ∧ iter 131 73245473 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8138386 ↔ P 73245473 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 130, value 2. -/
theorem cell1_meet : iter 130 8138386 = iter 130 73245473 := by
  decide +kernel
/-- Cell 2 at j = 3532: u = 7 + 3532*8 = 28263, B = 16279570, arrivals 113/189. -/
theorem cell2_arrivals :
    iter 113 16279570 = 1 ∧ iter 189 146516129 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16279570 ↔ P 146516129 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 188, value 2. -/
theorem cell2_meet : iter 188 16279570 = iter 188 146516129 := by
  decide +kernel
/-- Cell 3 at j = 3532: u = 11 + 3532*16 = 56523, B = 32557330, arrivals 217/133. -/
theorem cell3_arrivals :
    iter 217 32557330 = 1 ∧ iter 133 293015969 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32557330 ↔ P 293015969 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 216, value 2. -/
theorem cell3_meet : iter 216 32557330 = iter 216 293015969 := by
  decide +kernel
/-- Cell 4 at j = 3532: u = 19 + 3532*32 = 113043, B = 65112850, arrivals 96/96. -/
theorem cell4_arrivals :
    iter 96 65112850 = 1 ∧ iter 96 586015649 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 65112850 ↔ P 586015649 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 22, value 2750051. -/
theorem cell4_meet : iter 22 65112850 = iter 22 586015649 := by
  decide +kernel
/-- Cell 5 at j = 3532: u = 3 + 3532*64 = 226051, B = 130205458, arrivals 173/127. -/
theorem cell5_arrivals :
    iter 173 130205458 = 1 ∧ iter 127 1171849121 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 130205458 ↔ P 1171849121 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 172, value 2. -/
theorem cell5_meet : iter 172 130205458 = iter 172 1171849121 := by
  decide +kernel
/-- Cell 6 at j = 3532: u = 99 + 3532*128 = 452195, B = 260464402, arrivals 155/155. -/
theorem cell6_arrivals :
    iter 155 260464402 = 1 ∧ iter 155 2344179617 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 260464402 ↔ P 2344179617 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 54, value 110261. -/
theorem cell6_meet : iter 54 260464402 = iter 54 2344179617 := by
  decide +kernel
/-- Cell 7 at j = 3532: u = 35 + 3532*256 = 904227, B = 520834834, arrivals 164/164. -/
theorem cell7_arrivals :
    iter 164 520834834 = 1 ∧ iter 164 4687513505 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 520834834 ↔ P 4687513505 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 52142294. -/
theorem cell7_meet : iter 16 520834834 = iter 16 4687513505 := by
  decide +kernel
/-- Cell 8 at j = 3532: u = 419 + 3532*512 = 1808803, B = 1041870610, arrivals 157/119. -/
theorem cell8_arrivals :
    iter 157 1041870610 = 1 ∧ iter 119 9376835489 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1041870610 ↔ P 9376835489 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 156, value 2. -/
theorem cell8_meet : iter 156 1041870610 = iter 156 9376835489 := by
  decide +kernel
/-- Cell 9 at j = 3532: u = 675 + 3532*1024 = 3617443, B = 2083647250, arrivals 101/101. -/
theorem cell9_arrivals :
    iter 101 2083647250 = 1 ∧ iter 101 18752825249 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2083647250 ↔ P 18752825249 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 79, value 173. -/
theorem cell9_meet : iter 79 2083647250 = iter 79 18752825249 := by
  decide +kernel
/-- Cell 10 at j = 3532: u = 163 + 3532*2048 = 7233699, B = 4166610706, arrivals 167/243. -/
theorem cell10_arrivals :
    iter 167 4166610706 = 1 ∧ iter 243 37499496353 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4166610706 ↔ P 37499496353 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 242, value 2. -/
theorem cell10_meet : iter 242 4166610706 = iter 242 37499496353 := by
  decide +kernel
/-- Cell 11 at j = 3532: u = 1187 + 3532*4096 = 14468259, B = 8333717266, arrivals 95/152. -/
theorem cell11_arrivals :
    iter 95 8333717266 = 1 ∧ iter 152 75003455393 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8333717266 ↔ P 75003455393 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 8333717266 ≠ iter k 75003455393 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3532: u = 7331 + 3532*8192 = 28941475, B = 16670289682, arrivals 153/169. -/
theorem cell12_arrivals :
    iter 153 16670289682 = 1 ∧ iter 169 150032607137 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16670289682 ↔ P 150032607137 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 168, value 2. -/
theorem cell12_meet : iter 168 16670289682 = iter 168 150032607137 := by
  decide +kernel
/-- Cell 13 at j = 3532: u = 3235 + 3532*16384 = 57871523, B = 33333997330, arrivals 265/157. -/
theorem cell13_arrivals :
    iter 265 33333997330 = 1 ∧ iter 157 300005975969 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33333997330 ↔ P 300005975969 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 264, value 2. -/
theorem cell13_meet : iter 264 33333997330 = iter 264 300005975969 := by
  decide +kernel
/-- Cell 14 at j = 3532: u = 11427 + 3532*32768 = 115748003, B = 66670849810, arrivals 182/155. -/
theorem cell14_arrivals :
    iter 182 66670849810 = 1 ∧ iter 155 600037648289 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 66670849810 ↔ P 600037648289 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 66670849810 ≠ iter k 600037648289 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3532: u = 27811 + 3532*131072 = 462974115, B = 266673090322, arrivals 165/268. -/
theorem cell16_arrivals :
    iter 165 266673090322 = 1 ∧ iter 268 2400057812897 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 266673090322 ↔ P 2400057812897 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 266673090322 ≠ iter k 2400057812897 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3532: u = 224419 + 3532*262144 = 926117027, B = 533443407634, arrivals 158/147. -/
theorem cell17_arrivals :
    iter 158 533443407634 = 1 ∧ iter 147 4800990668705 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 533443407634 ↔ P 4800990668705 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 533443407634 ≠ iter k 4800990668705 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3532: u = 93347 + 3532*524288 = 1851878563, B = 1066682052370, arrivals 270/270. -/
theorem cell18_arrivals :
    iter 270 1066682052370 = 1 ∧ iter 270 9600138471329 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1066682052370 ↔ P 9600138471329 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 81, value 595955. -/
theorem cell18_meet : iter 81 1066682052370 = iter 81 9600138471329 := by
  decide +kernel
/-- Cell 28 at j = 3532: u = 409824419 + 3532*452984832 = 1600352251043, B = 921802896600850, arrivals 202/180. -/
theorem cell28_arrivals :
    iter 202 921802896600850 = 1 ∧ iter 180 8296226069407649 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 921802896600850 ↔ P 8296226069407649 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 201, value 2. -/
theorem cell28_meet : iter 201 921802896600850 = iter 201 8296226069407649 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 3532: [0, 11, 14, 16, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4068946 ≠ iter k 36620513 ∧
    iter k 8333717266 ≠ iter k 75003455393 ∧
    iter k 66670849810 ≠ iter k 600037648289 ∧
    iter k 266673090322 ≠ iter k 2400057812897 ∧
    iter k 533443407634 ≠ iter k 4800990668705 :=
  ⟨cell0_never_meet k, cell11_never_meet k, cell14_never_meet k, cell16_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ3532
