set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1162.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1162, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1162 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1162.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1162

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










/-- Cell 0 at j = 1162: u = 0 + 1162*2 = 2324, B = 1338706, arrivals 111/65. -/
theorem cell0_arrivals :
    iter 111 1338706 = 1 ∧ iter 65 12048353 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1338706 ↔ P 12048353 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 110, value 2. -/
theorem cell0_meet : iter 110 1338706 = iter 110 12048353 := by
  decide +kernel
/-- Cell 1 at j = 1162: u = 1 + 1162*4 = 4649, B = 2677906, arrivals 96/112. -/
theorem cell1_arrivals :
    iter 96 2677906 = 1 ∧ iter 112 24101153 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2677906 ↔ P 24101153 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 111, value 2. -/
theorem cell1_meet : iter 111 2677906 = iter 111 24101153 := by
  decide +kernel
/-- Cell 2 at j = 1162: u = 7 + 1162*8 = 9303, B = 5358610, arrivals 51/113. -/
theorem cell2_arrivals :
    iter 51 5358610 = 1 ∧ iter 113 48227489 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5358610 ↔ P 48227489 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 112, value 2. -/
theorem cell2_meet : iter 112 5358610 = iter 112 48227489 := by
  decide +kernel
/-- Cell 3 at j = 1162: u = 11 + 1162*16 = 18603, B = 10715410, arrivals 98/114. -/
theorem cell3_arrivals :
    iter 98 10715410 = 1 ∧ iter 114 96438689 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10715410 ↔ P 96438689 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 113, value 2. -/
theorem cell3_meet : iter 113 10715410 = iter 113 96438689 := by
  decide +kernel
/-- Cell 4 at j = 1162: u = 19 + 1162*32 = 37203, B = 21429010, arrivals 96/153. -/
theorem cell4_arrivals :
    iter 96 21429010 = 1 ∧ iter 153 192861089 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21429010 ↔ P 192861089 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 21429010 ≠ iter k 192861089 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1162: u = 3 + 1162*64 = 74371, B = 42837778, arrivals 116/127. -/
theorem cell5_arrivals :
    iter 116 42837778 = 1 ∧ iter 127 385540001 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 42837778 ↔ P 385540001 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 42837778 ≠ iter k 385540001 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1162: u = 99 + 1162*128 = 148835, B = 85729042, arrivals 147/117. -/
theorem cell6_arrivals :
    iter 147 85729042 = 1 ∧ iter 117 771561377 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 85729042 ↔ P 771561377 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 146, value 2. -/
theorem cell6_meet : iter 146 85729042 = iter 146 771561377 := by
  decide +kernel
/-- Cell 7 at j = 1162: u = 35 + 1162*256 = 297507, B = 171364114, arrivals 175/175. -/
theorem cell7_arrivals :
    iter 175 171364114 = 1 ∧ iter 175 1542277025 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 171364114 ↔ P 1542277025 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 23, value 3618794. -/
theorem cell7_meet : iter 23 171364114 = iter 23 1542277025 := by
  decide +kernel
/-- Cell 8 at j = 1162: u = 419 + 1162*512 = 595363, B = 342929170, arrivals 160/103. -/
theorem cell8_arrivals :
    iter 160 342929170 = 1 ∧ iter 103 3086362529 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 342929170 ↔ P 3086362529 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 342929170 ≠ iter k 3086362529 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1162: u = 675 + 1162*1024 = 1190563, B = 685764370, arrivals 120/158. -/
theorem cell9_arrivals :
    iter 120 685764370 = 1 ∧ iter 158 6171879329 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 685764370 ↔ P 6171879329 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 157, value 2. -/
theorem cell9_meet : iter 157 685764370 = iter 157 6171879329 := by
  decide +kernel
/-- Cell 10 at j = 1162: u = 163 + 1162*2048 = 2379939, B = 1370844946, arrivals 121/94. -/
theorem cell10_arrivals :
    iter 121 1370844946 = 1 ∧ iter 94 12337604513 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1370844946 ↔ P 12337604513 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1370844946 ≠ iter k 12337604513 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1162: u = 1187 + 1162*4096 = 4760739, B = 2742185746, arrivals 290/141. -/
theorem cell11_arrivals :
    iter 290 2742185746 = 1 ∧ iter 141 24679671713 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2742185746 ↔ P 24679671713 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 2742185746 ≠ iter k 24679671713 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1162: u = 7331 + 1162*8192 = 9526435, B = 5487226642, arrivals 107/180. -/
theorem cell12_arrivals :
    iter 107 5487226642 = 1 ∧ iter 180 49385039777 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5487226642 ↔ P 49385039777 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 5487226642 ≠ iter k 49385039777 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1162: u = 3235 + 1162*16384 = 19041443, B = 10967871250, arrivals 124/162. -/
theorem cell13_arrivals :
    iter 124 10967871250 = 1 ∧ iter 162 98710841249 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10967871250 ↔ P 98710841249 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 161, value 2. -/
theorem cell13_meet : iter 161 10967871250 = iter 161 98710841249 := by
  decide +kernel
/-- Cell 14 at j = 1162: u = 11427 + 1162*32768 = 38087843, B = 21938597650, arrivals 182/93. -/
theorem cell14_arrivals :
    iter 182 21938597650 = 1 ∧ iter 93 197447378849 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21938597650 ↔ P 197447378849 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 21938597650 ≠ iter k 197447378849 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1162: u = 27811 + 1162*131072 = 152333475, B = 87744081682, arrivals 184/184. -/
theorem cell16_arrivals :
    iter 184 87744081682 = 1 ∧ iter 184 789696735137 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 87744081682 ↔ P 789696735137 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 37, value 82445951. -/
theorem cell16_meet : iter 37 87744081682 = iter 37 789696735137 := by
  decide +kernel
/-- Cell 17 at j = 1162: u = 224419 + 1162*262144 = 304835747, B = 175585390354, arrivals 147/128. -/
theorem cell17_arrivals :
    iter 147 175585390354 = 1 ∧ iter 128 1580268513185 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 175585390354 ↔ P 1580268513185 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 175585390354 ≠ iter k 1580268513185 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1162: u = 93347 + 1162*524288 = 609316003, B = 350966017810, arrivals 167/216. -/
theorem cell18_arrivals :
    iter 167 350966017810 = 1 ∧ iter 216 3158694160289 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 350966017810 ↔ P 3158694160289 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 350966017810 ≠ iter k 3158694160289 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1162: u = 409824419 + 1162*452984832 = 526778199203, B = 303424242741010, arrivals 237/237. -/
theorem cell28_arrivals :
    iter 237 303424242741010 = 1 ∧ iter 237 2730818184669089 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 303424242741010 ↔ P 2730818184669089 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 92, value 543085733. -/
theorem cell28_meet : iter 92 303424242741010 = iter 92 2730818184669089 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 1162: [4, 5, 8, 10, 11, 12, 14, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 21429010 ≠ iter k 192861089 ∧
    iter k 42837778 ≠ iter k 385540001 ∧
    iter k 342929170 ≠ iter k 3086362529 ∧
    iter k 1370844946 ≠ iter k 12337604513 ∧
    iter k 2742185746 ≠ iter k 24679671713 ∧
    iter k 5487226642 ≠ iter k 49385039777 ∧
    iter k 21938597650 ≠ iter k 197447378849 ∧
    iter k 175585390354 ≠ iter k 1580268513185 ∧
    iter k 350966017810 ≠ iter k 3158694160289 :=
  ⟨cell4_never_meet k, cell5_never_meet k, cell8_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell14_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1162
