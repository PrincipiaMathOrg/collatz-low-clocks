set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3650.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3650, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3650 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3650.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3650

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










/-- Cell 0 at j = 3650: u = 0 + 3650*2 = 7300, B = 4204882, arrivals 92/73. -/
theorem cell0_arrivals :
    iter 92 4204882 = 1 ∧ iter 73 37843937 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4204882 ↔ P 37843937 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4204882 ≠ iter k 37843937 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3650: u = 1 + 3650*4 = 14601, B = 8410258, arrivals 74/93. -/
theorem cell1_arrivals :
    iter 74 8410258 = 1 ∧ iter 93 75692321 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8410258 ↔ P 75692321 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 8410258 ≠ iter k 75692321 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3650: u = 7 + 3650*8 = 29207, B = 16823314, arrivals 75/105. -/
theorem cell2_arrivals :
    iter 75 16823314 = 1 ∧ iter 105 151409825 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16823314 ↔ P 151409825 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 104, value 2. -/
theorem cell2_meet : iter 104 16823314 = iter 104 151409825 := by
  decide +kernel
/-- Cell 3 at j = 3650: u = 11 + 3650*16 = 58411, B = 33644818, arrivals 160/106. -/
theorem cell3_arrivals :
    iter 160 33644818 = 1 ∧ iter 106 302803361 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33644818 ↔ P 302803361 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 159, value 2. -/
theorem cell3_meet : iter 159 33644818 = iter 159 302803361 := by
  decide +kernel
/-- Cell 4 at j = 3650: u = 19 + 3650*32 = 116819, B = 67287826, arrivals 107/175. -/
theorem cell4_arrivals :
    iter 107 67287826 = 1 ∧ iter 175 605590433 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 67287826 ↔ P 605590433 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 174, value 2. -/
theorem cell4_meet : iter 174 67287826 = iter 174 605590433 := by
  decide +kernel
/-- Cell 5 at j = 3650: u = 3 + 3650*64 = 233603, B = 134555410, arrivals 162/162. -/
theorem cell5_arrivals :
    iter 162 134555410 = 1 ∧ iter 162 1210998689 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 134555410 ↔ P 1210998689 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 26, value 9590006. -/
theorem cell5_meet : iter 26 134555410 = iter 26 1210998689 := by
  decide +kernel
/-- Cell 6 at j = 3650: u = 99 + 3650*128 = 467299, B = 269164306, arrivals 266/109. -/
theorem cell6_arrivals :
    iter 266 269164306 = 1 ∧ iter 109 2422478753 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 269164306 ↔ P 2422478753 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 269164306 ≠ iter k 2422478753 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3650: u = 35 + 3650*256 = 934435, B = 538234642, arrivals 126/118. -/
theorem cell7_arrivals :
    iter 126 538234642 = 1 ∧ iter 118 4844111777 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 538234642 ↔ P 4844111777 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 125, value 2. -/
theorem cell7_meet : iter 125 538234642 = iter 125 4844111777 := by
  decide +kernel
/-- Cell 8 at j = 3650: u = 419 + 3650*512 = 1869219, B = 1076670226, arrivals 165/95. -/
theorem cell8_arrivals :
    iter 165 1076670226 = 1 ∧ iter 95 9690032033 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1076670226 ↔ P 9690032033 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 164, value 2. -/
theorem cell8_meet : iter 164 1076670226 = iter 164 9690032033 := by
  decide +kernel
/-- Cell 9 at j = 3650: u = 675 + 3650*1024 = 3738275, B = 2153246482, arrivals 128/128. -/
theorem cell9_arrivals :
    iter 128 2153246482 = 1 ∧ iter 128 19379218337 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2153246482 ↔ P 19379218337 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 56, value 6152501. -/
theorem cell9_meet : iter 56 2153246482 = iter 56 19379218337 := by
  decide +kernel
/-- Cell 10 at j = 3650: u = 163 + 3650*2048 = 7475363, B = 4305809170, arrivals 113/140. -/
theorem cell10_arrivals :
    iter 113 4305809170 = 1 ∧ iter 140 38752282529 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4305809170 ↔ P 38752282529 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4305809170 ≠ iter k 38752282529 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3650: u = 1187 + 3650*4096 = 14951587, B = 8612114194, arrivals 206/141. -/
theorem cell11_arrivals :
    iter 206 8612114194 = 1 ∧ iter 141 77509027745 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8612114194 ↔ P 77509027745 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 8612114194 ≠ iter k 77509027745 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3650: u = 7331 + 3650*8192 = 29908131, B = 17227083538, arrivals 131/142. -/
theorem cell12_arrivals :
    iter 131 17227083538 = 1 ∧ iter 142 155043751841 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17227083538 ↔ P 155043751841 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 17227083538 ≠ iter k 155043751841 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3650: u = 3235 + 3650*16384 = 59804835, B = 34447585042, arrivals 132/143. -/
theorem cell13_arrivals :
    iter 132 34447585042 = 1 ∧ iter 143 310028265377 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34447585042 ↔ P 310028265377 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 34447585042 ≠ iter k 310028265377 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3650: u = 11427 + 3650*32768 = 119614627, B = 68898025234, arrivals 185/133. -/
theorem cell14_arrivals :
    iter 185 68898025234 = 1 ∧ iter 133 620082227105 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 68898025234 ↔ P 620082227105 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 184, value 2. -/
theorem cell14_meet : iter 184 68898025234 = iter 184 620082227105 := by
  decide +kernel
/-- Cell 16 at j = 3650: u = 27811 + 3650*131072 = 478440611, B = 275581792018, arrivals 187/187. -/
theorem cell16_arrivals :
    iter 187 275581792018 = 1 ∧ iter 187 2480236128161 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 275581792018 ↔ P 2480236128161 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 43, value 327723104. -/
theorem cell16_meet : iter 43 275581792018 = iter 43 2480236128161 := by
  decide +kernel
/-- Cell 17 at j = 3650: u = 224419 + 3650*262144 = 957050019, B = 551260811026, arrivals 109/212. -/
theorem cell17_arrivals :
    iter 109 551260811026 = 1 ∧ iter 212 4961347299233 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 551260811026 ↔ P 4961347299233 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 551260811026 ≠ iter k 4961347299233 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3650: u = 93347 + 3650*524288 = 1913744547, B = 1102316859154, arrivals 148/373. -/
theorem cell18_arrivals :
    iter 148 1102316859154 = 1 ∧ iter 373 9920851732385 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1102316859154 ↔ P 9920851732385 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1102316859154 ≠ iter k 9920851732385 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3650: u = 409824419 + 3650*452984832 = 1653804461219, B = 952591369662226, arrivals 210/210. -/
theorem cell28_arrivals :
    iter 210 952591369662226 = 1 ∧ iter 210 8573322326960033 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 952591369662226 ↔ P 8573322326960033 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 57, value 151214006999. -/
theorem cell28_meet : iter 57 952591369662226 = iter 57 8573322326960033 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 3650: [0, 1, 6, 10, 11, 12, 13, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4204882 ≠ iter k 37843937 ∧
    iter k 8410258 ≠ iter k 75692321 ∧
    iter k 269164306 ≠ iter k 2422478753 ∧
    iter k 4305809170 ≠ iter k 38752282529 ∧
    iter k 8612114194 ≠ iter k 77509027745 ∧
    iter k 17227083538 ≠ iter k 155043751841 ∧
    iter k 34447585042 ≠ iter k 310028265377 ∧
    iter k 551260811026 ≠ iter k 4961347299233 ∧
    iter k 1102316859154 ≠ iter k 9920851732385 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell6_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3650
