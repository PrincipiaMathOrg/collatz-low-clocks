set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2562.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2562, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2562 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2562.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2562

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










/-- Cell 0 at j = 2562: u = 0 + 2562*2 = 5124, B = 2951506, arrivals 96/112. -/
theorem cell0_arrivals :
    iter 96 2951506 = 1 ∧ iter 112 26563553 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2951506 ↔ P 26563553 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 111, value 2. -/
theorem cell0_meet : iter 111 2951506 = iter 111 26563553 := by
  decide +kernel
/-- Cell 1 at j = 2562: u = 1 + 2562*4 = 10249, B = 5903506, arrivals 121/75. -/
theorem cell1_arrivals :
    iter 121 5903506 = 1 ∧ iter 75 53131553 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5903506 ↔ P 53131553 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 120, value 2. -/
theorem cell1_meet : iter 120 5903506 = iter 120 53131553 := by
  decide +kernel
/-- Cell 2 at j = 2562: u = 7 + 2562*8 = 20503, B = 11809810, arrivals 76/179. -/
theorem cell2_arrivals :
    iter 76 11809810 = 1 ∧ iter 179 106288289 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11809810 ↔ P 106288289 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 11809810 ≠ iter k 106288289 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2562: u = 11 + 2562*16 = 41003, B = 23617810, arrivals 131/115. -/
theorem cell3_arrivals :
    iter 131 23617810 = 1 ∧ iter 115 212560289 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23617810 ↔ P 212560289 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 130, value 2. -/
theorem cell3_meet : iter 130 23617810 = iter 130 212560289 := by
  decide +kernel
/-- Cell 4 at j = 2562: u = 19 + 2562*32 = 82003, B = 47233810, arrivals 86/162. -/
theorem cell4_arrivals :
    iter 86 47233810 = 1 ∧ iter 162 425104289 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 47233810 ↔ P 425104289 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 161, value 2. -/
theorem cell4_meet : iter 161 47233810 = iter 161 425104289 := by
  decide +kernel
/-- Cell 5 at j = 2562: u = 3 + 2562*64 = 163971, B = 94447378, arrivals 101/190. -/
theorem cell5_arrivals :
    iter 101 94447378 = 1 ∧ iter 190 850026401 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 94447378 ↔ P 850026401 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 94447378 ≠ iter k 850026401 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2562: u = 99 + 2562*128 = 328035, B = 188948242, arrivals 102/80. -/
theorem cell6_arrivals :
    iter 102 188948242 = 1 ∧ iter 80 1700534177 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 188948242 ↔ P 1700534177 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 101, value 2. -/
theorem cell6_meet : iter 101 188948242 = iter 101 1700534177 := by
  decide +kernel
/-- Cell 7 at j = 2562: u = 35 + 2562*256 = 655907, B = 377802514, arrivals 119/81. -/
theorem cell7_arrivals :
    iter 119 377802514 = 1 ∧ iter 81 3400222625 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 377802514 ↔ P 3400222625 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 118, value 2. -/
theorem cell7_meet : iter 118 377802514 = iter 118 3400222625 := by
  decide +kernel
/-- Cell 8 at j = 2562: u = 419 + 2562*512 = 1312163, B = 755805970, arrivals 193/193. -/
theorem cell8_arrivals :
    iter 193 755805970 = 1 ∧ iter 193 6802253729 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 755805970 ↔ P 6802253729 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 109, value 1829. -/
theorem cell8_meet : iter 109 755805970 = iter 109 6802253729 := by
  decide +kernel
/-- Cell 9 at j = 2562: u = 675 + 2562*1024 = 2624163, B = 1511517970, arrivals 140/140. -/
theorem cell9_arrivals :
    iter 140 1511517970 = 1 ∧ iter 140 13603661729 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1511517970 ↔ P 13603661729 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 97, value 1664075. -/
theorem cell9_meet : iter 97 1511517970 = iter 97 13603661729 := by
  decide +kernel
/-- Cell 10 at j = 2562: u = 163 + 2562*2048 = 5247139, B = 3022352146, arrivals 106/195. -/
theorem cell10_arrivals :
    iter 106 3022352146 = 1 ∧ iter 195 27201169313 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3022352146 ↔ P 27201169313 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3022352146 ≠ iter k 27201169313 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2562: u = 1187 + 2562*4096 = 10495139, B = 6045200146, arrivals 85/142. -/
theorem cell11_arrivals :
    iter 85 6045200146 = 1 ∧ iter 142 54406801313 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6045200146 ↔ P 54406801313 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 6045200146 ≠ iter k 54406801313 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2562: u = 7331 + 2562*8192 = 20995235, B = 12093255442, arrivals 108/170. -/
theorem cell12_arrivals :
    iter 108 12093255442 = 1 ∧ iter 170 108839298977 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12093255442 ↔ P 108839298977 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 169, value 2. -/
theorem cell12_meet : iter 169 12093255442 = iter 169 108839298977 := by
  decide +kernel
/-- Cell 13 at j = 2562: u = 3235 + 2562*16384 = 41979043, B = 24179928850, arrivals 179/109. -/
theorem cell13_arrivals :
    iter 179 24179928850 = 1 ∧ iter 109 217619359649 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24179928850 ↔ P 217619359649 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 178, value 2. -/
theorem cell13_meet : iter 178 24179928850 = iter 178 217619359649 := by
  decide +kernel
/-- Cell 14 at j = 2562: u = 11427 + 2562*32768 = 83963043, B = 48362712850, arrivals 126/218. -/
theorem cell14_arrivals :
    iter 126 48362712850 = 1 ∧ iter 218 435264415649 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 48362712850 ↔ P 435264415649 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 217, value 2. -/
theorem cell14_meet : iter 217 48362712850 = iter 217 435264415649 := by
  decide +kernel
/-- Cell 16 at j = 2562: u = 27811 + 2562*131072 = 335834275, B = 193440542482, arrivals 90/90. -/
theorem cell16_arrivals :
    iter 90 193440542482 = 1 ∧ iter 90 1740964882337 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 193440542482 ↔ P 1740964882337 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 30, value 287226128. -/
theorem cell16_meet : iter 30 193440542482 = iter 30 1740964882337 := by
  decide +kernel
/-- Cell 17 at j = 2562: u = 224419 + 2562*262144 = 671837347, B = 386978311954, arrivals 145/137. -/
theorem cell17_arrivals :
    iter 145 386978311954 = 1 ∧ iter 137 3482804807585 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 386978311954 ↔ P 3482804807585 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 144, value 2. -/
theorem cell17_meet : iter 144 386978311954 = iter 144 3482804807585 := by
  decide +kernel
/-- Cell 18 at j = 2562: u = 93347 + 2562*524288 = 1343319203, B = 773751861010, arrivals 149/198. -/
theorem cell18_arrivals :
    iter 149 773751861010 = 1 ∧ iter 198 6963766749089 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 773751861010 ↔ P 6963766749089 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 773751861010 ≠ iter k 6963766749089 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2562: u = 409824419 + 2562*452984832 = 1160956964003, B = 668711211265810, arrivals 303/303. -/
theorem cell28_arrivals :
    iter 303 668711211265810 = 1 ∧ iter 303 6018400901392289 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 668711211265810 ↔ P 6018400901392289 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 65, value 33586831640. -/
theorem cell28_meet : iter 65 668711211265810 = iter 65 6018400901392289 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 2562: [2, 5, 10, 11, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 11809810 ≠ iter k 106288289 ∧
    iter k 94447378 ≠ iter k 850026401 ∧
    iter k 3022352146 ≠ iter k 27201169313 ∧
    iter k 6045200146 ≠ iter k 54406801313 ∧
    iter k 773751861010 ≠ iter k 6963766749089 :=
  ⟨cell2_never_meet k, cell5_never_meet k, cell10_never_meet k, cell11_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2562
