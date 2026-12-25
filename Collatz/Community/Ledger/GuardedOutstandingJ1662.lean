set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1662.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1662, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1662 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1662.  For the 11 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1662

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










/-- Cell 0 at j = 1662: u = 0 + 1662*2 = 3324, B = 1914706, arrivals 83/102. -/
theorem cell0_arrivals :
    iter 83 1914706 = 1 ∧ iter 102 17232353 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1914706 ↔ P 17232353 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1914706 ≠ iter k 17232353 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1662: u = 1 + 1662*4 = 6649, B = 3829906, arrivals 84/136. -/
theorem cell1_arrivals :
    iter 84 3829906 = 1 ∧ iter 136 34469153 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3829906 ↔ P 34469153 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 135, value 2. -/
theorem cell1_meet : iter 135 3829906 = iter 135 34469153 := by
  decide +kernel
/-- Cell 2 at j = 1662: u = 7 + 1662*8 = 13303, B = 7662610, arrivals 115/218. -/
theorem cell2_arrivals :
    iter 115 7662610 = 1 ∧ iter 218 68963489 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7662610 ↔ P 68963489 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 7662610 ≠ iter k 68963489 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1662: u = 11 + 1662*16 = 26603, B = 15323410, arrivals 154/89. -/
theorem cell3_arrivals :
    iter 154 15323410 = 1 ∧ iter 89 137910689 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15323410 ↔ P 137910689 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 15323410 ≠ iter k 137910689 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1662: u = 19 + 1662*32 = 53203, B = 30645010, arrivals 163/87. -/
theorem cell4_arrivals :
    iter 163 30645010 = 1 ∧ iter 87 275805089 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30645010 ↔ P 275805089 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 162, value 2. -/
theorem cell4_meet : iter 162 30645010 = iter 162 275805089 := by
  decide +kernel
/-- Cell 5 at j = 1662: u = 3 + 1662*64 = 106371, B = 61269778, arrivals 118/164. -/
theorem cell5_arrivals :
    iter 118 61269778 = 1 ∧ iter 164 551428001 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 61269778 ↔ P 551428001 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 163, value 2. -/
theorem cell5_meet : iter 163 61269778 = iter 163 551428001 := by
  decide +kernel
/-- Cell 6 at j = 1662: u = 99 + 1662*128 = 212835, B = 122593042, arrivals 92/127. -/
theorem cell6_arrivals :
    iter 92 122593042 = 1 ∧ iter 127 1103337377 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 122593042 ↔ P 1103337377 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 122593042 ≠ iter k 1103337377 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1662: u = 35 + 1662*256 = 425507, B = 245092114, arrivals 166/147. -/
theorem cell7_arrivals :
    iter 166 245092114 = 1 ∧ iter 147 2205829025 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 245092114 ↔ P 2205829025 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 245092114 ≠ iter k 2205829025 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 1662: u = 419 + 1662*512 = 851363, B = 490385170, arrivals 94/94. -/
theorem cell8_arrivals :
    iter 94 490385170 = 1 ∧ iter 94 4413466529 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 490385170 ↔ P 4413466529 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 55230626. -/
theorem cell8_meet : iter 19 490385170 = iter 19 4413466529 := by
  decide +kernel
/-- Cell 9 at j = 1662: u = 675 + 1662*1024 = 1702563, B = 980676370, arrivals 95/130. -/
theorem cell9_arrivals :
    iter 95 980676370 = 1 ∧ iter 130 8826087329 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 980676370 ↔ P 8826087329 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 980676370 ≠ iter k 8826087329 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1662: u = 163 + 1662*2048 = 3403939, B = 1960668946, arrivals 112/169. -/
theorem cell10_arrivals :
    iter 112 1960668946 = 1 ∧ iter 169 17646020513 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1960668946 ↔ P 17646020513 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1960668946 ≠ iter k 17646020513 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1662: u = 1187 + 1662*4096 = 6808739, B = 3921833746, arrivals 94/146. -/
theorem cell11_arrivals :
    iter 94 3921833746 = 1 ∧ iter 146 35296503713 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3921833746 ↔ P 35296503713 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 145, value 2. -/
theorem cell11_meet : iter 145 3921833746 = iter 145 35296503713 := by
  decide +kernel
/-- Cell 12 at j = 1662: u = 7331 + 1662*8192 = 13622435, B = 7846522642, arrivals 152/171. -/
theorem cell12_arrivals :
    iter 152 7846522642 = 1 ∧ iter 171 70618703777 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7846522642 ↔ P 70618703777 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 7846522642 ≠ iter k 70618703777 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1662: u = 3235 + 1662*16384 = 27233443, B = 15686463250, arrivals 153/153. -/
theorem cell13_arrivals :
    iter 153 15686463250 = 1 ∧ iter 153 141178169249 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15686463250 ↔ P 141178169249 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 117, value 12008. -/
theorem cell13_meet : iter 117 15686463250 = iter 117 141178169249 := by
  decide +kernel
/-- Cell 14 at j = 1662: u = 11427 + 1662*32768 = 54471843, B = 31375781650, arrivals 230/230. -/
theorem cell14_arrivals :
    iter 230 31375781650 = 1 ∧ iter 230 282382034849 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31375781650 ↔ P 282382034849 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 83, value 1064927. -/
theorem cell14_meet : iter 83 31375781650 = iter 83 282382034849 := by
  decide +kernel
/-- Cell 16 at j = 1662: u = 27811 + 1662*131072 = 217869475, B = 125492817682, arrivals 129/240. -/
theorem cell16_arrivals :
    iter 129 125492817682 = 1 ∧ iter 240 1129435359137 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 125492817682 ↔ P 1129435359137 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 125492817682 ≠ iter k 1129435359137 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1662: u = 224419 + 1662*262144 = 435907747, B = 251082862354, arrivals 222/222. -/
theorem cell17_arrivals :
    iter 222 251082862354 = 1 ∧ iter 222 2259745761185 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 251082862354 ↔ P 2259745761185 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 85, value 2130500. -/
theorem cell17_meet : iter 85 251082862354 = iter 85 2259745761185 := by
  decide +kernel
/-- Cell 18 at j = 1662: u = 93347 + 1662*524288 = 871460003, B = 501960961810, arrivals 139/242. -/
theorem cell18_arrivals :
    iter 139 501960961810 = 1 ∧ iter 242 4517648656289 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 501960961810 ↔ P 4517648656289 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 501960961810 ≠ iter k 4517648656289 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1662: u = 409824419 + 1662*452984832 = 753270615203, B = 433883874357010, arrivals 158/331. -/
theorem cell28_arrivals :
    iter 158 433883874357010 = 1 ∧ iter 331 3904954869213089 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 433883874357010 ↔ P 3904954869213089 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 433883874357010 ≠ iter k 3904954869213089 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 11 opposite-parity cells at j = 1662: [0, 2, 3, 6, 7, 9, 10, 12, 16, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1914706 ≠ iter k 17232353 ∧
    iter k 7662610 ≠ iter k 68963489 ∧
    iter k 15323410 ≠ iter k 137910689 ∧
    iter k 122593042 ≠ iter k 1103337377 ∧
    iter k 245092114 ≠ iter k 2205829025 ∧
    iter k 980676370 ≠ iter k 8826087329 ∧
    iter k 1960668946 ≠ iter k 17646020513 ∧
    iter k 7846522642 ≠ iter k 70618703777 ∧
    iter k 125492817682 ≠ iter k 1129435359137 ∧
    iter k 501960961810 ≠ iter k 4517648656289 ∧
    iter k 433883874357010 ≠ iter k 3904954869213089 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell3_never_meet k, cell6_never_meet k, cell7_never_meet k, cell9_never_meet k, cell10_never_meet k, cell12_never_meet k, cell16_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1662
