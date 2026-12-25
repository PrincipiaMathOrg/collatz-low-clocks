set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1420.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1420, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1420 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1420.  For the 3 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1420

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










/-- Cell 0 at j = 1420: u = 0 + 1420*2 = 2840, B = 1635922, arrivals 135/97. -/
theorem cell0_arrivals :
    iter 135 1635922 = 1 ∧ iter 97 14723297 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1635922 ↔ P 14723297 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 134, value 2. -/
theorem cell0_meet : iter 134 1635922 = iter 134 14723297 := by
  decide +kernel
/-- Cell 1 at j = 1420: u = 1 + 1420*4 = 5681, B = 3272338, arrivals 98/128. -/
theorem cell1_arrivals :
    iter 98 3272338 = 1 ∧ iter 128 29451041 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3272338 ↔ P 29451041 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 127, value 2. -/
theorem cell1_meet : iter 127 3272338 = iter 127 29451041 := by
  decide +kernel
/-- Cell 2 at j = 1420: u = 7 + 1420*8 = 11367, B = 6547474, arrivals 99/175. -/
theorem cell2_arrivals :
    iter 99 6547474 = 1 ∧ iter 175 58927265 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6547474 ↔ P 58927265 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 174, value 2. -/
theorem cell2_meet : iter 174 6547474 = iter 174 58927265 := by
  decide +kernel
/-- Cell 3 at j = 1420: u = 11 + 1420*16 = 22731, B = 13093138, arrivals 241/241. -/
theorem cell3_arrivals :
    iter 241 13093138 = 1 ∧ iter 241 117838241 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13093138 ↔ P 117838241 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 53, value 8080823. -/
theorem cell3_meet : iter 53 13093138 = iter 53 117838241 := by
  decide +kernel
/-- Cell 4 at j = 1420: u = 19 + 1420*32 = 45459, B = 26184466, arrivals 101/177. -/
theorem cell4_arrivals :
    iter 101 26184466 = 1 ∧ iter 177 235660193 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26184466 ↔ P 235660193 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 176, value 2. -/
theorem cell4_meet : iter 176 26184466 = iter 176 235660193 := by
  decide +kernel
/-- Cell 5 at j = 1420: u = 3 + 1420*64 = 90883, B = 52348690, arrivals 75/75. -/
theorem cell5_arrivals :
    iter 75 52348690 = 1 ∧ iter 75 471138209 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 52348690 ↔ P 471138209 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 28, value 310916. -/
theorem cell5_meet : iter 28 52348690 = iter 28 471138209 := by
  decide +kernel
/-- Cell 6 at j = 1420: u = 99 + 1420*128 = 181859, B = 104750866, arrivals 179/179. -/
theorem cell6_arrivals :
    iter 179 104750866 = 1 ∧ iter 179 942757793 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 104750866 ↔ P 942757793 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 20, value 5898890. -/
theorem cell6_meet : iter 20 104750866 = iter 20 942757793 := by
  decide +kernel
/-- Cell 7 at j = 1420: u = 35 + 1420*256 = 363555, B = 209407762, arrivals 104/104. -/
theorem cell7_arrivals :
    iter 104 209407762 = 1 ∧ iter 104 1884669857 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 209407762 ↔ P 1884669857 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 20964422. -/
theorem cell7_meet : iter 16 209407762 = iter 16 1884669857 := by
  decide +kernel
/-- Cell 8 at j = 1420: u = 419 + 1420*512 = 727459, B = 419016466, arrivals 208/162. -/
theorem cell8_arrivals :
    iter 208 419016466 = 1 ∧ iter 162 3771148193 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 419016466 ↔ P 3771148193 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 207, value 2. -/
theorem cell8_meet : iter 207 419016466 = iter 207 3771148193 := by
  decide +kernel
/-- Cell 9 at j = 1420: u = 675 + 1420*1024 = 1454755, B = 837938962, arrivals 190/106. -/
theorem cell9_arrivals :
    iter 190 837938962 = 1 ∧ iter 106 7541450657 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 837938962 ↔ P 7541450657 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 189, value 2. -/
theorem cell9_meet : iter 189 837938962 = iter 189 7541450657 := by
  decide +kernel
/-- Cell 10 at j = 1420: u = 163 + 1420*2048 = 2908323, B = 1675194130, arrivals 145/107. -/
theorem cell10_arrivals :
    iter 145 1675194130 = 1 ∧ iter 107 15076747169 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1675194130 ↔ P 15076747169 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 144, value 2. -/
theorem cell10_meet : iter 144 1675194130 = iter 144 15076747169 := by
  decide +kernel
/-- Cell 11 at j = 1420: u = 1187 + 1420*4096 = 5817507, B = 3350884114, arrivals 108/230. -/
theorem cell11_arrivals :
    iter 108 3350884114 = 1 ∧ iter 230 30157957025 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3350884114 ↔ P 30157957025 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 229, value 2. -/
theorem cell11_meet : iter 229 3350884114 = iter 229 30157957025 := by
  decide +kernel
/-- Cell 12 at j = 1420: u = 7331 + 1420*8192 = 11639971, B = 6704623378, arrivals 185/185. -/
theorem cell12_arrivals :
    iter 185 6704623378 = 1 ∧ iter 185 60341610401 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6704623378 ↔ P 60341610401 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 125, value 182. -/
theorem cell12_meet : iter 125 6704623378 = iter 125 60341610401 := by
  decide +kernel
/-- Cell 13 at j = 1420: u = 3235 + 1420*16384 = 23268515, B = 13402664722, arrivals 140/392. -/
theorem cell13_arrivals :
    iter 140 13402664722 = 1 ∧ iter 392 120623982497 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13402664722 ↔ P 120623982497 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 391, value 2. -/
theorem cell13_meet : iter 391 13402664722 = iter 391 120623982497 := by
  decide +kernel
/-- Cell 14 at j = 1420: u = 11427 + 1420*32768 = 46541987, B = 26808184594, arrivals 149/233. -/
theorem cell14_arrivals :
    iter 149 26808184594 = 1 ∧ iter 233 241273661345 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26808184594 ↔ P 241273661345 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 232, value 2. -/
theorem cell14_meet : iter 232 26808184594 = iter 232 241273661345 := by
  decide +kernel
/-- Cell 16 at j = 1420: u = 27811 + 1420*131072 = 186150051, B = 107222429458, arrivals 273/273. -/
theorem cell16_arrivals :
    iter 273 107222429458 = 1 ∧ iter 273 965001865121 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 107222429458 ↔ P 965001865121 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 61, value 9574004. -/
theorem cell16_meet : iter 61 107222429458 = iter 61 965001865121 := by
  decide +kernel
/-- Cell 17 at j = 1420: u = 224419 + 1420*262144 = 372468899, B = 214542085906, arrivals 236/255. -/
theorem cell17_arrivals :
    iter 236 214542085906 = 1 ∧ iter 255 1930878773153 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 214542085906 ↔ P 1930878773153 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 214542085906 ≠ iter k 1930878773153 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1420: u = 93347 + 1420*524288 = 744582307, B = 428879408914, arrivals 191/172. -/
theorem cell18_arrivals :
    iter 191 428879408914 = 1 ∧ iter 172 3859914680225 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 428879408914 ↔ P 3859914680225 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 428879408914 ≠ iter k 3859914680225 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1420: u = 409824419 + 1420*452984832 = 643648285859, B = 370741412654866, arrivals 280/261. -/
theorem cell28_arrivals :
    iter 280 370741412654866 = 1 ∧ iter 261 3336672713893793 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 370741412654866 ↔ P 3336672713893793 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 370741412654866 ≠ iter k 3336672713893793 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 3 opposite-parity cells at j = 1420: [17, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 214542085906 ≠ iter k 1930878773153 ∧
    iter k 428879408914 ≠ iter k 3859914680225 ∧
    iter k 370741412654866 ≠ iter k 3336672713893793 :=
  ⟨cell17_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1420
