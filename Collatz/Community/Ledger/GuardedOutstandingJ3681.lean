set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3681.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3681, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3681 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3681.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3681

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










/-- Cell 0 at j = 3681: u = 0 + 3681*2 = 7362, B = 4240594, arrivals 149/176. -/
theorem cell0_arrivals :
    iter 149 4240594 = 1 ∧ iter 176 38165345 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4240594 ↔ P 38165345 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4240594 ≠ iter k 38165345 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3681: u = 1 + 3681*4 = 14725, B = 8481682, arrivals 74/74. -/
theorem cell1_arrivals :
    iter 74 8481682 = 1 ∧ iter 74 76335137 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8481682 ↔ P 76335137 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 55, value 200. -/
theorem cell1_meet : iter 55 8481682 = iter 55 76335137 := by
  decide +kernel
/-- Cell 2 at j = 3681: u = 7 + 3681*8 = 29455, B = 16966162, arrivals 75/132. -/
theorem cell2_arrivals :
    iter 75 16966162 = 1 ∧ iter 132 152695457 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16966162 ↔ P 152695457 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 16966162 ≠ iter k 152695457 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3681: u = 11 + 3681*16 = 58907, B = 33930514, arrivals 76/187. -/
theorem cell3_arrivals :
    iter 76 33930514 = 1 ∧ iter 187 305374625 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33930514 ↔ P 305374625 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 33930514 ≠ iter k 305374625 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3681: u = 19 + 3681*32 = 117811, B = 67859218, arrivals 104/77. -/
theorem cell4_arrivals :
    iter 104 67859218 = 1 ∧ iter 77 610732961 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 67859218 ↔ P 610732961 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 67859218 ≠ iter k 610732961 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3681: u = 3 + 3681*64 = 235587, B = 135698194, arrivals 181/127. -/
theorem cell5_arrivals :
    iter 181 135698194 = 1 ∧ iter 127 1221283745 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 135698194 ↔ P 1221283745 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 180, value 2. -/
theorem cell5_meet : iter 180 135698194 = iter 180 1221283745 := by
  decide +kernel
/-- Cell 6 at j = 3681: u = 99 + 3681*128 = 471267, B = 271449874, arrivals 201/201. -/
theorem cell6_arrivals :
    iter 201 271449874 = 1 ∧ iter 201 2443048865 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 271449874 ↔ P 2443048865 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 26, value 6448907. -/
theorem cell6_meet : iter 26 271449874 = iter 26 2443048865 := by
  decide +kernel
/-- Cell 7 at j = 3681: u = 35 + 3681*256 = 942371, B = 542805778, arrivals 156/156. -/
theorem cell7_arrivals :
    iter 156 542805778 = 1 ∧ iter 156 4885252001 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 542805778 ↔ P 4885252001 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 81512804. -/
theorem cell7_meet : iter 17 542805778 = iter 17 4885252001 := by
  decide +kernel
/-- Cell 8 at j = 3681: u = 419 + 3681*512 = 1885091, B = 1085812498, arrivals 230/127. -/
theorem cell8_arrivals :
    iter 230 1085812498 = 1 ∧ iter 127 9772312481 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1085812498 ↔ P 9772312481 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 1085812498 ≠ iter k 9772312481 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3681: u = 675 + 3681*1024 = 3770019, B = 2171531026, arrivals 158/158. -/
theorem cell9_arrivals :
    iter 158 2171531026 = 1 ∧ iter 158 19543779233 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2171531026 ↔ P 19543779233 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 23, value 137572364. -/
theorem cell9_meet : iter 23 2171531026 = iter 23 19543779233 := by
  decide +kernel
/-- Cell 10 at j = 3681: u = 163 + 3681*2048 = 7538851, B = 4342378258, arrivals 186/167. -/
theorem cell10_arrivals :
    iter 186 4342378258 = 1 ∧ iter 167 39081404321 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4342378258 ↔ P 39081404321 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4342378258 ≠ iter k 39081404321 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3681: u = 1187 + 3681*4096 = 15078563, B = 8685252370, arrivals 225/187. -/
theorem cell11_arrivals :
    iter 225 8685252370 = 1 ∧ iter 187 78167271329 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8685252370 ↔ P 78167271329 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 224, value 2. -/
theorem cell11_meet : iter 224 8685252370 = iter 224 78167271329 := by
  decide +kernel
/-- Cell 12 at j = 3681: u = 7331 + 3681*8192 = 30162083, B = 17373359890, arrivals 196/264. -/
theorem cell12_arrivals :
    iter 196 17373359890 = 1 ∧ iter 264 156360239009 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17373359890 ↔ P 156360239009 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 263, value 2. -/
theorem cell12_meet : iter 263 17373359890 = iter 263 156360239009 := by
  decide +kernel
/-- Cell 13 at j = 3681: u = 3235 + 3681*16384 = 60312739, B = 34740137746, arrivals 170/170. -/
theorem cell13_arrivals :
    iter 170 34740137746 = 1 ∧ iter 170 312661239713 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34740137746 ↔ P 312661239713 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 152, value 101. -/
theorem cell13_meet : iter 152 34740137746 = iter 152 312661239713 := by
  decide +kernel
/-- Cell 14 at j = 3681: u = 11427 + 3681*32768 = 120630435, B = 69483130642, arrivals 198/255. -/
theorem cell14_arrivals :
    iter 198 69483130642 = 1 ∧ iter 255 625348175777 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 69483130642 ↔ P 625348175777 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 69483130642 ≠ iter k 625348175777 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3681: u = 27811 + 3681*131072 = 482503843, B = 277922213650, arrivals 192/135. -/
theorem cell16_arrivals :
    iter 192 277922213650 = 1 ∧ iter 135 2501299922849 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 277922213650 ↔ P 2501299922849 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 277922213650 ≠ iter k 2501299922849 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3681: u = 224419 + 3681*262144 = 965176483, B = 555941654290, arrivals 193/193. -/
theorem cell17_arrivals :
    iter 193 555941654290 = 1 ∧ iter 193 5003474888609 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 555941654290 ↔ P 5003474888609 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 142, value 6743. -/
theorem cell17_meet : iter 142 555941654290 = iter 142 5003474888609 := by
  decide +kernel
/-- Cell 18 at j = 3681: u = 93347 + 3681*524288 = 1929997475, B = 1111678545682, arrivals 175/232. -/
theorem cell18_arrivals :
    iter 175 1111678545682 = 1 ∧ iter 232 10005106911137 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1111678545682 ↔ P 10005106911137 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1111678545682 ≠ iter k 10005106911137 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3681: u = 409824419 + 3681*452984832 = 1667846991011, B = 960679866822418, arrivals 237/237. -/
theorem cell28_arrivals :
    iter 237 960679866822418 = 1 ∧ iter 237 8646118801401761 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 960679866822418 ↔ P 8646118801401761 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 231, value 20. -/
theorem cell28_meet : iter 231 960679866822418 = iter 231 8646118801401761 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 3681: [0, 2, 3, 4, 8, 10, 14, 16, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4240594 ≠ iter k 38165345 ∧
    iter k 16966162 ≠ iter k 152695457 ∧
    iter k 33930514 ≠ iter k 305374625 ∧
    iter k 67859218 ≠ iter k 610732961 ∧
    iter k 1085812498 ≠ iter k 9772312481 ∧
    iter k 4342378258 ≠ iter k 39081404321 ∧
    iter k 69483130642 ≠ iter k 625348175777 ∧
    iter k 277922213650 ≠ iter k 2501299922849 ∧
    iter k 1111678545682 ≠ iter k 10005106911137 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell8_never_meet k, cell10_never_meet k, cell14_never_meet k, cell16_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3681
