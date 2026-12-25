set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2108.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2108, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2108 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2108.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2108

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










/-- Cell 0 at j = 2108: u = 0 + 2108*2 = 4216, B = 2428498, arrivals 107/145. -/
theorem cell0_arrivals :
    iter 107 2428498 = 1 ∧ iter 145 21856481 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2428498 ↔ P 21856481 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 144, value 2. -/
theorem cell0_meet : iter 144 2428498 = iter 144 21856481 := by
  decide +kernel
/-- Cell 1 at j = 2108: u = 1 + 2108*4 = 8433, B = 4857490, arrivals 135/135. -/
theorem cell1_arrivals :
    iter 135 4857490 = 1 ∧ iter 135 43717409 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4857490 ↔ P 43717409 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 33, value 73028. -/
theorem cell1_meet : iter 33 4857490 = iter 33 43717409 := by
  decide +kernel
/-- Cell 2 at j = 2108: u = 7 + 2108*8 = 16871, B = 9717778, arrivals 128/155. -/
theorem cell2_arrivals :
    iter 128 9717778 = 1 ∧ iter 155 87460001 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9717778 ↔ P 87460001 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 9717778 ≠ iter k 87460001 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2108: u = 11 + 2108*16 = 33739, B = 19433746, arrivals 83/175. -/
theorem cell3_arrivals :
    iter 83 19433746 = 1 ∧ iter 175 174903713 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19433746 ↔ P 174903713 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 174, value 2. -/
theorem cell3_meet : iter 174 19433746 = iter 174 174903713 := by
  decide +kernel
/-- Cell 4 at j = 2108: u = 19 + 2108*32 = 67475, B = 38865682, arrivals 157/157. -/
theorem cell4_arrivals :
    iter 157 38865682 = 1 ∧ iter 157 349791137 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38865682 ↔ P 349791137 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 50, value 263234. -/
theorem cell4_meet : iter 50 38865682 = iter 50 349791137 := by
  decide +kernel
/-- Cell 5 at j = 2108: u = 3 + 2108*64 = 134915, B = 77711122, arrivals 169/169. -/
theorem cell5_arrivals :
    iter 169 77711122 = 1 ∧ iter 169 699400097 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 77711122 ↔ P 699400097 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 54, value 2664542. -/
theorem cell5_meet : iter 54 77711122 = iter 54 699400097 := by
  decide +kernel
/-- Cell 6 at j = 2108: u = 99 + 2108*128 = 269923, B = 155475730, arrivals 132/132. -/
theorem cell6_arrivals :
    iter 132 155475730 = 1 ∧ iter 132 1399281569 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 155475730 ↔ P 1399281569 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 23, value 9849809. -/
theorem cell6_meet : iter 23 155475730 = iter 23 1399281569 := by
  decide +kernel
/-- Cell 7 at j = 2108: u = 35 + 2108*256 = 539683, B = 310857490, arrivals 136/136. -/
theorem cell7_arrivals :
    iter 136 310857490 = 1 ∧ iter 136 2797717409 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 310857490 ↔ P 2797717409 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 31120850. -/
theorem cell7_meet : iter 16 310857490 = iter 16 2797717409 := by
  decide +kernel
/-- Cell 8 at j = 2108: u = 419 + 2108*512 = 1079715, B = 621915922, arrivals 142/153. -/
theorem cell8_arrivals :
    iter 142 621915922 = 1 ∧ iter 153 5597243297 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 621915922 ↔ P 5597243297 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 621915922 ≠ iter k 5597243297 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2108: u = 675 + 2108*1024 = 2159267, B = 1243737874, arrivals 135/181. -/
theorem cell9_arrivals :
    iter 135 1243737874 = 1 ∧ iter 181 11193640865 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1243737874 ↔ P 11193640865 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 180, value 2. -/
theorem cell9_meet : iter 180 1243737874 = iter 180 11193640865 := by
  decide +kernel
/-- Cell 10 at j = 2108: u = 163 + 2108*2048 = 4317347, B = 2486791954, arrivals 117/209. -/
theorem cell10_arrivals :
    iter 117 2486791954 = 1 ∧ iter 209 22381127585 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2486791954 ↔ P 22381127585 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 208, value 2. -/
theorem cell10_meet : iter 208 2486791954 = iter 208 22381127585 := by
  decide +kernel
/-- Cell 11 at j = 2108: u = 1187 + 2108*4096 = 8635555, B = 4974079762, arrivals 137/137. -/
theorem cell11_arrivals :
    iter 137 4974079762 = 1 ∧ iter 137 44766717857 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4974079762 ↔ P 44766717857 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 26, value 39390176. -/
theorem cell11_meet : iter 26 4974079762 = iter 26 44766717857 := by
  decide +kernel
/-- Cell 12 at j = 2108: u = 7331 + 2108*8192 = 17276067, B = 9951014674, arrivals 138/249. -/
theorem cell12_arrivals :
    iter 138 9951014674 = 1 ∧ iter 249 89559132065 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9951014674 ↔ P 89559132065 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 9951014674 ≠ iter k 89559132065 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2108: u = 3235 + 2108*16384 = 34540707, B = 19895447314, arrivals 185/185. -/
theorem cell13_arrivals :
    iter 185 19895447314 = 1 ∧ iter 185 179059025825 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19895447314 ↔ P 179059025825 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 51, value 202124549. -/
theorem cell13_meet : iter 51 19895447314 = iter 51 179059025825 := by
  decide +kernel
/-- Cell 14 at j = 2108: u = 11427 + 2108*32768 = 69086371, B = 39793749778, arrivals 205/205. -/
theorem cell14_arrivals :
    iter 205 39793749778 = 1 ∧ iter 205 358143748001 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39793749778 ↔ P 358143748001 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 33, value 598255004. -/
theorem cell14_meet : iter 33 39793749778 = iter 33 358143748001 := by
  decide +kernel
/-- Cell 16 at j = 2108: u = 27811 + 2108*131072 = 276327587, B = 159164690194, arrivals 131/131. -/
theorem cell16_arrivals :
    iter 131 159164690194 = 1 ∧ iter 131 1432482211745 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 159164690194 ↔ P 1432482211745 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 38, value 74777033. -/
theorem cell16_meet : iter 38 159164690194 = iter 38 1432482211745 := by
  decide +kernel
/-- Cell 17 at j = 2108: u = 224419 + 2108*262144 = 552823971, B = 318426607378, arrivals 170/146. -/
theorem cell17_arrivals :
    iter 170 318426607378 = 1 ∧ iter 146 2865839466401 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 318426607378 ↔ P 2865839466401 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 169, value 2. -/
theorem cell17_meet : iter 169 318426607378 = iter 169 2865839466401 := by
  decide +kernel
/-- Cell 18 at j = 2108: u = 93347 + 2108*524288 = 1105292451, B = 636648451858, arrivals 133/182. -/
theorem cell18_arrivals :
    iter 133 636648451858 = 1 ∧ iter 182 5729836066721 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 636648451858 ↔ P 5729836066721 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 636648451858 ≠ iter k 5729836066721 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2108: u = 409824419 + 2108*452984832 = 955301850275, B = 550253865758482, arrivals 241/103. -/
theorem cell28_arrivals :
    iter 241 550253865758482 = 1 ∧ iter 103 4952284791826337 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 550253865758482 ↔ P 4952284791826337 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 240, value 2. -/
theorem cell28_meet : iter 240 550253865758482 = iter 240 4952284791826337 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 2108: [2, 8, 12, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 9717778 ≠ iter k 87460001 ∧
    iter k 621915922 ≠ iter k 5597243297 ∧
    iter k 9951014674 ≠ iter k 89559132065 ∧
    iter k 636648451858 ≠ iter k 5729836066721 :=
  ⟨cell2_never_meet k, cell8_never_meet k, cell12_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2108
