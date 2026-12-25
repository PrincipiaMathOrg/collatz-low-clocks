set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2711.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2711, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2711 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2711.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2711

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










/-- Cell 0 at j = 2711: u = 0 + 2711*2 = 5422, B = 3123154, arrivals 128/136. -/
theorem cell0_arrivals :
    iter 128 3123154 = 1 ∧ iter 136 28108385 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3123154 ↔ P 28108385 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 135, value 2. -/
theorem cell0_meet : iter 135 3123154 = iter 135 28108385 := by
  decide +kernel
/-- Cell 1 at j = 2711: u = 1 + 2711*4 = 10845, B = 6246802, arrivals 56/286. -/
theorem cell1_arrivals :
    iter 56 6246802 = 1 ∧ iter 286 56221217 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6246802 ↔ P 56221217 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 285, value 2. -/
theorem cell1_meet : iter 285 6246802 = iter 285 56221217 := by
  decide +kernel
/-- Cell 2 at j = 2711: u = 7 + 2711*8 = 21695, B = 12496402, arrivals 138/214. -/
theorem cell2_arrivals :
    iter 138 12496402 = 1 ∧ iter 214 112467617 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12496402 ↔ P 112467617 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 213, value 2. -/
theorem cell2_meet : iter 213 12496402 = iter 213 112467617 := by
  decide +kernel
/-- Cell 3 at j = 2711: u = 11 + 2711*16 = 43387, B = 24990994, arrivals 93/261. -/
theorem cell3_arrivals :
    iter 93 24990994 = 1 ∧ iter 261 224918945 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24990994 ↔ P 224918945 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 260, value 2. -/
theorem cell3_meet : iter 260 24990994 = iter 260 224918945 := by
  decide +kernel
/-- Cell 4 at j = 2711: u = 19 + 2711*32 = 86771, B = 49980178, arrivals 75/197. -/
theorem cell4_arrivals :
    iter 75 49980178 = 1 ∧ iter 197 449821601 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 49980178 ↔ P 449821601 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 196, value 2. -/
theorem cell4_meet : iter 196 49980178 = iter 196 449821601 := by
  decide +kernel
/-- Cell 5 at j = 2711: u = 3 + 2711*64 = 173507, B = 99940114, arrivals 198/198. -/
theorem cell5_arrivals :
    iter 198 99940114 = 1 ∧ iter 198 899461025 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 99940114 ↔ P 899461025 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 92, value 130403. -/
theorem cell5_meet : iter 92 99940114 = iter 92 899461025 := by
  decide +kernel
/-- Cell 6 at j = 2711: u = 99 + 2711*128 = 347107, B = 199933714, arrivals 126/110. -/
theorem cell6_arrivals :
    iter 126 199933714 = 1 ∧ iter 110 1799403425 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 199933714 ↔ P 1799403425 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 125, value 2. -/
theorem cell6_meet : iter 125 199933714 = iter 125 1799403425 := by
  decide +kernel
/-- Cell 7 at j = 2711: u = 35 + 2711*256 = 694051, B = 399773458, arrivals 111/154. -/
theorem cell7_arrivals :
    iter 111 399773458 = 1 ∧ iter 154 3597961121 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 399773458 ↔ P 3597961121 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 399773458 ≠ iter k 3597961121 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 2711: u = 419 + 2711*512 = 1388451, B = 799747858, arrivals 79/79. -/
theorem cell8_arrivals :
    iter 79 799747858 = 1 ∧ iter 79 7197730721 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 799747858 ↔ P 7197730721 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 25, value 12666548. -/
theorem cell8_meet : iter 25 799747858 = iter 25 7197730721 := by
  decide +kernel
/-- Cell 9 at j = 2711: u = 675 + 2711*1024 = 2776739, B = 1599401746, arrivals 113/210. -/
theorem cell9_arrivals :
    iter 113 1599401746 = 1 ∧ iter 210 14394615713 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1599401746 ↔ P 14394615713 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1599401746 ≠ iter k 14394615713 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2711: u = 163 + 2711*2048 = 5552291, B = 3198119698, arrivals 100/146. -/
theorem cell10_arrivals :
    iter 100 3198119698 = 1 ∧ iter 146 28783077281 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3198119698 ↔ P 28783077281 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 145, value 2. -/
theorem cell10_meet : iter 145 3198119698 = iter 145 28783077281 := by
  decide +kernel
/-- Cell 11 at j = 2711: u = 1187 + 2711*4096 = 11105443, B = 6396735250, arrivals 250/296. -/
theorem cell11_arrivals :
    iter 250 6396735250 = 1 ∧ iter 296 57570617249 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6396735250 ↔ P 57570617249 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 295, value 2. -/
theorem cell11_meet : iter 295 6396735250 = iter 295 57570617249 := by
  decide +kernel
/-- Cell 12 at j = 2711: u = 7331 + 2711*8192 = 22215843, B = 12796325650, arrivals 243/243. -/
theorem cell12_arrivals :
    iter 243 12796325650 = 1 ∧ iter 243 115166930849 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12796325650 ↔ P 115166930849 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 97, value 173927. -/
theorem cell12_meet : iter 97 12796325650 = iter 97 115166930849 := by
  decide +kernel
/-- Cell 13 at j = 2711: u = 3235 + 2711*16384 = 44420259, B = 25586069266, arrivals 149/187. -/
theorem cell13_arrivals :
    iter 149 25586069266 = 1 ∧ iter 187 230274623393 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25586069266 ↔ P 230274623393 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 186, value 2. -/
theorem cell13_meet : iter 186 25586069266 = iter 186 230274623393 := by
  decide +kernel
/-- Cell 14 at j = 2711: u = 11427 + 2711*32768 = 88845475, B = 51174993682, arrivals 226/169. -/
theorem cell14_arrivals :
    iter 226 51174993682 = 1 ∧ iter 169 460574943137 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 51174993682 ↔ P 460574943137 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 51174993682 ≠ iter k 460574943137 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2711: u = 27811 + 2711*131072 = 355364003, B = 204689665810, arrivals 152/190. -/
theorem cell16_arrivals :
    iter 152 204689665810 = 1 ∧ iter 190 1842206992289 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 204689665810 ↔ P 1842206992289 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 189, value 2. -/
theorem cell16_meet : iter 189 204689665810 = iter 189 1842206992289 := by
  decide +kernel
/-- Cell 17 at j = 2711: u = 224419 + 2711*262144 = 710896803, B = 409476558610, arrivals 121/210. -/
theorem cell17_arrivals :
    iter 121 409476558610 = 1 ∧ iter 210 3685289027489 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 409476558610 ↔ P 3685289027489 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 409476558610 ≠ iter k 3685289027489 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2711: u = 93347 + 2711*524288 = 1421438115, B = 818748354322, arrivals 108/138. -/
theorem cell18_arrivals :
    iter 108 818748354322 = 1 ∧ iter 138 7368735188897 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 818748354322 ↔ P 7368735188897 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 137, value 2. -/
theorem cell18_meet : iter 137 818748354322 = iter 137 7368735188897 := by
  decide +kernel
/-- Cell 28 at j = 2711: u = 409824419 + 2711*452984832 = 1228451703971, B = 707588181487378, arrivals 254/254. -/
theorem cell28_arrivals :
    iter 254 707588181487378 = 1 ∧ iter 254 6368293633386401 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 707588181487378 ↔ P 6368293633386401 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 46, value 35061126392. -/
theorem cell28_meet : iter 46 707588181487378 = iter 46 6368293633386401 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 2711: [7, 9, 14, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 399773458 ≠ iter k 3597961121 ∧
    iter k 1599401746 ≠ iter k 14394615713 ∧
    iter k 51174993682 ≠ iter k 460574943137 ∧
    iter k 409476558610 ≠ iter k 3685289027489 :=
  ⟨cell7_never_meet k, cell9_never_meet k, cell14_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ2711
