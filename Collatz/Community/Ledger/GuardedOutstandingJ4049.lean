set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 4049.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 4049, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 4049 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 4049.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ4049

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










/-- Cell 0 at j = 4049: u = 0 + 4049*2 = 8098, B = 4664530, arrivals 127/103. -/
theorem cell0_arrivals :
    iter 127 4664530 = 1 ∧ iter 103 41980769 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4664530 ↔ P 41980769 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 126, value 2. -/
theorem cell0_meet : iter 126 4664530 = iter 126 41980769 := by
  decide +kernel
/-- Cell 1 at j = 4049: u = 1 + 4049*4 = 16197, B = 9329554, arrivals 101/82. -/
theorem cell1_arrivals :
    iter 101 9329554 = 1 ∧ iter 82 83965985 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9329554 ↔ P 83965985 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 9329554 ≠ iter k 83965985 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 4049: u = 7 + 4049*8 = 32399, B = 18661906, arrivals 91/189. -/
theorem cell2_arrivals :
    iter 91 18661906 = 1 ∧ iter 189 167957153 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18661906 ↔ P 167957153 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 188, value 2. -/
theorem cell2_meet : iter 188 18661906 = iter 188 167957153 := by
  decide +kernel
/-- Cell 3 at j = 4049: u = 11 + 4049*16 = 64795, B = 37322002, arrivals 106/214. -/
theorem cell3_arrivals :
    iter 106 37322002 = 1 ∧ iter 214 335898017 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37322002 ↔ P 335898017 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 213, value 2. -/
theorem cell3_meet : iter 213 37322002 = iter 213 335898017 := by
  decide +kernel
/-- Cell 4 at j = 4049: u = 19 + 4049*32 = 129587, B = 74642194, arrivals 123/123. -/
theorem cell4_arrivals :
    iter 123 74642194 = 1 ∧ iter 123 671779745 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 74642194 ↔ P 671779745 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 26, value 5319884. -/
theorem cell4_meet : iter 26 74642194 = iter 26 671779745 := by
  decide +kernel
/-- Cell 5 at j = 4049: u = 3 + 4049*64 = 259139, B = 149264146, arrivals 143/108. -/
theorem cell5_arrivals :
    iter 143 149264146 = 1 ∧ iter 108 1343377313 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 149264146 ↔ P 1343377313 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 149264146 ≠ iter k 1343377313 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 4049: u = 99 + 4049*128 = 518371, B = 298581778, arrivals 125/125. -/
theorem cell6_arrivals :
    iter 125 298581778 = 1 ∧ iter 125 2687236001 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 298581778 ↔ P 2687236001 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 23, value 56747891. -/
theorem cell6_meet : iter 23 298581778 = iter 23 2687236001 := by
  decide +kernel
/-- Cell 7 at j = 4049: u = 35 + 4049*256 = 1036579, B = 597069586, arrivals 110/110. -/
theorem cell7_arrivals :
    iter 110 597069586 = 1 ∧ iter 110 5373626273 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 597069586 ↔ P 5373626273 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 89661566. -/
theorem cell7_meet : iter 17 597069586 = iter 17 5373626273 := by
  decide +kernel
/-- Cell 8 at j = 4049: u = 419 + 4049*512 = 2073507, B = 1194340114, arrivals 111/89. -/
theorem cell8_arrivals :
    iter 111 1194340114 = 1 ∧ iter 89 10749061025 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1194340114 ↔ P 10749061025 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 110, value 2. -/
theorem cell8_meet : iter 110 1194340114 = iter 110 10749061025 := by
  decide +kernel
/-- Cell 9 at j = 4049: u = 675 + 4049*1024 = 4146851, B = 2388586258, arrivals 239/239. -/
theorem cell9_arrivals :
    iter 239 2388586258 = 1 ∧ iter 239 21497276321 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2388586258 ↔ P 21497276321 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 29, value 21279854. -/
theorem cell9_meet : iter 29 2388586258 = iter 29 21497276321 := by
  decide +kernel
/-- Cell 10 at j = 4049: u = 163 + 4049*2048 = 8292515, B = 4776488722, arrivals 221/148. -/
theorem cell10_arrivals :
    iter 221 4776488722 = 1 ∧ iter 148 42988398497 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4776488722 ↔ P 42988398497 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4776488722 ≠ iter k 42988398497 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 4049: u = 1187 + 4049*4096 = 16585891, B = 9553473298, arrivals 114/114. -/
theorem cell11_arrivals :
    iter 114 9553473298 = 1 ∧ iter 114 85981259681 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9553473298 ↔ P 85981259681 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 78, value 384302. -/
theorem cell11_meet : iter 78 9553473298 = iter 78 85981259681 := by
  decide +kernel
/-- Cell 12 at j = 4049: u = 7331 + 4049*8192 = 33176739, B = 19109801746, arrivals 204/234. -/
theorem cell12_arrivals :
    iter 204 19109801746 = 1 ∧ iter 234 171988215713 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19109801746 ↔ P 171988215713 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 233, value 2. -/
theorem cell12_meet : iter 233 19109801746 = iter 233 171988215713 := by
  decide +kernel
/-- Cell 13 at j = 4049: u = 3235 + 4049*16384 = 66342051, B = 38213021458, arrivals 121/216. -/
theorem cell13_arrivals :
    iter 121 38213021458 = 1 ∧ iter 216 343917193121 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38213021458 ↔ P 343917193121 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 38213021458 ≠ iter k 343917193121 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 4049: u = 11427 + 4049*32768 = 132689059, B = 76428898066, arrivals 225/206. -/
theorem cell14_arrivals :
    iter 225 76428898066 = 1 ∧ iter 206 687860082593 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 76428898066 ↔ P 687860082593 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 76428898066 ≠ iter k 687860082593 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 4049: u = 27811 + 4049*131072 = 530738339, B = 305705283346, arrivals 154/227. -/
theorem cell16_arrivals :
    iter 154 305705283346 = 1 ∧ iter 227 2751347550113 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 305705283346 ↔ P 2751347550113 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 305705283346 ≠ iter k 2751347550113 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 4049: u = 224419 + 4049*262144 = 1061645475, B = 611507793682, arrivals 120/247. -/
theorem cell17_arrivals :
    iter 120 611507793682 = 1 ∧ iter 247 5503570143137 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 611507793682 ↔ P 5503570143137 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 611507793682 ≠ iter k 5503570143137 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 4049: u = 93347 + 4049*524288 = 2122935459, B = 1222810824466, arrivals 126/126. -/
theorem cell18_arrivals :
    iter 126 1222810824466 = 1 ∧ iter 126 11005297420193 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1222810824466 ↔ P 11005297420193 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 67, value 15354290. -/
theorem cell18_meet : iter 67 1222810824466 = iter 67 11005297420193 := by
  decide +kernel
/-- Cell 28 at j = 4049: u = 409824419 + 4049*452984832 = 1834545409187, B = 1056698155691794, arrivals 126/234. -/
theorem cell28_arrivals :
    iter 126 1056698155691794 = 1 ∧ iter 234 9510283401226145 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1056698155691794 ↔ P 9510283401226145 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 233, value 2. -/
theorem cell28_meet : iter 233 1056698155691794 = iter 233 9510283401226145 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 4049: [1, 5, 10, 13, 14, 16, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 9329554 ≠ iter k 83965985 ∧
    iter k 149264146 ≠ iter k 1343377313 ∧
    iter k 4776488722 ≠ iter k 42988398497 ∧
    iter k 38213021458 ≠ iter k 343917193121 ∧
    iter k 76428898066 ≠ iter k 687860082593 ∧
    iter k 305705283346 ≠ iter k 2751347550113 ∧
    iter k 611507793682 ≠ iter k 5503570143137 :=
  ⟨cell1_never_meet k, cell5_never_meet k, cell10_never_meet k, cell13_never_meet k, cell14_never_meet k, cell16_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ4049
