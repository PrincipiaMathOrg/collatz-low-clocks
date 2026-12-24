set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1806.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1806, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1806 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1806.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1806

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










/-- Cell 0 at j = 1806: u = 0 + 1806*2 = 3612, B = 2080594, arrivals 105/56. -/
theorem cell0_arrivals :
    iter 105 2080594 = 1 ∧ iter 56 18725345 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2080594 ↔ P 18725345 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2080594 ≠ iter k 18725345 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1806: u = 1 + 1806*4 = 7225, B = 4161682, arrivals 138/138. -/
theorem cell1_arrivals :
    iter 138 4161682 = 1 ∧ iter 138 37455137 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4161682 ↔ P 37455137 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 25, value 1779671. -/
theorem cell1_meet : iter 25 4161682 = iter 25 37455137 := by
  decide +kernel
/-- Cell 2 at j = 1806: u = 7 + 1806*8 = 14455, B = 8326162, arrivals 58/196. -/
theorem cell2_arrivals :
    iter 58 8326162 = 1 ∧ iter 196 74935457 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8326162 ↔ P 74935457 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 195, value 2. -/
theorem cell2_meet : iter 195 8326162 = iter 195 74935457 := by
  decide +kernel
/-- Cell 3 at j = 1806: u = 11 + 1806*16 = 28907, B = 16650514, arrivals 151/151. -/
theorem cell3_arrivals :
    iter 151 16650514 = 1 ∧ iter 151 149854625 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16650514 ↔ P 149854625 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 41, value 237611. -/
theorem cell3_meet : iter 41 16650514 = iter 41 149854625 := by
  decide +kernel
/-- Cell 4 at j = 1806: u = 19 + 1806*32 = 57811, B = 33299218, arrivals 106/198. -/
theorem cell4_arrivals :
    iter 106 33299218 = 1 ∧ iter 198 299692961 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33299218 ↔ P 299692961 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 197, value 2. -/
theorem cell4_meet : iter 197 33299218 = iter 197 299692961 := by
  decide +kernel
/-- Cell 5 at j = 1806: u = 3 + 1806*64 = 115587, B = 66578194, arrivals 96/96. -/
theorem cell5_arrivals :
    iter 96 66578194 = 1 ∧ iter 96 599203745 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 66578194 ↔ P 599203745 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 43, value 712577. -/
theorem cell5_meet : iter 43 66578194 = iter 43 599203745 := by
  decide +kernel
/-- Cell 6 at j = 1806: u = 99 + 1806*128 = 231267, B = 133209874, arrivals 143/162. -/
theorem cell6_arrivals :
    iter 143 133209874 = 1 ∧ iter 162 1198888865 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 133209874 ↔ P 1198888865 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 133209874 ≠ iter k 1198888865 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1806: u = 35 + 1806*256 = 462371, B = 266325778, arrivals 128/128. -/
theorem cell7_arrivals :
    iter 128 266325778 = 1 ∧ iter 128 2396932001 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 266325778 ↔ P 2396932001 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 70, value 33860. -/
theorem cell7_meet : iter 70 266325778 = iter 70 2396932001 := by
  decide +kernel
/-- Cell 8 at j = 1806: u = 419 + 1806*512 = 925091, B = 532852498, arrivals 164/164. -/
theorem cell8_arrivals :
    iter 164 532852498 = 1 ∧ iter 164 4795672481 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 532852498 ↔ P 4795672481 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 60013595. -/
theorem cell8_meet : iter 19 532852498 = iter 19 4795672481 := by
  decide +kernel
/-- Cell 9 at j = 1806: u = 675 + 1806*1024 = 1850019, B = 1065611026, arrivals 241/100. -/
theorem cell9_arrivals :
    iter 241 1065611026 = 1 ∧ iter 100 9590499233 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1065611026 ↔ P 9590499233 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1065611026 ≠ iter k 9590499233 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1806: u = 163 + 1806*2048 = 3698851, B = 2130538258, arrivals 112/169. -/
theorem cell10_arrivals :
    iter 112 2130538258 = 1 ∧ iter 169 19174844321 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2130538258 ↔ P 19174844321 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2130538258 ≠ iter k 19174844321 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1806: u = 1187 + 1806*4096 = 7398563, B = 4261572370, arrivals 132/132. -/
theorem cell11_arrivals :
    iter 132 4261572370 = 1 ∧ iter 132 38354151329 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4261572370 ↔ P 38354151329 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 38, value 18019133. -/
theorem cell11_meet : iter 38 4261572370 = iter 38 38354151329 := by
  decide +kernel
/-- Cell 12 at j = 1806: u = 7331 + 1806*8192 = 14802083, B = 8525999890, arrivals 68/141. -/
theorem cell12_arrivals :
    iter 68 8525999890 = 1 ∧ iter 141 76733999009 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8525999890 ↔ P 76733999009 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 8525999890 ≠ iter k 76733999009 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1806: u = 3235 + 1806*16384 = 29592739, B = 17045417746, arrivals 104/207. -/
theorem cell13_arrivals :
    iter 104 17045417746 = 1 ∧ iter 207 153408759713 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17045417746 ↔ P 153408759713 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 17045417746 ≠ iter k 153408759713 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1806: u = 11427 + 1806*32768 = 59190435, B = 34093690642, arrivals 151/219. -/
theorem cell14_arrivals :
    iter 151 34093690642 = 1 ∧ iter 219 306843215777 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34093690642 ↔ P 306843215777 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 218, value 2. -/
theorem cell14_meet : iter 218 34093690642 = iter 218 306843215777 := by
  decide +kernel
/-- Cell 16 at j = 1806: u = 27811 + 1806*131072 = 236743843, B = 136364453650, arrivals 248/191. -/
theorem cell16_arrivals :
    iter 248 136364453650 = 1 ∧ iter 191 1227280082849 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 136364453650 ↔ P 1227280082849 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 136364453650 ≠ iter k 1227280082849 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1806: u = 224419 + 1806*262144 = 473656483, B = 272826134290, arrivals 173/173. -/
theorem cell17_arrivals :
    iter 173 272826134290 = 1 ∧ iter 173 2455435208609 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 272826134290 ↔ P 2455435208609 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 113, value 371243. -/
theorem cell17_meet : iter 113 272826134290 = iter 113 2455435208609 := by
  decide +kernel
/-- Cell 18 at j = 1806: u = 93347 + 1806*524288 = 946957475, B = 545447505682, arrivals 204/212. -/
theorem cell18_arrivals :
    iter 204 545447505682 = 1 ∧ iter 212 4909027551137 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 545447505682 ↔ P 4909027551137 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 211, value 2. -/
theorem cell18_meet : iter 211 545447505682 = iter 211 4909027551137 := by
  decide +kernel
/-- Cell 28 at j = 1806: u = 409824419 + 1806*452984832 = 818500431011, B = 471456248262418, arrivals 255/225. -/
theorem cell28_arrivals :
    iter 255 471456248262418 = 1 ∧ iter 225 4243106234361761 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 471456248262418 ↔ P 4243106234361761 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 254, value 2. -/
theorem cell28_meet : iter 254 471456248262418 = iter 254 4243106234361761 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 1806: [0, 6, 9, 10, 12, 13, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2080594 ≠ iter k 18725345 ∧
    iter k 133209874 ≠ iter k 1198888865 ∧
    iter k 1065611026 ≠ iter k 9590499233 ∧
    iter k 2130538258 ≠ iter k 19174844321 ∧
    iter k 8525999890 ≠ iter k 76733999009 ∧
    iter k 17045417746 ≠ iter k 153408759713 ∧
    iter k 136364453650 ≠ iter k 1227280082849 :=
  ⟨cell0_never_meet k, cell6_never_meet k, cell9_never_meet k, cell10_never_meet k, cell12_never_meet k, cell13_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ1806
