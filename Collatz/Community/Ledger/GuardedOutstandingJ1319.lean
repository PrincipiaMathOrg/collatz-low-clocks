set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1319.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1319, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1319 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1319.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1319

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










/-- Cell 0 at j = 1319: u = 0 + 1319*2 = 2638, B = 1519570, arrivals 173/173. -/
theorem cell0_arrivals :
    iter 173 1519570 = 1 ∧ iter 173 13676129 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1519570 ↔ P 13676129 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 82, value 25067. -/
theorem cell0_meet : iter 82 1519570 = iter 82 13676129 := by
  decide +kernel
/-- Cell 1 at j = 1319: u = 1 + 1319*4 = 5277, B = 3039634, arrivals 90/90. -/
theorem cell1_arrivals :
    iter 90 3039634 = 1 ∧ iter 90 27356705 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3039634 ↔ P 27356705 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 36, value 17138. -/
theorem cell1_meet : iter 36 3039634 = iter 36 27356705 := by
  decide +kernel
/-- Cell 2 at j = 1319: u = 7 + 1319*8 = 10559, B = 6082066, arrivals 148/148. -/
theorem cell2_arrivals :
    iter 148 6082066 = 1 ∧ iter 148 54738593 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6082066 ↔ P 54738593 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 82, value 47. -/
theorem cell2_meet : iter 82 6082066 = iter 82 54738593 := by
  decide +kernel
/-- Cell 3 at j = 1319: u = 11 + 1319*16 = 21115, B = 12162322, arrivals 149/76. -/
theorem cell3_arrivals :
    iter 149 12162322 = 1 ∧ iter 76 109460897 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12162322 ↔ P 109460897 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 12162322 ≠ iter k 109460897 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1319: u = 19 + 1319*32 = 42227, B = 24322834, arrivals 112/161. -/
theorem cell4_arrivals :
    iter 112 24322834 = 1 ∧ iter 161 218905505 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24322834 ↔ P 218905505 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 24322834 ≠ iter k 218905505 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1319: u = 3 + 1319*64 = 84419, B = 48625426, arrivals 170/78. -/
theorem cell5_arrivals :
    iter 170 48625426 = 1 ∧ iter 78 437628833 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 48625426 ↔ P 437628833 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 169, value 2. -/
theorem cell5_meet : iter 169 48625426 = iter 169 437628833 := by
  decide +kernel
/-- Cell 6 at j = 1319: u = 99 + 1319*128 = 168931, B = 97304338, arrivals 152/152. -/
theorem cell6_arrivals :
    iter 152 97304338 = 1 ∧ iter 152 875739041 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 97304338 ↔ P 875739041 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 38, value 137144. -/
theorem cell6_meet : iter 38 97304338 = iter 38 875739041 := by
  decide +kernel
/-- Cell 7 at j = 1319: u = 35 + 1319*256 = 337699, B = 194514706, arrivals 237/80. -/
theorem cell7_arrivals :
    iter 237 194514706 = 1 ∧ iter 80 1750632353 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 194514706 ↔ P 1750632353 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 194514706 ≠ iter k 1750632353 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 1319: u = 419 + 1319*512 = 675747, B = 389230354, arrivals 97/181. -/
theorem cell8_arrivals :
    iter 97 389230354 = 1 ∧ iter 181 3503073185 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 389230354 ↔ P 3503073185 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 180, value 2. -/
theorem cell8_meet : iter 180 389230354 = iter 180 3503073185 := by
  decide +kernel
/-- Cell 9 at j = 1319: u = 675 + 1319*1024 = 1351331, B = 778366738, arrivals 66/101. -/
theorem cell9_arrivals :
    iter 66 778366738 = 1 ∧ iter 101 7005300641 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 778366738 ↔ P 7005300641 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 778366738 ≠ iter k 7005300641 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1319: u = 163 + 1319*2048 = 2701475, B = 1556049682, arrivals 129/137. -/
theorem cell10_arrivals :
    iter 129 1556049682 = 1 ∧ iter 137 14004447137 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1556049682 ↔ P 14004447137 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 136, value 2. -/
theorem cell10_meet : iter 136 1556049682 = iter 136 14004447137 := by
  decide +kernel
/-- Cell 11 at j = 1319: u = 1187 + 1319*4096 = 5403811, B = 3112595218, arrivals 68/176. -/
theorem cell11_arrivals :
    iter 68 3112595218 = 1 ∧ iter 176 28013356961 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3112595218 ↔ P 28013356961 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 175, value 2. -/
theorem cell11_meet : iter 175 3112595218 = iter 175 28013356961 := by
  decide +kernel
/-- Cell 12 at j = 1319: u = 7331 + 1319*8192 = 10812579, B = 6228045586, arrivals 169/158. -/
theorem cell12_arrivals :
    iter 169 6228045586 = 1 ∧ iter 158 56052410273 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6228045586 ↔ P 56052410273 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 6228045586 ≠ iter k 56052410273 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1319: u = 3235 + 1319*16384 = 21613731, B = 12449509138, arrivals 205/178. -/
theorem cell13_arrivals :
    iter 205 12449509138 = 1 ∧ iter 178 112045582241 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12449509138 ↔ P 112045582241 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 12449509138 ≠ iter k 112045582241 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1319: u = 11427 + 1319*32768 = 43232419, B = 24901873426, arrivals 141/179. -/
theorem cell14_arrivals :
    iter 141 24901873426 = 1 ∧ iter 179 224116860833 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24901873426 ↔ P 224116860833 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 178, value 2. -/
theorem cell14_meet : iter 178 24901873426 = iter 178 224116860833 := by
  decide +kernel
/-- Cell 16 at j = 1319: u = 27811 + 1319*131072 = 172911779, B = 99597184786, arrivals 189/189. -/
theorem cell16_arrivals :
    iter 189 99597184786 = 1 ∧ iter 189 896374663073 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 99597184786 ↔ P 896374663073 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 30, value 147884789. -/
theorem cell16_meet : iter 30 99597184786 = iter 30 896374663073 := by
  decide +kernel
/-- Cell 17 at j = 1319: u = 224419 + 1319*262144 = 345992355, B = 199291596562, arrivals 174/258. -/
theorem cell17_arrivals :
    iter 174 199291596562 = 1 ∧ iter 258 1793624369057 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 199291596562 ↔ P 1793624369057 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 257, value 2. -/
theorem cell17_meet : iter 257 199291596562 = iter 257 1793624369057 := by
  decide +kernel
/-- Cell 18 at j = 1319: u = 93347 + 1319*524288 = 691629219, B = 398378430226, arrivals 183/107. -/
theorem cell18_arrivals :
    iter 183 398378430226 = 1 ∧ iter 107 3585405872033 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 398378430226 ↔ P 3585405872033 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 182, value 2. -/
theorem cell18_meet : iter 182 398378430226 = iter 182 3585405872033 := by
  decide +kernel
/-- Cell 28 at j = 1319: u = 409824419 + 1319*452984832 = 597896817827, B = 344388567068434, arrivals 280/261. -/
theorem cell28_arrivals :
    iter 280 344388567068434 = 1 ∧ iter 261 3099497103615905 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 344388567068434 ↔ P 3099497103615905 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 344388567068434 ≠ iter k 3099497103615905 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 1319: [3, 4, 7, 9, 12, 13, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 12162322 ≠ iter k 109460897 ∧
    iter k 24322834 ≠ iter k 218905505 ∧
    iter k 194514706 ≠ iter k 1750632353 ∧
    iter k 778366738 ≠ iter k 7005300641 ∧
    iter k 6228045586 ≠ iter k 56052410273 ∧
    iter k 12449509138 ≠ iter k 112045582241 ∧
    iter k 344388567068434 ≠ iter k 3099497103615905 :=
  ⟨cell3_never_meet k, cell4_never_meet k, cell7_never_meet k, cell9_never_meet k, cell12_never_meet k, cell13_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1319
