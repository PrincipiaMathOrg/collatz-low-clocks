set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 586.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 586, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 586 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 586.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ586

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










/-- Cell 0 at j = 586: u = 0 + 586*2 = 1172, B = 675154, arrivals 91/91. -/
theorem cell0_arrivals :
    iter 91 675154 = 1 ∧ iter 91 6076385 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 675154 ↔ P 6076385 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 37, value 17129. -/
theorem cell0_meet : iter 37 675154 = iter 37 6076385 := by
  decide +kernel
/-- Cell 1 at j = 586: u = 1 + 586*4 = 2345, B = 1350802, arrivals 149/76. -/
theorem cell1_arrivals :
    iter 149 1350802 = 1 ∧ iter 76 12157217 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1350802 ↔ P 12157217 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 1350802 ≠ iter k 12157217 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 586: u = 7 + 586*8 = 4695, B = 2704402, arrivals 77/123. -/
theorem cell2_arrivals :
    iter 77 2704402 = 1 ∧ iter 123 24339617 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2704402 ↔ P 24339617 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 122, value 2. -/
theorem cell2_meet : iter 122 2704402 = iter 122 24339617 := by
  decide +kernel
/-- Cell 3 at j = 586: u = 11 + 586*16 = 9387, B = 5406994, arrivals 151/151. -/
theorem cell3_arrivals :
    iter 151 5406994 = 1 ∧ iter 151 48662945 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5406994 ↔ P 48662945 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 49, value 73244. -/
theorem cell3_meet : iter 49 5406994 = iter 49 48662945 := by
  decide +kernel
/-- Cell 4 at j = 586: u = 19 + 586*32 = 18771, B = 10812178, arrivals 95/179. -/
theorem cell4_arrivals :
    iter 95 10812178 = 1 ∧ iter 179 97309601 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10812178 ↔ P 97309601 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 178, value 2. -/
theorem cell4_meet : iter 178 10812178 = iter 178 97309601 := by
  decide +kernel
/-- Cell 5 at j = 586: u = 3 + 586*64 = 37507, B = 21604114, arrivals 96/99. -/
theorem cell5_arrivals :
    iter 96 21604114 = 1 ∧ iter 99 194437025 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21604114 ↔ P 194437025 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 21604114 ≠ iter k 194437025 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 586: u = 99 + 586*128 = 75107, B = 43261714, arrivals 127/127. -/
theorem cell6_arrivals :
    iter 127 43261714 = 1 ∧ iter 127 389355425 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 43261714 ↔ P 389355425 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 24, value 4111121. -/
theorem cell6_meet : iter 24 43261714 = iter 24 389355425 := by
  decide +kernel
/-- Cell 7 at j = 586: u = 35 + 586*256 = 150051, B = 86429458, arrivals 101/117. -/
theorem cell7_arrivals :
    iter 101 86429458 = 1 ∧ iter 117 777865121 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 86429458 ↔ P 777865121 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 116, value 2. -/
theorem cell7_meet : iter 116 86429458 = iter 116 777865121 := by
  decide +kernel
/-- Cell 8 at j = 586: u = 419 + 586*512 = 300451, B = 173059858, arrivals 129/129. -/
theorem cell8_arrivals :
    iter 129 173059858 = 1 ∧ iter 129 1557538721 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 173059858 ↔ P 1557538721 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 27, value 6167144. -/
theorem cell8_meet : iter 27 173059858 = iter 27 1557538721 := by
  decide +kernel
/-- Cell 9 at j = 586: u = 675 + 586*1024 = 600739, B = 346025746, arrivals 168/103. -/
theorem cell9_arrivals :
    iter 168 346025746 = 1 ∧ iter 103 3114231713 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 346025746 ↔ P 3114231713 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 346025746 ≠ iter k 3114231713 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 586: u = 163 + 586*2048 = 1200291, B = 691367698, arrivals 101/104. -/
theorem cell10_arrivals :
    iter 101 691367698 = 1 ∧ iter 104 6222309281 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 691367698 ↔ P 6222309281 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 691367698 ≠ iter k 6222309281 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 586: u = 1187 + 586*4096 = 2401443, B = 1383231250, arrivals 140/140. -/
theorem cell11_arrivals :
    iter 140 1383231250 = 1 ∧ iter 140 12449081249 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1383231250 ↔ P 12449081249 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 130, value 11. -/
theorem cell11_meet : iter 130 1383231250 = iter 130 12449081249 := by
  decide +kernel
/-- Cell 12 at j = 586: u = 7331 + 586*8192 = 4807843, B = 2769317650, arrivals 160/125. -/
theorem cell12_arrivals :
    iter 160 2769317650 = 1 ∧ iter 125 24923858849 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2769317650 ↔ P 24923858849 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 2769317650 ≠ iter k 24923858849 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 586: u = 3235 + 586*16384 = 9604259, B = 5532053266, arrivals 142/142. -/
theorem cell13_arrivals :
    iter 142 5532053266 = 1 ∧ iter 142 49788479393 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5532053266 ↔ P 49788479393 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 72, value 527492. -/
theorem cell13_meet : iter 72 5532053266 = iter 72 49788479393 := by
  decide +kernel
/-- Cell 14 at j = 586: u = 11427 + 586*32768 = 19213475, B = 11066961682, arrivals 162/157. -/
theorem cell14_arrivals :
    iter 162 11066961682 = 1 ∧ iter 157 99602655137 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11066961682 ↔ P 99602655137 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 11066961682 ≠ iter k 99602655137 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 586: u = 27811 + 586*131072 = 76836003, B = 44257537810, arrivals 191/159. -/
theorem cell16_arrivals :
    iter 191 44257537810 = 1 ∧ iter 159 398317840289 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 44257537810 ↔ P 398317840289 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 190, value 2. -/
theorem cell16_meet : iter 190 44257537810 = iter 190 398317840289 := by
  decide +kernel
/-- Cell 17 at j = 586: u = 224419 + 586*262144 = 153840803, B = 88612302610, arrivals 130/111. -/
theorem cell17_arrivals :
    iter 130 88612302610 = 1 ∧ iter 111 797510723489 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 88612302610 ↔ P 797510723489 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 88612302610 ≠ iter k 797510723489 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 586: u = 93347 + 586*524288 = 307326115, B = 177019842322, arrivals 250/250. -/
theorem cell18_arrivals :
    iter 250 177019842322 = 1 ∧ iter 250 1593178580897 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 177019842322 ↔ P 1593178580897 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 57, value 9366689. -/
theorem cell18_meet : iter 57 177019842322 = iter 57 1593178580897 := by
  decide +kernel
/-- Cell 28 at j = 586: u = 409824419 + 586*452984832 = 265858935971, B = 153134747119378, arrivals 209/182. -/
theorem cell28_arrivals :
    iter 209 153134747119378 = 1 ∧ iter 182 1378212724074401 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 153134747119378 ↔ P 1378212724074401 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 153134747119378 ≠ iter k 1378212724074401 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 586: [1, 5, 9, 10, 12, 14, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1350802 ≠ iter k 12157217 ∧
    iter k 21604114 ≠ iter k 194437025 ∧
    iter k 346025746 ≠ iter k 3114231713 ∧
    iter k 691367698 ≠ iter k 6222309281 ∧
    iter k 2769317650 ≠ iter k 24923858849 ∧
    iter k 11066961682 ≠ iter k 99602655137 ∧
    iter k 88612302610 ≠ iter k 797510723489 ∧
    iter k 153134747119378 ≠ iter k 1378212724074401 :=
  ⟨cell1_never_meet k, cell5_never_meet k, cell9_never_meet k, cell10_never_meet k, cell12_never_meet k, cell14_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ586
