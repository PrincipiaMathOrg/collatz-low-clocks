set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1363.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1363, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1363 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1363.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1363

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










/-- Cell 0 at j = 1363: u = 0 + 1363*2 = 2726, B = 1570258, arrivals 100/89. -/
theorem cell0_arrivals :
    iter 100 1570258 = 1 ∧ iter 89 14132321 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1570258 ↔ P 14132321 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1570258 ≠ iter k 14132321 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1363: u = 1 + 1363*4 = 5453, B = 3141010, arrivals 90/128. -/
theorem cell1_arrivals :
    iter 90 3141010 = 1 ∧ iter 128 28269089 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3141010 ↔ P 28269089 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 127, value 2. -/
theorem cell1_meet : iter 127 3141010 = iter 127 28269089 := by
  decide +kernel
/-- Cell 2 at j = 1363: u = 7 + 1363*8 = 10911, B = 6284818, arrivals 129/232. -/
theorem cell2_arrivals :
    iter 129 6284818 = 1 ∧ iter 232 56563361 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6284818 ↔ P 56563361 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 6284818 ≠ iter k 56563361 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1363: u = 11 + 1363*16 = 21819, B = 12567826, arrivals 95/95. -/
theorem cell3_arrivals :
    iter 95 12567826 = 1 ∧ iter 95 113110433 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12567826 ↔ P 113110433 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 33, value 566831. -/
theorem cell3_meet : iter 33 12567826 = iter 33 113110433 := by
  decide +kernel
/-- Cell 4 at j = 1363: u = 19 + 1363*32 = 43635, B = 25133842, arrivals 93/188. -/
theorem cell4_arrivals :
    iter 93 25133842 = 1 ∧ iter 188 226204577 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25133842 ↔ P 226204577 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 25133842 ≠ iter k 226204577 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1363: u = 3 + 1363*64 = 87235, B = 50247442, arrivals 132/159. -/
theorem cell5_arrivals :
    iter 132 50247442 = 1 ∧ iter 159 452226977 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 50247442 ↔ P 452226977 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 50247442 ≠ iter k 452226977 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1363: u = 99 + 1363*128 = 174563, B = 100548370, arrivals 122/160. -/
theorem cell6_arrivals :
    iter 122 100548370 = 1 ∧ iter 160 904935329 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 100548370 ↔ P 904935329 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 159, value 2. -/
theorem cell6_meet : iter 159 100548370 = iter 159 904935329 := by
  decide +kernel
/-- Cell 7 at j = 1363: u = 35 + 1363*256 = 348963, B = 201002770, arrivals 126/126. -/
theorem cell7_arrivals :
    iter 126 201002770 = 1 ∧ iter 126 1809024929 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 201002770 ↔ P 1809024929 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 19, value 67915037. -/
theorem cell7_meet : iter 19 201002770 = iter 19 1809024929 := by
  decide +kernel
/-- Cell 8 at j = 1363: u = 419 + 1363*512 = 698275, B = 402206482, arrivals 116/124. -/
theorem cell8_arrivals :
    iter 116 402206482 = 1 ∧ iter 124 3619858337 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 402206482 ↔ P 3619858337 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 123, value 2. -/
theorem cell8_meet : iter 123 402206482 = iter 123 3619858337 := by
  decide +kernel
/-- Cell 9 at j = 1363: u = 675 + 1363*1024 = 1396387, B = 804318994, arrivals 101/163. -/
theorem cell9_arrivals :
    iter 101 804318994 = 1 ∧ iter 163 7238870945 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 804318994 ↔ P 7238870945 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 162, value 2. -/
theorem cell9_meet : iter 162 804318994 = iter 162 7238870945 := by
  decide +kernel
/-- Cell 10 at j = 1363: u = 163 + 1363*2048 = 2791587, B = 1607954194, arrivals 99/164. -/
theorem cell10_arrivals :
    iter 99 1607954194 = 1 ∧ iter 164 14471587745 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1607954194 ↔ P 14471587745 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1607954194 ≠ iter k 14471587745 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1363: u = 1187 + 1363*4096 = 5584035, B = 3216404242, arrivals 165/138. -/
theorem cell11_arrivals :
    iter 165 3216404242 = 1 ∧ iter 138 28947638177 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3216404242 ↔ P 28947638177 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 3216404242 ≠ iter k 28947638177 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1363: u = 7331 + 1363*8192 = 11173027, B = 6435663634, arrivals 128/128. -/
theorem cell12_arrivals :
    iter 128 6435663634 = 1 ∧ iter 128 57920972705 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6435663634 ↔ P 57920972705 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 61, value 1723943. -/
theorem cell12_meet : iter 61 6435663634 = iter 61 57920972705 := by
  decide +kernel
/-- Cell 13 at j = 1363: u = 3235 + 1363*16384 = 22334627, B = 12864745234, arrivals 159/102. -/
theorem cell13_arrivals :
    iter 159 12864745234 = 1 ∧ iter 102 115782707105 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12864745234 ↔ P 115782707105 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 12864745234 ≠ iter k 115782707105 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1363: u = 11427 + 1363*32768 = 44674211, B = 25732345618, arrivals 179/179. -/
theorem cell14_arrivals :
    iter 179 25732345618 = 1 ∧ iter 179 231591110561 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25732345618 ↔ P 231591110561 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 82, value 21566. -/
theorem cell14_meet : iter 82 25732345618 = iter 82 231591110561 := by
  decide +kernel
/-- Cell 16 at j = 1363: u = 27811 + 1363*131072 = 178678947, B = 102919073554, arrivals 208/208. -/
theorem cell16_arrivals :
    iter 208 102919073554 = 1 ∧ iter 208 926271661985 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 102919073554 ↔ P 926271661985 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 30, value 458451677. -/
theorem cell16_meet : iter 30 102919073554 = iter 30 926271661985 := by
  decide +kernel
/-- Cell 17 at j = 1363: u = 224419 + 1363*262144 = 357526691, B = 205935374098, arrivals 106/247. -/
theorem cell17_arrivals :
    iter 106 205935374098 = 1 ∧ iter 247 1853418366881 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 205935374098 ↔ P 1853418366881 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 205935374098 ≠ iter k 1853418366881 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1363: u = 93347 + 1363*524288 = 714697891, B = 411665985298, arrivals 107/183. -/
theorem cell18_arrivals :
    iter 107 411665985298 = 1 ∧ iter 183 3704993867681 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 411665985298 ↔ P 3704993867681 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 182, value 2. -/
theorem cell18_meet : iter 182 411665985298 = iter 182 3704993867681 := by
  decide +kernel
/-- Cell 28 at j = 1363: u = 409824419 + 1363*452984832 = 617828150435, B = 355869014650642, arrivals 253/223. -/
theorem cell28_arrivals :
    iter 253 355869014650642 = 1 ∧ iter 223 3202821131855777 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 355869014650642 ↔ P 3202821131855777 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 252, value 2. -/
theorem cell28_meet : iter 252 355869014650642 = iter 252 3202821131855777 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 1363: [0, 2, 4, 5, 10, 11, 13, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1570258 ≠ iter k 14132321 ∧
    iter k 6284818 ≠ iter k 56563361 ∧
    iter k 25133842 ≠ iter k 226204577 ∧
    iter k 50247442 ≠ iter k 452226977 ∧
    iter k 1607954194 ≠ iter k 14471587745 ∧
    iter k 3216404242 ≠ iter k 28947638177 ∧
    iter k 12864745234 ≠ iter k 115782707105 ∧
    iter k 205935374098 ≠ iter k 1853418366881 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell4_never_meet k, cell5_never_meet k, cell10_never_meet k, cell11_never_meet k, cell13_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ1363
