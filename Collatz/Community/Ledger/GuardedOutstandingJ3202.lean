set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3202.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3202, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3202 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3202.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3202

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










/-- Cell 0 at j = 3202: u = 0 + 3202*2 = 6404, B = 3688786, arrivals 125/141. -/
theorem cell0_arrivals :
    iter 125 3688786 = 1 ∧ iter 141 33199073 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3688786 ↔ P 33199073 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 140, value 2. -/
theorem cell0_meet : iter 140 3688786 = iter 140 33199073 := by
  decide +kernel
/-- Cell 1 at j = 3202: u = 1 + 3202*4 = 12809, B = 7378066, arrivals 96/58. -/
theorem cell1_arrivals :
    iter 96 7378066 = 1 ∧ iter 58 66402593 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7378066 ↔ P 66402593 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 95, value 2. -/
theorem cell1_meet : iter 95 7378066 = iter 95 66402593 := by
  decide +kernel
/-- Cell 2 at j = 3202: u = 7 + 3202*8 = 25623, B = 14758930, arrivals 135/135. -/
theorem cell2_arrivals :
    iter 135 14758930 = 1 ∧ iter 135 132830369 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14758930 ↔ P 132830369 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 49, value 22214. -/
theorem cell2_meet : iter 49 14758930 = iter 49 132830369 := by
  decide +kernel
/-- Cell 3 at j = 3202: u = 11 + 3202*16 = 51243, B = 29516050, arrivals 136/212. -/
theorem cell3_arrivals :
    iter 136 29516050 = 1 ∧ iter 212 265644449 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29516050 ↔ P 265644449 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 211, value 2. -/
theorem cell3_meet : iter 211 29516050 = iter 211 265644449 := by
  decide +kernel
/-- Cell 4 at j = 3202: u = 19 + 3202*32 = 102483, B = 59030290, arrivals 64/64. -/
theorem cell4_arrivals :
    iter 64 59030290 = 1 ∧ iter 64 531272609 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 59030290 ↔ P 531272609 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 51, value 92. -/
theorem cell4_meet : iter 51 59030290 = iter 51 531272609 := by
  decide +kernel
/-- Cell 5 at j = 3202: u = 3 + 3202*64 = 204931, B = 118040338, arrivals 176/130. -/
theorem cell5_arrivals :
    iter 176 118040338 = 1 ∧ iter 130 1062363041 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 118040338 ↔ P 1062363041 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 175, value 2. -/
theorem cell5_meet : iter 175 118040338 = iter 175 1062363041 := by
  decide +kernel
/-- Cell 6 at j = 3202: u = 99 + 3202*128 = 409955, B = 236134162, arrivals 139/166. -/
theorem cell6_arrivals :
    iter 139 236134162 = 1 ∧ iter 166 2125207457 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 236134162 ↔ P 2125207457 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 236134162 ≠ iter k 2125207457 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3202: u = 35 + 3202*256 = 819747, B = 472174354, arrivals 178/178. -/
theorem cell7_arrivals :
    iter 178 472174354 = 1 ∧ iter 178 4249569185 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 472174354 ↔ P 4249569185 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 47, value 105284. -/
theorem cell7_meet : iter 47 472174354 = iter 47 4249569185 := by
  decide +kernel
/-- Cell 8 at j = 3202: u = 419 + 3202*512 = 1639843, B = 944549650, arrivals 168/149. -/
theorem cell8_arrivals :
    iter 168 944549650 = 1 ∧ iter 149 8500946849 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 944549650 ↔ P 8500946849 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 944549650 ≠ iter k 8500946849 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3202: u = 675 + 3202*1024 = 3279523, B = 1889005330, arrivals 188/188. -/
theorem cell9_arrivals :
    iter 188 1889005330 = 1 ∧ iter 188 17001047969 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1889005330 ↔ P 17001047969 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 38, value 23961746. -/
theorem cell9_meet : iter 38 1889005330 = iter 38 17001047969 := by
  decide +kernel
/-- Cell 10 at j = 3202: u = 163 + 3202*2048 = 6557859, B = 3777326866, arrivals 151/208. -/
theorem cell10_arrivals :
    iter 151 3777326866 = 1 ∧ iter 208 33995941793 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3777326866 ↔ P 33995941793 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3777326866 ≠ iter k 33995941793 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3202: u = 1187 + 3202*4096 = 13116579, B = 7555149586, arrivals 190/152. -/
theorem cell11_arrivals :
    iter 190 7555149586 = 1 ∧ iter 152 67996346273 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7555149586 ↔ P 67996346273 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 189, value 2. -/
theorem cell11_meet : iter 189 7555149586 = iter 189 67996346273 := by
  decide +kernel
/-- Cell 12 at j = 3202: u = 7331 + 3202*8192 = 26238115, B = 15113154322, arrivals 221/121. -/
theorem cell12_arrivals :
    iter 221 15113154322 = 1 ∧ iter 121 136018388897 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15113154322 ↔ P 136018388897 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 220, value 2. -/
theorem cell12_meet : iter 220 15113154322 = iter 220 136018388897 := by
  decide +kernel
/-- Cell 13 at j = 3202: u = 3235 + 3202*16384 = 52464803, B = 30219726610, arrivals 108/222. -/
theorem cell13_arrivals :
    iter 108 30219726610 = 1 ∧ iter 222 271977539489 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30219726610 ↔ P 271977539489 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 221, value 2. -/
theorem cell13_meet : iter 221 30219726610 = iter 221 271977539489 := by
  decide +kernel
/-- Cell 14 at j = 3202: u = 11427 + 3202*32768 = 104934563, B = 60442308370, arrivals 109/147. -/
theorem cell14_arrivals :
    iter 109 60442308370 = 1 ∧ iter 147 543980775329 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 60442308370 ↔ P 543980775329 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 146, value 2. -/
theorem cell14_meet : iter 146 60442308370 = iter 146 543980775329 := by
  decide +kernel
/-- Cell 16 at j = 3202: u = 27811 + 3202*131072 = 419720355, B = 241758924562, arrivals 195/195. -/
theorem cell16_arrivals :
    iter 195 241758924562 = 1 ∧ iter 195 2175830321057 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 241758924562 ↔ P 2175830321057 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 30, value 358970663. -/
theorem cell16_meet : iter 30 241758924562 = iter 30 2175830321057 := by
  decide +kernel
/-- Cell 17 at j = 3202: u = 224419 + 3202*262144 = 839609507, B = 483615076114, arrivals 126/326. -/
theorem cell17_arrivals :
    iter 126 483615076114 = 1 ∧ iter 326 4352535685025 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 483615076114 ↔ P 4352535685025 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 325, value 2. -/
theorem cell17_meet : iter 325 483615076114 = iter 325 4352535685025 := by
  decide +kernel
/-- Cell 18 at j = 3202: u = 93347 + 3202*524288 = 1678863523, B = 967025389330, arrivals 227/246. -/
theorem cell18_arrivals :
    iter 227 967025389330 = 1 ∧ iter 246 8703228503969 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 967025389330 ↔ P 8703228503969 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 967025389330 ≠ iter k 8703228503969 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3202: u = 409824419 + 3202*452984832 = 1450867256483, B = 835699539734290, arrivals 205/232. -/
theorem cell28_arrivals :
    iter 205 835699539734290 = 1 ∧ iter 232 7521295857608609 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 835699539734290 ↔ P 7521295857608609 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 835699539734290 ≠ iter k 7521295857608609 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 5 opposite-parity cells at j = 3202: [6, 8, 10, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 236134162 ≠ iter k 2125207457 ∧
    iter k 944549650 ≠ iter k 8500946849 ∧
    iter k 3777326866 ≠ iter k 33995941793 ∧
    iter k 967025389330 ≠ iter k 8703228503969 ∧
    iter k 835699539734290 ≠ iter k 7521295857608609 :=
  ⟨cell6_never_meet k, cell8_never_meet k, cell10_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3202
