set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1942.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1942, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1942 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1942.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1942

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










/-- Cell 0 at j = 1942: u = 0 + 1942*2 = 3884, B = 2237266, arrivals 107/221. -/
theorem cell0_arrivals :
    iter 107 2237266 = 1 ∧ iter 221 20135393 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2237266 ↔ P 20135393 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 220, value 2. -/
theorem cell0_meet : iter 220 2237266 = iter 220 20135393 := by
  decide +kernel
/-- Cell 1 at j = 1942: u = 1 + 1942*4 = 7769, B = 4475026, arrivals 81/119. -/
theorem cell1_arrivals :
    iter 81 4475026 = 1 ∧ iter 119 40275233 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4475026 ↔ P 40275233 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 118, value 2. -/
theorem cell1_meet : iter 118 4475026 = iter 118 40275233 := by
  decide +kernel
/-- Cell 2 at j = 1942: u = 7 + 1942*8 = 15543, B = 8952850, arrivals 109/185. -/
theorem cell2_arrivals :
    iter 109 8952850 = 1 ∧ iter 185 80575649 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8952850 ↔ P 80575649 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 184, value 2. -/
theorem cell2_meet : iter 184 8952850 = iter 184 80575649 := by
  decide +kernel
/-- Cell 3 at j = 1942: u = 11 + 1942*16 = 31083, B = 17903890, arrivals 167/186. -/
theorem cell3_arrivals :
    iter 167 17903890 = 1 ∧ iter 186 161135009 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17903890 ↔ P 161135009 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 17903890 ≠ iter k 161135009 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1942: u = 19 + 1942*32 = 62163, B = 35805970, arrivals 84/271. -/
theorem cell4_arrivals :
    iter 84 35805970 = 1 ∧ iter 271 322253729 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35805970 ↔ P 322253729 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 35805970 ≠ iter k 322253729 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1942: u = 3 + 1942*64 = 124291, B = 71591698, arrivals 85/85. -/
theorem cell5_arrivals :
    iter 85 71591698 = 1 ∧ iter 85 644325281 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 71591698 ↔ P 644325281 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 27, value 850412. -/
theorem cell5_meet : iter 27 71591698 = iter 27 644325281 := by
  decide +kernel
/-- Cell 6 at j = 1942: u = 99 + 1942*128 = 248675, B = 143236882, arrivals 170/151. -/
theorem cell6_arrivals :
    iter 170 143236882 = 1 ∧ iter 151 1289131937 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 143236882 ↔ P 1289131937 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 143236882 ≠ iter k 1289131937 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1942: u = 35 + 1942*256 = 497187, B = 286379794, arrivals 236/87. -/
theorem cell7_arrivals :
    iter 236 286379794 = 1 ∧ iter 87 2577418145 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 286379794 ↔ P 2577418145 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 286379794 ≠ iter k 2577418145 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 1942: u = 419 + 1942*512 = 994723, B = 572960530, arrivals 237/145. -/
theorem cell8_arrivals :
    iter 237 572960530 = 1 ∧ iter 145 5156644769 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 572960530 ↔ P 5156644769 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 236, value 2. -/
theorem cell8_meet : iter 236 572960530 = iter 236 5156644769 := by
  decide +kernel
/-- Cell 9 at j = 1942: u = 675 + 1942*1024 = 1989283, B = 1145827090, arrivals 168/184. -/
theorem cell9_arrivals :
    iter 168 1145827090 = 1 ∧ iter 184 10312443809 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1145827090 ↔ P 10312443809 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 183, value 2. -/
theorem cell9_meet : iter 183 1145827090 = iter 183 10312443809 := by
  decide +kernel
/-- Cell 10 at j = 1942: u = 163 + 1942*2048 = 3977379, B = 2290970386, arrivals 117/147. -/
theorem cell10_arrivals :
    iter 117 2290970386 = 1 ∧ iter 147 20618733473 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2290970386 ↔ P 20618733473 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 146, value 2. -/
theorem cell10_meet : iter 146 2290970386 = iter 146 20618733473 := by
  decide +kernel
/-- Cell 11 at j = 1942: u = 1187 + 1942*4096 = 7955619, B = 4582436626, arrivals 194/194. -/
theorem cell11_arrivals :
    iter 194 4582436626 = 1 ∧ iter 194 41241929633 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4582436626 ↔ P 41241929633 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 44, value 24522545. -/
theorem cell11_meet : iter 44 4582436626 = iter 44 41241929633 := by
  decide +kernel
/-- Cell 12 at j = 1942: u = 7331 + 1942*8192 = 15916195, B = 9167728402, arrivals 195/195. -/
theorem cell12_arrivals :
    iter 195 9167728402 = 1 ∧ iter 195 82509555617 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9167728402 ↔ P 82509555617 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 39, value 6460625. -/
theorem cell12_meet : iter 39 9167728402 = iter 39 82509555617 := by
  decide +kernel
/-- Cell 13 at j = 1942: u = 3235 + 1942*16384 = 31820963, B = 18328874770, arrivals 288/207. -/
theorem cell13_arrivals :
    iter 288 18328874770 = 1 ∧ iter 207 164959872929 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18328874770 ↔ P 164959872929 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 18328874770 ≠ iter k 164959872929 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1942: u = 11427 + 1942*32768 = 63646883, B = 36660604690, arrivals 121/170. -/
theorem cell14_arrivals :
    iter 121 36660604690 = 1 ∧ iter 170 329945442209 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36660604690 ↔ P 329945442209 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 36660604690 ≠ iter k 329945442209 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1942: u = 27811 + 1942*131072 = 254569635, B = 146632109842, arrivals 126/199. -/
theorem cell16_arrivals :
    iter 126 146632109842 = 1 ∧ iter 199 1319688988577 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 146632109842 ↔ P 1319688988577 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 146632109842 ≠ iter k 1319688988577 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1942: u = 224419 + 1942*262144 = 509308067, B = 293361446674, arrivals 181/238. -/
theorem cell17_arrivals :
    iter 181 293361446674 = 1 ∧ iter 238 2640253020065 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 293361446674 ↔ P 2640253020065 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 293361446674 ≠ iter k 2640253020065 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1942: u = 93347 + 1942*524288 = 1018260643, B = 586518130450, arrivals 201/247. -/
theorem cell18_arrivals :
    iter 201 586518130450 = 1 ∧ iter 247 5278663174049 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 586518130450 ↔ P 5278663174049 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 246, value 2. -/
theorem cell18_meet : iter 246 586518130450 = iter 246 5278663174049 := by
  decide +kernel
/-- Cell 28 at j = 1942: u = 409824419 + 1942*452984832 = 880106368163, B = 506941268061970, arrivals 217/217. -/
theorem cell28_arrivals :
    iter 217 506941268061970 = 1 ∧ iter 217 4562471412557729 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 506941268061970 ↔ P 4562471412557729 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 180, value 25985. -/
theorem cell28_meet : iter 180 506941268061970 = iter 180 4562471412557729 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 1942: [3, 4, 6, 7, 13, 14, 16, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 17903890 ≠ iter k 161135009 ∧
    iter k 35805970 ≠ iter k 322253729 ∧
    iter k 143236882 ≠ iter k 1289131937 ∧
    iter k 286379794 ≠ iter k 2577418145 ∧
    iter k 18328874770 ≠ iter k 164959872929 ∧
    iter k 36660604690 ≠ iter k 329945442209 ∧
    iter k 146632109842 ≠ iter k 1319688988577 ∧
    iter k 293361446674 ≠ iter k 2640253020065 :=
  ⟨cell3_never_meet k, cell4_never_meet k, cell6_never_meet k, cell7_never_meet k, cell13_never_meet k, cell14_never_meet k, cell16_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ1942
