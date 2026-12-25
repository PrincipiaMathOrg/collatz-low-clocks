set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1100.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1100, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1100 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1100.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1100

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










/-- Cell 0 at j = 1100: u = 0 + 1100*2 = 2200, B = 1267282, arrivals 60/179. -/
theorem cell0_arrivals :
    iter 60 1267282 = 1 ∧ iter 179 11405537 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1267282 ↔ P 11405537 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1267282 ≠ iter k 11405537 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1100: u = 1 + 1100*4 = 4401, B = 2535058, arrivals 161/104. -/
theorem cell1_arrivals :
    iter 161 2535058 = 1 ∧ iter 104 22815521 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2535058 ↔ P 22815521 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 2535058 ≠ iter k 22815521 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1100: u = 7 + 1100*8 = 8807, B = 5072914, arrivals 59/105. -/
theorem cell2_arrivals :
    iter 59 5072914 = 1 ∧ iter 105 45656225 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5072914 ↔ P 45656225 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 104, value 2. -/
theorem cell2_meet : iter 104 5072914 = iter 104 45656225 := by
  decide +kernel
/-- Cell 3 at j = 1100: u = 11 + 1100*16 = 17611, B = 10144018, arrivals 171/182. -/
theorem cell3_arrivals :
    iter 171 10144018 = 1 ∧ iter 182 91296161 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10144018 ↔ P 91296161 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 10144018 ≠ iter k 91296161 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1100: u = 19 + 1100*32 = 35219, B = 20286226, arrivals 75/107. -/
theorem cell4_arrivals :
    iter 75 20286226 = 1 ∧ iter 107 182576033 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20286226 ↔ P 182576033 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 106, value 2. -/
theorem cell4_meet : iter 106 20286226 = iter 106 182576033 := by
  decide +kernel
/-- Cell 5 at j = 1100: u = 3 + 1100*64 = 70403, B = 40552210, arrivals 76/62. -/
theorem cell5_arrivals :
    iter 76 40552210 = 1 ∧ iter 62 364969889 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 40552210 ↔ P 364969889 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 75, value 2. -/
theorem cell5_meet : iter 75 40552210 = iter 75 364969889 := by
  decide +kernel
/-- Cell 6 at j = 1100: u = 99 + 1100*128 = 140899, B = 81157906, arrivals 139/77. -/
theorem cell6_arrivals :
    iter 139 81157906 = 1 ∧ iter 77 730421153 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 81157906 ↔ P 730421153 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 138, value 2. -/
theorem cell6_meet : iter 138 81157906 = iter 138 730421153 := by
  decide +kernel
/-- Cell 7 at j = 1100: u = 35 + 1100*256 = 281635, B = 162221842, arrivals 167/167. -/
theorem cell7_arrivals :
    iter 167 162221842 = 1 ∧ iter 167 1459996577 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 162221842 ↔ P 1459996577 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 16240502. -/
theorem cell7_meet : iter 16 162221842 = iter 16 1459996577 := by
  decide +kernel
/-- Cell 8 at j = 1100: u = 419 + 1100*512 = 563619, B = 324644626, arrivals 168/84. -/
theorem cell8_arrivals :
    iter 168 324644626 = 1 ∧ iter 84 2921801633 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 324644626 ↔ P 2921801633 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 167, value 2. -/
theorem cell8_meet : iter 167 324644626 = iter 167 2921801633 := by
  decide +kernel
/-- Cell 9 at j = 1100: u = 675 + 1100*1024 = 1127075, B = 649195282, arrivals 96/96. -/
theorem cell9_arrivals :
    iter 96 649195282 = 1 ∧ iter 96 5842757537 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 649195282 ↔ P 5842757537 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 47, value 16085. -/
theorem cell9_meet : iter 47 649195282 = iter 47 5842757537 := by
  decide +kernel
/-- Cell 10 at j = 1100: u = 163 + 1100*2048 = 2252963, B = 1297706770, arrivals 70/189. -/
theorem cell10_arrivals :
    iter 70 1297706770 = 1 ∧ iter 189 11679360929 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1297706770 ↔ P 11679360929 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1297706770 ≠ iter k 11679360929 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1100: u = 1187 + 1100*4096 = 4506787, B = 2595909394, arrivals 266/209. -/
theorem cell11_arrivals :
    iter 266 2595909394 = 1 ∧ iter 209 23363184545 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2595909394 ↔ P 23363184545 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 2595909394 ≠ iter k 23363184545 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1100: u = 7331 + 1100*8192 = 9018531, B = 5194673938, arrivals 191/191. -/
theorem cell12_arrivals :
    iter 191 5194673938 = 1 ∧ iter 191 46752065441 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5194673938 ↔ P 46752065441 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 75, value 557237. -/
theorem cell12_meet : iter 75 5194673938 = iter 75 46752065441 := by
  decide +kernel
/-- Cell 13 at j = 1100: u = 3235 + 1100*16384 = 18025635, B = 10382765842, arrivals 181/200. -/
theorem cell13_arrivals :
    iter 181 10382765842 = 1 ∧ iter 200 93444892577 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10382765842 ↔ P 93444892577 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 10382765842 ≠ iter k 93444892577 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1100: u = 11427 + 1100*32768 = 36056227, B = 20768386834, arrivals 182/182. -/
theorem cell14_arrivals :
    iter 182 20768386834 = 1 ∧ iter 182 186915481505 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20768386834 ↔ P 186915481505 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 88, value 198254. -/
theorem cell14_meet : iter 88 20768386834 = iter 88 186915481505 := by
  decide +kernel
/-- Cell 16 at j = 1100: u = 27811 + 1100*131072 = 144207011, B = 83063238418, arrivals 111/214. -/
theorem cell16_arrivals :
    iter 111 83063238418 = 1 ∧ iter 214 747569145761 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 83063238418 ↔ P 747569145761 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 83063238418 ≠ iter k 747569145761 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1100: u = 224419 + 1100*262144 = 288582819, B = 166223703826, arrivals 93/196. -/
theorem cell17_arrivals :
    iter 93 166223703826 = 1 ∧ iter 196 1496013334433 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 166223703826 ↔ P 1496013334433 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 166223703826 ≠ iter k 1496013334433 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1100: u = 93347 + 1100*524288 = 576810147, B = 332242644754, arrivals 159/205. -/
theorem cell18_arrivals :
    iter 159 332242644754 = 1 ∧ iter 205 2990183802785 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 332242644754 ↔ P 2990183802785 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 204, value 2. -/
theorem cell18_meet : iter 204 332242644754 = iter 204 2990183802785 := by
  decide +kernel
/-- Cell 28 at j = 1100: u = 409824419 + 1100*452984832 = 498693139619, B = 287247248420626, arrivals 164/164. -/
theorem cell28_arrivals :
    iter 164 287247248420626 = 1 ∧ iter 164 2585225235785633 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 287247248420626 ↔ P 2585225235785633 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 46, value 128098392698. -/
theorem cell28_meet : iter 46 287247248420626 = iter 46 2585225235785633 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 1100: [0, 1, 3, 10, 11, 13, 16, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1267282 ≠ iter k 11405537 ∧
    iter k 2535058 ≠ iter k 22815521 ∧
    iter k 10144018 ≠ iter k 91296161 ∧
    iter k 1297706770 ≠ iter k 11679360929 ∧
    iter k 2595909394 ≠ iter k 23363184545 ∧
    iter k 10382765842 ≠ iter k 93444892577 ∧
    iter k 83063238418 ≠ iter k 747569145761 ∧
    iter k 166223703826 ≠ iter k 1496013334433 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell3_never_meet k, cell10_never_meet k, cell11_never_meet k, cell13_never_meet k, cell16_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ1100
