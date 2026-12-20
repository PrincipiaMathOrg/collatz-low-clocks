set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 509.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 509, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 509 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 509.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ509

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










/-- Cell 0 at j = 509: u = 0 + 509*2 = 1018, B = 586450, arrivals 105/200. -/
theorem cell0_arrivals :
    iter 105 586450 = 1 ∧ iter 200 5278049 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 586450 ↔ P 5278049 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 586450 ≠ iter k 5278049 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 509: u = 1 + 509*4 = 2037, B = 1173394, arrivals 144/182. -/
theorem cell1_arrivals :
    iter 144 1173394 = 1 ∧ iter 182 10560545 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1173394 ↔ P 10560545 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 181, value 2. -/
theorem cell1_meet : iter 181 1173394 = iter 181 10560545 := by
  decide +kernel
/-- Cell 2 at j = 509: u = 7 + 509*8 = 4079, B = 2349586, arrivals 115/153. -/
theorem cell2_arrivals :
    iter 115 2349586 = 1 ∧ iter 153 21146273 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2349586 ↔ P 21146273 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 152, value 2. -/
theorem cell2_meet : iter 152 2349586 = iter 152 21146273 := by
  decide +kernel
/-- Cell 3 at j = 509: u = 11 + 509*16 = 8155, B = 4697362, arrivals 135/146. -/
theorem cell3_arrivals :
    iter 135 4697362 = 1 ∧ iter 146 42276257 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4697362 ↔ P 42276257 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 4697362 ≠ iter k 42276257 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 509: u = 19 + 509*32 = 16307, B = 9392914, arrivals 147/128. -/
theorem cell4_arrivals :
    iter 147 9392914 = 1 ∧ iter 128 84536225 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9392914 ↔ P 84536225 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 9392914 ≠ iter k 84536225 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 509: u = 3 + 509*64 = 32579, B = 18765586, arrivals 137/137. -/
theorem cell5_arrivals :
    iter 137 18765586 = 1 ∧ iter 137 168890273 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18765586 ↔ P 168890273 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 25, value 8024744. -/
theorem cell5_meet : iter 25 18765586 = iter 25 168890273 := by
  decide +kernel
/-- Cell 6 at j = 509: u = 99 + 509*128 = 65251, B = 37584658, arrivals 138/138. -/
theorem cell6_arrivals :
    iter 138 37584658 = 1 ∧ iter 138 338261921 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37584658 ↔ P 338261921 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 25, value 1785818. -/
theorem cell6_meet : iter 25 37584658 = iter 25 338261921 := by
  decide +kernel
/-- Cell 7 at j = 509: u = 35 + 509*256 = 130339, B = 75075346, arrivals 120/120. -/
theorem cell7_arrivals :
    iter 120 75075346 = 1 ∧ iter 120 675678113 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 75075346 ↔ P 675678113 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 26, value 1783586. -/
theorem cell7_meet : iter 26 75075346 = iter 26 675678113 := by
  decide +kernel
/-- Cell 8 at j = 509: u = 419 + 509*512 = 261027, B = 150351634, arrivals 75/124. -/
theorem cell8_arrivals :
    iter 75 150351634 = 1 ∧ iter 124 1353164705 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 150351634 ↔ P 1353164705 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 150351634 ≠ iter k 1353164705 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 509: u = 675 + 509*1024 = 521891, B = 300609298, arrivals 125/125. -/
theorem cell9_arrivals :
    iter 125 300609298 = 1 ∧ iter 125 2705483681 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 300609298 ↔ P 2705483681 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 43, value 1072460. -/
theorem cell9_meet : iter 43 300609298 = iter 43 2705483681 := by
  decide +kernel
/-- Cell 10 at j = 509: u = 163 + 509*2048 = 1042595, B = 600534802, arrivals 126/134. -/
theorem cell10_arrivals :
    iter 126 600534802 = 1 ∧ iter 134 5404813217 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 600534802 ↔ P 5404813217 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 133, value 2. -/
theorem cell10_meet : iter 133 600534802 = iter 133 5404813217 := by
  decide +kernel
/-- Cell 11 at j = 509: u = 1187 + 509*4096 = 2086051, B = 1201565458, arrivals 173/97. -/
theorem cell11_arrivals :
    iter 173 1201565458 = 1 ∧ iter 97 10814089121 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1201565458 ↔ P 10814089121 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 172, value 2. -/
theorem cell11_meet : iter 172 1201565458 = iter 172 10814089121 := by
  decide +kernel
/-- Cell 12 at j = 509: u = 7331 + 509*8192 = 4177059, B = 2405986066, arrivals 125/155. -/
theorem cell12_arrivals :
    iter 125 2405986066 = 1 ∧ iter 155 21653874593 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2405986066 ↔ P 21653874593 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 154, value 2. -/
theorem cell12_meet : iter 154 2405986066 = iter 154 21653874593 := by
  decide +kernel
/-- Cell 13 at j = 509: u = 3235 + 509*16384 = 8342691, B = 4805390098, arrivals 145/129. -/
theorem cell13_arrivals :
    iter 145 4805390098 = 1 ∧ iter 129 43248510881 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4805390098 ↔ P 43248510881 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 144, value 2. -/
theorem cell13_meet : iter 144 4805390098 = iter 144 43248510881 := by
  decide +kernel
/-- Cell 14 at j = 509: u = 11427 + 509*32768 = 16690339, B = 9613635346, arrivals 157/184. -/
theorem cell14_arrivals :
    iter 157 9613635346 = 1 ∧ iter 184 86522718113 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9613635346 ↔ P 86522718113 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 9613635346 ≠ iter k 86522718113 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 509: u = 27811 + 509*131072 = 66743459, B = 38444232466, arrivals 102/86. -/
theorem cell16_arrivals :
    iter 102 38444232466 = 1 ∧ iter 86 345998092193 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38444232466 ↔ P 345998092193 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 101, value 2. -/
theorem cell16_meet : iter 101 38444232466 = iter 101 345998092193 := by
  decide +kernel
/-- Cell 17 at j = 509: u = 224419 + 509*262144 = 133655715, B = 76985691922, arrivals 133/347. -/
theorem cell17_arrivals :
    iter 133 76985691922 = 1 ∧ iter 347 692871227297 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 76985691922 ↔ P 692871227297 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 346, value 2. -/
theorem cell17_meet : iter 346 76985691922 = iter 346 692871227297 := by
  decide +kernel
/-- Cell 18 at j = 509: u = 93347 + 509*524288 = 266955939, B = 153766620946, arrivals 142/188. -/
theorem cell18_arrivals :
    iter 142 153766620946 = 1 ∧ iter 188 1383899588513 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 153766620946 ↔ P 1383899588513 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 187, value 2. -/
theorem cell18_meet : iter 187 153766620946 = iter 187 1383899588513 := by
  decide +kernel
/-- Cell 28 at j = 509: u = 409824419 + 509*452984832 = 230979103907, B = 133043963850514, arrivals 296/155. -/
theorem cell28_arrivals :
    iter 296 133043963850514 = 1 ∧ iter 155 1197395674654625 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 133043963850514 ↔ P 1197395674654625 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 133043963850514 ≠ iter k 1197395674654625 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 6 opposite-parity cells at j = 509: [0, 3, 4, 8, 14, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 586450 ≠ iter k 5278049 ∧
    iter k 4697362 ≠ iter k 42276257 ∧
    iter k 9392914 ≠ iter k 84536225 ∧
    iter k 150351634 ≠ iter k 1353164705 ∧
    iter k 9613635346 ≠ iter k 86522718113 ∧
    iter k 133043963850514 ≠ iter k 1197395674654625 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell4_never_meet k, cell8_never_meet k, cell14_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ509
