set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2039.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2039, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2039 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2039.  For the 12 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2039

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










/-- Cell 0 at j = 2039: u = 0 + 2039*2 = 4078, B = 2349010, arrivals 191/88. -/
theorem cell0_arrivals :
    iter 191 2349010 = 1 ∧ iter 88 21141089 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2349010 ↔ P 21141089 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2349010 ≠ iter k 21141089 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2039: u = 1 + 2039*4 = 8157, B = 4698514, arrivals 116/135. -/
theorem cell1_arrivals :
    iter 116 4698514 = 1 ∧ iter 135 42286625 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4698514 ↔ P 42286625 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 4698514 ≠ iter k 42286625 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2039: u = 7 + 2039*8 = 16319, B = 9399826, arrivals 147/117. -/
theorem cell2_arrivals :
    iter 147 9399826 = 1 ∧ iter 117 84598433 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9399826 ↔ P 84598433 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 146, value 2. -/
theorem cell2_meet : iter 146 9399826 = iter 146 84598433 := by
  decide +kernel
/-- Cell 3 at j = 2039: u = 11 + 2039*16 = 32635, B = 18797842, arrivals 194/137. -/
theorem cell3_arrivals :
    iter 194 18797842 = 1 ∧ iter 137 169180577 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18797842 ↔ P 169180577 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 18797842 ≠ iter k 169180577 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2039: u = 19 + 2039*32 = 65267, B = 37593874, arrivals 149/76. -/
theorem cell4_arrivals :
    iter 149 37593874 = 1 ∧ iter 76 338344865 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37593874 ↔ P 338344865 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 37593874 ≠ iter k 338344865 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2039: u = 3 + 2039*64 = 130499, B = 75167506, arrivals 196/131. -/
theorem cell5_arrivals :
    iter 196 75167506 = 1 ∧ iter 131 676507553 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 75167506 ↔ P 676507553 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 75167506 ≠ iter k 676507553 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2039: u = 99 + 2039*128 = 261091, B = 150388498, arrivals 124/151. -/
theorem cell6_arrivals :
    iter 124 150388498 = 1 ∧ iter 151 1353496481 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 150388498 ↔ P 1353496481 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 150388498 ≠ iter k 1353496481 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2039: u = 35 + 2039*256 = 522019, B = 300683026, arrivals 141/198. -/
theorem cell7_arrivals :
    iter 141 300683026 = 1 ∧ iter 198 2706147233 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 300683026 ↔ P 2706147233 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 300683026 ≠ iter k 2706147233 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 2039: u = 419 + 2039*512 = 1044387, B = 601566994, arrivals 191/61. -/
theorem cell8_arrivals :
    iter 191 601566994 = 1 ∧ iter 61 5414102945 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 601566994 ↔ P 5414102945 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 190, value 2. -/
theorem cell8_meet : iter 190 601566994 = iter 190 5414102945 := by
  decide +kernel
/-- Cell 9 at j = 2039: u = 675 + 2039*1024 = 2088611, B = 1203040018, arrivals 124/62. -/
theorem cell9_arrivals :
    iter 124 1203040018 = 1 ∧ iter 62 10827360161 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1203040018 ↔ P 10827360161 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 123, value 2. -/
theorem cell9_meet : iter 123 1203040018 = iter 123 10827360161 := by
  decide +kernel
/-- Cell 10 at j = 2039: u = 163 + 2039*2048 = 4176035, B = 2405396242, arrivals 136/201. -/
theorem cell10_arrivals :
    iter 136 2405396242 = 1 ∧ iter 201 21648566177 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2405396242 ↔ P 21648566177 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2405396242 ≠ iter k 21648566177 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2039: u = 1187 + 2039*4096 = 8352931, B = 4811288338, arrivals 164/183. -/
theorem cell11_arrivals :
    iter 164 4811288338 = 1 ∧ iter 183 43301595041 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4811288338 ↔ P 43301595041 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 4811288338 ≠ iter k 43301595041 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2039: u = 7331 + 2039*8192 = 16710819, B = 9625431826, arrivals 157/138. -/
theorem cell12_arrivals :
    iter 157 9625431826 = 1 ∧ iter 138 86628886433 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9625431826 ↔ P 86628886433 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 9625431826 ≠ iter k 86628886433 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2039: u = 3235 + 2039*16384 = 33410211, B = 19244281618, arrivals 185/185. -/
theorem cell13_arrivals :
    iter 185 19244281618 = 1 ∧ iter 185 173198534561 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19244281618 ↔ P 173198534561 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 145, value 191333. -/
theorem cell13_meet : iter 145 19244281618 = iter 145 173198534561 := by
  decide +kernel
/-- Cell 14 at j = 2039: u = 11427 + 2039*32768 = 66825379, B = 38491418386, arrivals 224/186. -/
theorem cell14_arrivals :
    iter 224 38491418386 = 1 ∧ iter 186 346422765473 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38491418386 ↔ P 346422765473 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 223, value 2. -/
theorem cell14_meet : iter 223 38491418386 = iter 223 346422765473 := by
  decide +kernel
/-- Cell 16 at j = 2039: u = 27811 + 2039*131072 = 267283619, B = 153955364626, arrivals 188/188. -/
theorem cell16_arrivals :
    iter 188 153955364626 = 1 ∧ iter 188 1385598281633 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 153955364626 ↔ P 1385598281633 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 36, value 289318574. -/
theorem cell16_meet : iter 36 153955364626 = iter 36 1385598281633 := by
  decide +kernel
/-- Cell 17 at j = 2039: u = 224419 + 2039*262144 = 534736035, B = 308007956242, arrivals 200/135. -/
theorem cell17_arrivals :
    iter 200 308007956242 = 1 ∧ iter 135 2772071606177 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 308007956242 ↔ P 2772071606177 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 308007956242 ≠ iter k 2772071606177 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2039: u = 93347 + 2039*524288 = 1069116579, B = 615811149586, arrivals 209/209. -/
theorem cell18_arrivals :
    iter 209 615811149586 = 1 ∧ iter 209 5542300346273 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 615811149586 ↔ P 5542300346273 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 49, value 102983258. -/
theorem cell18_meet : iter 49 615811149586 = iter 49 5542300346273 := by
  decide +kernel
/-- Cell 28 at j = 2039: u = 409824419 + 2039*452984832 = 924045896867, B = 532250436595474, arrivals 157/252. -/
theorem cell28_arrivals :
    iter 157 532250436595474 = 1 ∧ iter 252 4790253929359265 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 532250436595474 ↔ P 4790253929359265 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 532250436595474 ≠ iter k 4790253929359265 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 12 opposite-parity cells at j = 2039: [0, 1, 3, 4, 5, 6, 7, 10, 11, 12, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2349010 ≠ iter k 21141089 ∧
    iter k 4698514 ≠ iter k 42286625 ∧
    iter k 18797842 ≠ iter k 169180577 ∧
    iter k 37593874 ≠ iter k 338344865 ∧
    iter k 75167506 ≠ iter k 676507553 ∧
    iter k 150388498 ≠ iter k 1353496481 ∧
    iter k 300683026 ≠ iter k 2706147233 ∧
    iter k 2405396242 ≠ iter k 21648566177 ∧
    iter k 4811288338 ≠ iter k 43301595041 ∧
    iter k 9625431826 ≠ iter k 86628886433 ∧
    iter k 308007956242 ≠ iter k 2772071606177 ∧
    iter k 532250436595474 ≠ iter k 4790253929359265 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell6_never_meet k, cell7_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2039
