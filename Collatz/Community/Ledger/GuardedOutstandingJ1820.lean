set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1820.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1820, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1820 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1820.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1820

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










/-- Cell 0 at j = 1820: u = 0 + 1820*2 = 3640, B = 2096722, arrivals 118/121. -/
theorem cell0_arrivals :
    iter 118 2096722 = 1 ∧ iter 121 18870497 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2096722 ↔ P 18870497 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2096722 ≠ iter k 18870497 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1820: u = 1 + 1820*4 = 7281, B = 4193938, arrivals 54/130. -/
theorem cell1_arrivals :
    iter 54 4193938 = 1 ∧ iter 130 37745441 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4193938 ↔ P 37745441 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 129, value 2. -/
theorem cell1_meet : iter 129 4193938 = iter 129 37745441 := by
  decide +kernel
/-- Cell 2 at j = 1820: u = 7 + 1820*8 = 14567, B = 8390674, arrivals 196/150. -/
theorem cell2_arrivals :
    iter 196 8390674 = 1 ∧ iter 150 75516065 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8390674 ↔ P 75516065 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 195, value 2. -/
theorem cell2_meet : iter 195 8390674 = iter 195 75516065 := by
  decide +kernel
/-- Cell 3 at j = 1820: u = 11 + 1820*16 = 29131, B = 16779538, arrivals 159/113. -/
theorem cell3_arrivals :
    iter 159 16779538 = 1 ∧ iter 113 151015841 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16779538 ↔ P 151015841 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 158, value 2. -/
theorem cell3_meet : iter 158 16779538 = iter 158 151015841 := by
  decide +kernel
/-- Cell 4 at j = 1820: u = 19 + 1820*32 = 58259, B = 33557266, arrivals 76/190. -/
theorem cell4_arrivals :
    iter 76 33557266 = 1 ∧ iter 190 302015393 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33557266 ↔ P 302015393 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 189, value 2. -/
theorem cell4_meet : iter 189 33557266 = iter 189 302015393 := by
  decide +kernel
/-- Cell 5 at j = 1820: u = 3 + 1820*64 = 116483, B = 67094290, arrivals 123/96. -/
theorem cell5_arrivals :
    iter 123 67094290 = 1 ∧ iter 96 603848609 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 67094290 ↔ P 603848609 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 67094290 ≠ iter k 603848609 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1820: u = 99 + 1820*128 = 233059, B = 134242066, arrivals 154/154. -/
theorem cell6_arrivals :
    iter 154 134242066 = 1 ∧ iter 154 1208178593 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 134242066 ↔ P 1208178593 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 73, value 6401. -/
theorem cell6_meet : iter 73 134242066 = iter 73 1208178593 := by
  decide +kernel
/-- Cell 7 at j = 1820: u = 35 + 1820*256 = 465955, B = 268390162, arrivals 109/109. -/
theorem cell7_arrivals :
    iter 109 268390162 = 1 ∧ iter 109 2415511457 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 268390162 ↔ P 2415511457 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 26869322. -/
theorem cell7_meet : iter 16 268390162 = iter 16 2415511457 := by
  decide +kernel
/-- Cell 8 at j = 1820: u = 419 + 1820*512 = 932259, B = 536981266, arrivals 156/126. -/
theorem cell8_arrivals :
    iter 156 536981266 = 1 ∧ iter 126 4832831393 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 536981266 ↔ P 4832831393 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 155, value 2. -/
theorem cell8_meet : iter 155 536981266 = iter 155 4832831393 := by
  decide +kernel
/-- Cell 9 at j = 1820: u = 675 + 1820*1024 = 1864355, B = 1073868562, arrivals 176/130. -/
theorem cell9_arrivals :
    iter 176 1073868562 = 1 ∧ iter 130 9664817057 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1073868562 ↔ P 9664817057 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 175, value 2. -/
theorem cell9_meet : iter 175 1073868562 = iter 175 9664817057 := by
  decide +kernel
/-- Cell 10 at j = 1820: u = 163 + 1820*2048 = 3727523, B = 2147053330, arrivals 128/131. -/
theorem cell10_arrivals :
    iter 128 2147053330 = 1 ∧ iter 131 19323479969 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2147053330 ↔ P 19323479969 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2147053330 ≠ iter k 19323479969 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1820: u = 1187 + 1820*4096 = 7455907, B = 4294602514, arrivals 132/121. -/
theorem cell11_arrivals :
    iter 132 4294602514 = 1 ∧ iter 121 38651422625 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4294602514 ↔ P 38651422625 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 4294602514 ≠ iter k 38651422625 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1820: u = 7331 + 1820*8192 = 14916771, B = 8592060178, arrivals 206/198. -/
theorem cell12_arrivals :
    iter 206 8592060178 = 1 ∧ iter 198 77328541601 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8592060178 ↔ P 77328541601 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 205, value 2. -/
theorem cell12_meet : iter 205 8592060178 = iter 205 77328541601 := by
  decide +kernel
/-- Cell 13 at j = 1820: u = 3235 + 1820*16384 = 29822115, B = 17177538322, arrivals 131/131. -/
theorem cell13_arrivals :
    iter 131 17177538322 = 1 ∧ iter 131 154597844897 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17177538322 ↔ P 154597844897 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 63, value 3451052. -/
theorem cell13_meet : iter 63 17177538322 = iter 63 154597844897 := by
  decide +kernel
/-- Cell 14 at j = 1820: u = 11427 + 1820*32768 = 59649187, B = 34357931794, arrivals 132/135. -/
theorem cell14_arrivals :
    iter 132 34357931794 = 1 ∧ iter 135 309221386145 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34357931794 ↔ P 309221386145 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 34357931794 ≠ iter k 309221386145 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1820: u = 27811 + 1820*131072 = 238578851, B = 137421418258, arrivals 164/164. -/
theorem cell16_arrivals :
    iter 164 137421418258 = 1 ∧ iter 164 1236792764321 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 137421418258 ↔ P 1236792764321 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 34, value 344329832. -/
theorem cell16_meet : iter 34 137421418258 = iter 34 1236792764321 := by
  decide +kernel
/-- Cell 17 at j = 1820: u = 224419 + 1820*262144 = 477326499, B = 274940063506, arrivals 89/173. -/
theorem cell17_arrivals :
    iter 89 274940063506 = 1 ∧ iter 173 2474460571553 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 274940063506 ↔ P 2474460571553 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 172, value 2. -/
theorem cell17_meet : iter 172 274940063506 = iter 172 2474460571553 := by
  decide +kernel
/-- Cell 18 at j = 1820: u = 93347 + 1820*524288 = 954297507, B = 549675364114, arrivals 193/128. -/
theorem cell18_arrivals :
    iter 193 549675364114 = 1 ∧ iter 128 4947078277025 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 549675364114 ↔ P 4947078277025 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 549675364114 ≠ iter k 4947078277025 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1820: u = 409824419 + 1820*452984832 = 824842218659, B = 475109117947666, arrivals 274/193. -/
theorem cell28_arrivals :
    iter 274 475109117947666 = 1 ∧ iter 193 4275982061528993 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 475109117947666 ↔ P 4275982061528993 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 475109117947666 ≠ iter k 4275982061528993 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 1820: [0, 5, 10, 11, 14, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2096722 ≠ iter k 18870497 ∧
    iter k 67094290 ≠ iter k 603848609 ∧
    iter k 2147053330 ≠ iter k 19323479969 ∧
    iter k 4294602514 ≠ iter k 38651422625 ∧
    iter k 34357931794 ≠ iter k 309221386145 ∧
    iter k 549675364114 ≠ iter k 4947078277025 ∧
    iter k 475109117947666 ≠ iter k 4275982061528993 :=
  ⟨cell0_never_meet k, cell5_never_meet k, cell10_never_meet k, cell11_never_meet k, cell14_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1820
