set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 4079.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 4079, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 4079 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 4079.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ4079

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










/-- Cell 0 at j = 4079: u = 0 + 4079*2 = 8158, B = 4699090, arrivals 89/116. -/
theorem cell0_arrivals :
    iter 89 4699090 = 1 ∧ iter 116 42291809 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4699090 ↔ P 42291809 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4699090 ≠ iter k 42291809 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 4079: u = 1 + 4079*4 = 16317, B = 9398674, arrivals 90/147. -/
theorem cell1_arrivals :
    iter 90 9398674 = 1 ∧ iter 147 84588065 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9398674 ↔ P 84588065 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 9398674 ≠ iter k 84588065 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 4079: u = 7 + 4079*8 = 32639, B = 18800146, arrivals 121/121. -/
theorem cell2_arrivals :
    iter 121 18800146 = 1 ∧ iter 121 169201313 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18800146 ↔ P 169201313 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 33, value 847919. -/
theorem cell2_meet : iter 33 18800146 = iter 33 169201313 := by
  decide +kernel
/-- Cell 3 at j = 4079: u = 11 + 4079*16 = 65275, B = 37598482, arrivals 92/187. -/
theorem cell3_arrivals :
    iter 92 37598482 = 1 ∧ iter 187 338386337 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37598482 ↔ P 338386337 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 37598482 ≠ iter k 338386337 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 4079: u = 19 + 4079*32 = 130547, B = 75195154, arrivals 123/123. -/
theorem cell4_arrivals :
    iter 123 75195154 = 1 ∧ iter 123 676756385 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 75195154 ↔ P 676756385 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 40, value 2146139. -/
theorem cell4_meet : iter 40 75195154 = iter 40 676756385 := by
  decide +kernel
/-- Cell 5 at j = 4079: u = 3 + 4079*64 = 261059, B = 150370066, arrivals 151/124. -/
theorem cell5_arrivals :
    iter 151 150370066 = 1 ∧ iter 124 1353330593 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 150370066 ↔ P 1353330593 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 150370066 ≠ iter k 1353330593 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 4079: u = 99 + 4079*128 = 522211, B = 300793618, arrivals 122/122. -/
theorem cell6_arrivals :
    iter 122 300793618 = 1 ∧ iter 122 2707142561 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 300793618 ↔ P 2707142561 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 33, value 1507367. -/
theorem cell6_meet : iter 33 300793618 = iter 33 2707142561 := by
  decide +kernel
/-- Cell 7 at j = 4079: u = 35 + 4079*256 = 1044259, B = 601493266, arrivals 123/123. -/
theorem cell7_arrivals :
    iter 123 601493266 = 1 ∧ iter 123 5413439393 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 601493266 ↔ P 5413439393 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 135488801. -/
theorem cell7_meet : iter 18 601493266 = iter 18 5413439393 := by
  decide +kernel
/-- Cell 8 at j = 4079: u = 419 + 4079*512 = 2088867, B = 1203187474, arrivals 135/135. -/
theorem cell8_arrivals :
    iter 135 1203187474 = 1 ∧ iter 135 10828687265 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1203187474 ↔ P 10828687265 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 37, value 10174835. -/
theorem cell8_meet : iter 37 1203187474 = iter 37 10828687265 := by
  decide +kernel
/-- Cell 9 at j = 4079: u = 675 + 4079*1024 = 4177571, B = 2406280978, arrivals 144/155. -/
theorem cell9_arrivals :
    iter 144 2406280978 = 1 ∧ iter 155 21656528801 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2406280978 ↔ P 21656528801 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2406280978 ≠ iter k 21656528801 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 4079: u = 163 + 4079*2048 = 8353955, B = 4811878162, arrivals 126/164. -/
theorem cell10_arrivals :
    iter 126 4811878162 = 1 ∧ iter 164 43306903457 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4811878162 ↔ P 43306903457 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 163, value 2. -/
theorem cell10_meet : iter 163 4811878162 = iter 163 43306903457 := by
  decide +kernel
/-- Cell 11 at j = 4079: u = 1187 + 4079*4096 = 16708771, B = 9624252178, arrivals 130/130. -/
theorem cell11_arrivals :
    iter 130 9624252178 = 1 ∧ iter 130 86618269601 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9624252178 ↔ P 86618269601 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 87, value 6806. -/
theorem cell11_meet : iter 87 9624252178 = iter 87 86618269601 := by
  decide +kernel
/-- Cell 12 at j = 4079: u = 7331 + 4079*8192 = 33422499, B = 19251359506, arrivals 131/139. -/
theorem cell12_arrivals :
    iter 131 19251359506 = 1 ∧ iter 139 173262235553 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19251359506 ↔ P 173262235553 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 138, value 2. -/
theorem cell12_meet : iter 138 19251359506 = iter 138 173262235553 := by
  decide +kernel
/-- Cell 13 at j = 4079: u = 3235 + 4079*16384 = 66833571, B = 38496136978, arrivals 86/132. -/
theorem cell13_arrivals :
    iter 86 38496136978 = 1 ∧ iter 132 346465232801 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38496136978 ↔ P 346465232801 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 131, value 2. -/
theorem cell13_meet : iter 131 38496136978 = iter 131 346465232801 := by
  decide +kernel
/-- Cell 14 at j = 4079: u = 11427 + 4079*32768 = 133672099, B = 76995129106, arrivals 160/263. -/
theorem cell14_arrivals :
    iter 160 76995129106 = 1 ∧ iter 263 692956161953 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 76995129106 ↔ P 692956161953 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 76995129106 ≠ iter k 692956161953 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 4079: u = 27811 + 4079*131072 = 534670499, B = 307970207506, arrivals 170/135. -/
theorem cell16_arrivals :
    iter 170 307970207506 = 1 ∧ iter 135 2771731867553 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 307970207506 ↔ P 2771731867553 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 307970207506 ≠ iter k 2771731867553 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 4079: u = 224419 + 4079*262144 = 1069509795, B = 616037642002, arrivals 136/144. -/
theorem cell17_arrivals :
    iter 136 616037642002 = 1 ∧ iter 144 5544338778017 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 616037642002 ↔ P 5544338778017 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 143, value 2. -/
theorem cell17_meet : iter 143 616037642002 = iter 143 5544338778017 := by
  decide +kernel
/-- Cell 18 at j = 4079: u = 93347 + 4079*524288 = 2138664099, B = 1231870521106, arrivals 134/153. -/
theorem cell18_arrivals :
    iter 134 1231870521106 = 1 ∧ iter 153 11086834689953 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1231870521106 ↔ P 11086834689953 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1231870521106 ≠ iter k 11086834689953 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 4079: u = 409824419 + 4079*452984832 = 1848134954147, B = 1064525733588754, arrivals 177/383. -/
theorem cell28_arrivals :
    iter 177 1064525733588754 = 1 ∧ iter 383 9580731602298785 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1064525733588754 ↔ P 9580731602298785 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 382, value 2. -/
theorem cell28_meet : iter 382 1064525733588754 = iter 382 9580731602298785 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 4079: [0, 1, 3, 5, 9, 14, 16, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4699090 ≠ iter k 42291809 ∧
    iter k 9398674 ≠ iter k 84588065 ∧
    iter k 37598482 ≠ iter k 338386337 ∧
    iter k 150370066 ≠ iter k 1353330593 ∧
    iter k 2406280978 ≠ iter k 21656528801 ∧
    iter k 76995129106 ≠ iter k 692956161953 ∧
    iter k 307970207506 ≠ iter k 2771731867553 ∧
    iter k 1231870521106 ≠ iter k 11086834689953 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell3_never_meet k, cell5_never_meet k, cell9_never_meet k, cell14_never_meet k, cell16_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ4079
