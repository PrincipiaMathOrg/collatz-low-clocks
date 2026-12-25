set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1329.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1329, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1329 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1329.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1329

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










/-- Cell 0 at j = 1329: u = 0 + 1329*2 = 2658, B = 1531090, arrivals 127/108. -/
theorem cell0_arrivals :
    iter 127 1531090 = 1 ∧ iter 108 13779809 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1531090 ↔ P 13779809 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1531090 ≠ iter k 13779809 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1329: u = 1 + 1329*4 = 5317, B = 3062674, arrivals 120/120. -/
theorem cell1_arrivals :
    iter 120 3062674 = 1 ∧ iter 120 27564065 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3062674 ↔ P 27564065 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 24, value 32339. -/
theorem cell1_meet : iter 24 3062674 = iter 24 27564065 := by
  decide +kernel
/-- Cell 2 at j = 1329: u = 7 + 1329*8 = 10639, B = 6128146, arrivals 110/110. -/
theorem cell2_arrivals :
    iter 110 6128146 = 1 ∧ iter 110 55153313 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6128146 ↔ P 55153313 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 75, value 1973. -/
theorem cell2_meet : iter 75 6128146 = iter 75 55153313 := by
  decide +kernel
/-- Cell 3 at j = 1329: u = 11 + 1329*16 = 21275, B = 12254482, arrivals 111/187. -/
theorem cell3_arrivals :
    iter 111 12254482 = 1 ∧ iter 187 110290337 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12254482 ↔ P 110290337 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 186, value 2. -/
theorem cell3_meet : iter 186 12254482 = iter 186 110290337 := by
  decide +kernel
/-- Cell 4 at j = 1329: u = 19 + 1329*32 = 42547, B = 24507154, arrivals 85/112. -/
theorem cell4_arrivals :
    iter 85 24507154 = 1 ∧ iter 112 220564385 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24507154 ↔ P 220564385 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 24507154 ≠ iter k 220564385 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1329: u = 3 + 1329*64 = 85059, B = 48994066, arrivals 86/132. -/
theorem cell5_arrivals :
    iter 86 48994066 = 1 ∧ iter 132 440946593 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 48994066 ↔ P 440946593 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 131, value 2. -/
theorem cell5_meet : iter 131 48994066 = iter 131 440946593 := by
  decide +kernel
/-- Cell 6 at j = 1329: u = 99 + 1329*128 = 170211, B = 98041618, arrivals 87/87. -/
theorem cell6_arrivals :
    iter 87 98041618 = 1 ∧ iter 87 882374561 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 98041618 ↔ P 882374561 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 25, value 4658402. -/
theorem cell6_meet : iter 25 98041618 = iter 25 882374561 := by
  decide +kernel
/-- Cell 7 at j = 1329: u = 35 + 1329*256 = 340259, B = 195989266, arrivals 88/88. -/
theorem cell7_arrivals :
    iter 88 195989266 = 1 ∧ iter 88 1763903393 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 195989266 ↔ P 1763903393 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 29431586. -/
theorem cell7_meet : iter 17 195989266 = iter 17 1763903393 := by
  decide +kernel
/-- Cell 8 at j = 1329: u = 419 + 1329*512 = 680867, B = 392179474, arrivals 127/127. -/
theorem cell8_arrivals :
    iter 127 392179474 = 1 ∧ iter 127 3529615265 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 392179474 ↔ P 3529615265 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 21, value 33127508. -/
theorem cell8_meet : iter 21 392179474 = iter 21 3529615265 := by
  decide +kernel
/-- Cell 9 at j = 1329: u = 675 + 1329*1024 = 1361571, B = 784264978, arrivals 90/90. -/
theorem cell9_arrivals :
    iter 90 784264978 = 1 ∧ iter 90 7058384801 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 784264978 ↔ P 7058384801 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 22, value 33123539. -/
theorem cell9_meet : iter 22 784264978 = iter 22 7058384801 := by
  decide +kernel
/-- Cell 10 at j = 1329: u = 163 + 1329*2048 = 2721955, B = 1567846162, arrivals 194/91. -/
theorem cell10_arrivals :
    iter 194 1567846162 = 1 ∧ iter 91 14110615457 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1567846162 ↔ P 14110615457 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1567846162 ≠ iter k 14110615457 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1329: u = 1187 + 1329*4096 = 5444771, B = 3136188178, arrivals 157/103. -/
theorem cell11_arrivals :
    iter 157 3136188178 = 1 ∧ iter 103 28225693601 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3136188178 ↔ P 28225693601 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 156, value 2. -/
theorem cell11_meet : iter 156 3136188178 = iter 156 28225693601 := by
  decide +kernel
/-- Cell 12 at j = 1329: u = 7331 + 1329*8192 = 10894499, B = 6275231506, arrivals 120/120. -/
theorem cell12_arrivals :
    iter 120 6275231506 = 1 ∧ iter 120 56477083553 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6275231506 ↔ P 56477083553 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 85, value 1973. -/
theorem cell12_meet : iter 85 6275231506 = iter 85 56477083553 := by
  decide +kernel
/-- Cell 13 at j = 1329: u = 3235 + 1329*16384 = 21777571, B = 12543880978, arrivals 243/243. -/
theorem cell13_arrivals :
    iter 243 12543880978 = 1 ∧ iter 243 112894928801 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12543880978 ↔ P 112894928801 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 56, value 1327475. -/
theorem cell13_meet : iter 56 12543880978 = iter 56 112894928801 := by
  decide +kernel
/-- Cell 14 at j = 1329: u = 11427 + 1329*32768 = 43560099, B = 25090617106, arrivals 198/225. -/
theorem cell14_arrivals :
    iter 198 25090617106 = 1 ∧ iter 225 225815553953 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25090617106 ↔ P 225815553953 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 25090617106 ≠ iter k 225815553953 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1329: u = 27811 + 1329*131072 = 174222499, B = 100352159506, arrivals 181/124. -/
theorem cell16_arrivals :
    iter 181 100352159506 = 1 ∧ iter 124 903169435553 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 100352159506 ↔ P 903169435553 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 100352159506 ≠ iter k 903169435553 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1329: u = 224419 + 1329*262144 = 348613795, B = 200801546002, arrivals 125/125. -/
theorem cell17_arrivals :
    iter 125 200801546002 = 1 ∧ iter 125 1807213914017 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 200801546002 ↔ P 1807213914017 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 84, value 14024. -/
theorem cell17_meet : iter 84 200801546002 = iter 84 1807213914017 := by
  decide +kernel
/-- Cell 18 at j = 1329: u = 93347 + 1329*524288 = 696872099, B = 401398329106, arrivals 126/126. -/
theorem cell18_arrivals :
    iter 126 401398329106 = 1 ∧ iter 126 3612584961953 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 401398329106 ↔ P 3612584961953 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 54, value 18879356. -/
theorem cell18_meet : iter 54 401398329106 = iter 54 3612584961953 := by
  decide +kernel
/-- Cell 28 at j = 1329: u = 409824419 + 1329*452984832 = 602426666147, B = 346997759700754, arrivals 180/215. -/
theorem cell28_arrivals :
    iter 180 346997759700754 = 1 ∧ iter 215 3122979837306785 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 346997759700754 ↔ P 3122979837306785 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 346997759700754 ≠ iter k 3122979837306785 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 6 opposite-parity cells at j = 1329: [0, 4, 10, 14, 16, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1531090 ≠ iter k 13779809 ∧
    iter k 24507154 ≠ iter k 220564385 ∧
    iter k 1567846162 ≠ iter k 14110615457 ∧
    iter k 25090617106 ≠ iter k 225815553953 ∧
    iter k 100352159506 ≠ iter k 903169435553 ∧
    iter k 346997759700754 ≠ iter k 3122979837306785 :=
  ⟨cell0_never_meet k, cell4_never_meet k, cell10_never_meet k, cell14_never_meet k, cell16_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1329
