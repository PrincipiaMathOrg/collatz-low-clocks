set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 700.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 700, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 700 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 700.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ700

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










/-- Cell 0 at j = 700: u = 0 + 700*2 = 1400, B = 806482, arrivals 107/88. -/
theorem cell0_arrivals :
    iter 107 806482 = 1 ∧ iter 88 7258337 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 806482 ↔ P 7258337 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 806482 ≠ iter k 7258337 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 700: u = 1 + 700*4 = 2801, B = 1613458, arrivals 116/127. -/
theorem cell1_arrivals :
    iter 116 1613458 = 1 ∧ iter 127 14521121 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1613458 ↔ P 14521121 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 1613458 ≠ iter k 14521121 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 700: u = 7 + 700*8 = 5607, B = 3229714, arrivals 117/155. -/
theorem cell2_arrivals :
    iter 117 3229714 = 1 ∧ iter 155 29067425 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3229714 ↔ P 29067425 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 154, value 2. -/
theorem cell2_meet : iter 154 3229714 = iter 154 29067425 := by
  decide +kernel
/-- Cell 3 at j = 700: u = 11 + 700*16 = 11211, B = 6457618, arrivals 194/202. -/
theorem cell3_arrivals :
    iter 194 6457618 = 1 ∧ iter 202 58118561 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6457618 ↔ P 58118561 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 201, value 2. -/
theorem cell3_meet : iter 201 6457618 = iter 201 58118561 := by
  decide +kernel
/-- Cell 4 at j = 700: u = 19 + 700*32 = 22419, B = 12913426, arrivals 119/57. -/
theorem cell4_arrivals :
    iter 119 12913426 = 1 ∧ iter 57 116220833 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12913426 ↔ P 116220833 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 118, value 2. -/
theorem cell4_meet : iter 118 12913426 = iter 118 116220833 := by
  decide +kernel
/-- Cell 5 at j = 700: u = 3 + 700*64 = 44803, B = 25806610, arrivals 215/131. -/
theorem cell5_arrivals :
    iter 215 25806610 = 1 ∧ iter 131 232259489 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25806610 ↔ P 232259489 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 214, value 2. -/
theorem cell5_meet : iter 214 25806610 = iter 214 232259489 := by
  decide +kernel
/-- Cell 6 at j = 700: u = 99 + 700*128 = 89699, B = 51666706, arrivals 86/86. -/
theorem cell6_arrivals :
    iter 86 51666706 = 1 ∧ iter 86 465000353 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 51666706 ↔ P 465000353 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 22, value 2182151. -/
theorem cell6_meet : iter 22 51666706 = iter 22 465000353 := by
  decide +kernel
/-- Cell 7 at j = 700: u = 35 + 700*256 = 179235, B = 103239442, arrivals 84/84. -/
theorem cell7_arrivals :
    iter 84 103239442 = 1 ∧ iter 84 929154977 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 103239442 ↔ P 929154977 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 10335602. -/
theorem cell7_meet : iter 16 103239442 = iter 16 929154977 := by
  decide +kernel
/-- Cell 8 at j = 700: u = 419 + 700*512 = 358819, B = 206679826, arrivals 142/161. -/
theorem cell8_arrivals :
    iter 142 206679826 = 1 ∧ iter 161 1860118433 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 206679826 ↔ P 1860118433 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 206679826 ≠ iter k 1860118433 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 700: u = 675 + 700*1024 = 717475, B = 413265682, arrivals 208/208. -/
theorem cell9_arrivals :
    iter 208 413265682 = 1 ∧ iter 208 3719391137 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 413265682 ↔ P 3719391137 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 66, value 10379. -/
theorem cell9_meet : iter 66 413265682 = iter 66 3719391137 := by
  decide +kernel
/-- Cell 10 at j = 700: u = 163 + 700*2048 = 1433763, B = 825847570, arrivals 87/98. -/
theorem cell10_arrivals :
    iter 87 825847570 = 1 ∧ iter 98 7432628129 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 825847570 ↔ P 7432628129 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 825847570 ≠ iter k 7432628129 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 700: u = 1187 + 700*4096 = 2868387, B = 1652190994, arrivals 164/164. -/
theorem cell11_arrivals :
    iter 164 1652190994 = 1 ∧ iter 164 14869718945 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1652190994 ↔ P 14869718945 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 35, value 689969. -/
theorem cell11_meet : iter 35 1652190994 = iter 35 14869718945 := by
  decide +kernel
/-- Cell 12 at j = 700: u = 7331 + 700*8192 = 5741731, B = 3307237138, arrivals 165/127. -/
theorem cell12_arrivals :
    iter 165 3307237138 = 1 ∧ iter 127 29765134241 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3307237138 ↔ P 29765134241 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 164, value 2. -/
theorem cell12_meet : iter 164 3307237138 = iter 164 29765134241 := by
  decide +kernel
/-- Cell 13 at j = 700: u = 3235 + 700*16384 = 11472035, B = 6607892242, arrivals 212/112. -/
theorem cell13_arrivals :
    iter 212 6607892242 = 1 ∧ iter 112 59471030177 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6607892242 ↔ P 59471030177 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 211, value 2. -/
theorem cell13_meet : iter 211 6607892242 = iter 211 59471030177 := by
  decide +kernel
/-- Cell 14 at j = 700: u = 11427 + 700*32768 = 22949027, B = 13218639634, arrivals 129/129. -/
theorem cell14_arrivals :
    iter 129 13218639634 = 1 ∧ iter 129 118967756705 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13218639634 ↔ P 118967756705 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 30, value 58882259. -/
theorem cell14_meet : iter 30 13218639634 = iter 30 118967756705 := by
  decide +kernel
/-- Cell 16 at j = 700: u = 27811 + 700*131072 = 91778211, B = 52864249618, arrivals 150/150. -/
theorem cell16_arrivals :
    iter 150 52864249618 = 1 ∧ iter 150 475778246561 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 52864249618 ↔ P 475778246561 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 31, value 117741557. -/
theorem cell16_meet : iter 31 52864249618 = iter 31 475778246561 := by
  decide +kernel
/-- Cell 17 at j = 700: u = 224419 + 700*262144 = 183725219, B = 105825726226, arrivals 170/208. -/
theorem cell17_arrivals :
    iter 170 105825726226 = 1 ∧ iter 208 952431536033 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 105825726226 ↔ P 952431536033 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 207, value 2. -/
theorem cell17_meet : iter 207 105825726226 = iter 207 952431536033 := by
  decide +kernel
/-- Cell 18 at j = 700: u = 93347 + 700*524288 = 367094947, B = 211446689554, arrivals 209/209. -/
theorem cell18_arrivals :
    iter 209 211446689554 = 1 ∧ iter 209 1903020205985 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 211446689554 ↔ P 1903020205985 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 138, value 1520. -/
theorem cell18_meet : iter 138 211446689554 = iter 138 1903020205985 := by
  decide +kernel
/-- Cell 28 at j = 700: u = 409824419 + 700*452984832 = 317499206819, B = 182879543127826, arrivals 279/306. -/
theorem cell28_arrivals :
    iter 279 182879543127826 = 1 ∧ iter 306 1645915888150433 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 182879543127826 ↔ P 1645915888150433 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 182879543127826 ≠ iter k 1645915888150433 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 5 opposite-parity cells at j = 700: [0, 1, 8, 10, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 806482 ≠ iter k 7258337 ∧
    iter k 1613458 ≠ iter k 14521121 ∧
    iter k 206679826 ≠ iter k 1860118433 ∧
    iter k 825847570 ≠ iter k 7432628129 ∧
    iter k 182879543127826 ≠ iter k 1645915888150433 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell8_never_meet k, cell10_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ700
