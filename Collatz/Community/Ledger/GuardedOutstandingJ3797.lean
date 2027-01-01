set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3797.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3797, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3797 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3797.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3797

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










/-- Cell 0 at j = 3797: u = 0 + 3797*2 = 7594, B = 4374226, arrivals 157/92. -/
theorem cell0_arrivals :
    iter 157 4374226 = 1 ∧ iter 92 39368033 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4374226 ↔ P 39368033 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4374226 ≠ iter k 39368033 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3797: u = 1 + 3797*4 = 15189, B = 8748946, arrivals 139/177. -/
theorem cell1_arrivals :
    iter 139 8748946 = 1 ∧ iter 177 78740513 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8748946 ↔ P 78740513 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 176, value 2. -/
theorem cell1_meet : iter 176 8748946 = iter 176 78740513 := by
  decide +kernel
/-- Cell 2 at j = 3797: u = 7 + 3797*8 = 30383, B = 17500690, arrivals 140/251. -/
theorem cell2_arrivals :
    iter 140 17500690 = 1 ∧ iter 251 157506209 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17500690 ↔ P 157506209 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 17500690 ≠ iter k 157506209 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3797: u = 11 + 3797*16 = 60763, B = 34999570, arrivals 141/160. -/
theorem cell3_arrivals :
    iter 141 34999570 = 1 ∧ iter 160 314996129 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34999570 ↔ P 314996129 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 34999570 ≠ iter k 314996129 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3797: u = 19 + 3797*32 = 121523, B = 69997330, arrivals 66/180. -/
theorem cell4_arrivals :
    iter 66 69997330 = 1 ∧ iter 180 629975969 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 69997330 ↔ P 629975969 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 179, value 2. -/
theorem cell4_meet : iter 179 69997330 = iter 179 629975969 := by
  decide +kernel
/-- Cell 5 at j = 3797: u = 3 + 3797*64 = 243011, B = 139974418, arrivals 97/189. -/
theorem cell5_arrivals :
    iter 97 139974418 = 1 ∧ iter 189 1259769761 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 139974418 ↔ P 1259769761 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 188, value 2. -/
theorem cell5_meet : iter 188 139974418 = iter 188 1259769761 := by
  decide +kernel
/-- Cell 6 at j = 3797: u = 99 + 3797*128 = 486115, B = 280002322, arrivals 144/144. -/
theorem cell6_arrivals :
    iter 144 280002322 = 1 ∧ iter 144 2520020897 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 280002322 ↔ P 2520020897 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 29, value 7483601. -/
theorem cell6_meet : iter 29 280002322 = iter 29 2520020897 := by
  decide +kernel
/-- Cell 7 at j = 3797: u = 35 + 3797*256 = 972067, B = 559910674, arrivals 99/164. -/
theorem cell7_arrivals :
    iter 99 559910674 = 1 ∧ iter 164 5039196065 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 559910674 ↔ P 5039196065 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 559910674 ≠ iter k 5039196065 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 3797: u = 419 + 3797*512 = 1944483, B = 1120022290, arrivals 146/146. -/
theorem cell8_arrivals :
    iter 146 1120022290 = 1 ∧ iter 146 10080200609 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1120022290 ↔ P 10080200609 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 39, value 263099. -/
theorem cell8_meet : iter 39 1120022290 = iter 39 10080200609 := by
  decide +kernel
/-- Cell 9 at j = 3797: u = 675 + 3797*1024 = 3888803, B = 2239950610, arrivals 185/185. -/
theorem cell9_arrivals :
    iter 185 2239950610 = 1 ∧ iter 185 20159555489 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2239950610 ↔ P 20159555489 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 23, value 47302310. -/
theorem cell9_meet : iter 23 2239950610 = iter 23 20159555489 := by
  decide +kernel
/-- Cell 10 at j = 3797: u = 163 + 3797*2048 = 7776419, B = 4479217426, arrivals 167/124. -/
theorem cell10_arrivals :
    iter 167 4479217426 = 1 ∧ iter 124 40312956833 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4479217426 ↔ P 40312956833 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4479217426 ≠ iter k 40312956833 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3797: u = 1187 + 3797*4096 = 15553699, B = 8958930706, arrivals 149/149. -/
theorem cell11_arrivals :
    iter 149 8958930706 = 1 ∧ iter 149 80630376353 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8958930706 ↔ P 80630376353 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 76, value 1441541. -/
theorem cell11_meet : iter 76 8958930706 = iter 76 80630376353 := by
  decide +kernel
/-- Cell 12 at j = 3797: u = 7331 + 3797*8192 = 31112355, B = 17920716562, arrivals 150/142. -/
theorem cell12_arrivals :
    iter 150 17920716562 = 1 ∧ iter 142 161286449057 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17920716562 ↔ P 161286449057 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 149, value 2. -/
theorem cell12_meet : iter 149 17920716562 = iter 149 161286449057 := by
  decide +kernel
/-- Cell 13 at j = 3797: u = 3235 + 3797*16384 = 62213283, B = 35834851090, arrivals 197/197. -/
theorem cell13_arrivals :
    iter 197 35834851090 = 1 ∧ iter 197 322513659809 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35834851090 ↔ P 322513659809 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 43, value 14204990. -/
theorem cell13_meet : iter 43 35834851090 = iter 43 322513659809 := by
  decide +kernel
/-- Cell 14 at j = 3797: u = 11427 + 3797*32768 = 124431523, B = 71672557330, arrivals 190/190. -/
theorem cell14_arrivals :
    iter 190 71672557330 = 1 ∧ iter 190 645053015969 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 71672557330 ↔ P 645053015969 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 38, value 303051827. -/
theorem cell14_meet : iter 38 71672557330 = iter 38 645053015969 := by
  decide +kernel
/-- Cell 16 at j = 3797: u = 27811 + 3797*131072 = 497708195, B = 286679920402, arrivals 173/230. -/
theorem cell16_arrivals :
    iter 173 286679920402 = 1 ∧ iter 230 2580119283617 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 286679920402 ↔ P 2580119283617 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 286679920402 ≠ iter k 2580119283617 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3797: u = 224419 + 3797*262144 = 995585187, B = 573457067794, arrivals 109/220. -/
theorem cell17_arrivals :
    iter 109 573457067794 = 1 ∧ iter 220 5161113610145 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 573457067794 ↔ P 5161113610145 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 573457067794 ≠ iter k 5161113610145 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3797: u = 93347 + 3797*524288 = 1990814883, B = 1146709372690, arrivals 164/132. -/
theorem cell18_arrivals :
    iter 164 1146709372690 = 1 ∧ iter 132 10320384354209 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1146709372690 ↔ P 10320384354209 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 163, value 2. -/
theorem cell18_meet : iter 163 1146709372690 = iter 163 10320384354209 := by
  decide +kernel
/-- Cell 28 at j = 3797: u = 409824419 + 3797*452984832 = 1720393231523, B = 990946501357330, arrivals 153/153. -/
theorem cell28_arrivals :
    iter 153 990946501357330 = 1 ∧ iter 153 8918518512215969 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 990946501357330 ↔ P 8918518512215969 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 99, value 1539629. -/
theorem cell28_meet : iter 99 990946501357330 = iter 99 8918518512215969 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 3797: [0, 2, 3, 7, 10, 16, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4374226 ≠ iter k 39368033 ∧
    iter k 17500690 ≠ iter k 157506209 ∧
    iter k 34999570 ≠ iter k 314996129 ∧
    iter k 559910674 ≠ iter k 5039196065 ∧
    iter k 4479217426 ≠ iter k 40312956833 ∧
    iter k 286679920402 ≠ iter k 2580119283617 ∧
    iter k 573457067794 ≠ iter k 5161113610145 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell3_never_meet k, cell7_never_meet k, cell10_never_meet k, cell16_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ3797
