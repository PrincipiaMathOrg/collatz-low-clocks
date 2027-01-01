set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 547.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 547, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 547 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 547.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ547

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










/-- Cell 0 at j = 547: u = 0 + 547*2 = 1094, B = 630226, arrivals 75/159. -/
theorem cell0_arrivals :
    iter 75 630226 = 1 ∧ iter 159 5672033 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 630226 ↔ P 5672033 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 158, value 2. -/
theorem cell0_meet : iter 158 630226 = iter 158 5672033 := by
  decide +kernel
/-- Cell 1 at j = 547: u = 1 + 547*4 = 2189, B = 1260946, arrivals 179/160. -/
theorem cell1_arrivals :
    iter 179 1260946 = 1 ∧ iter 160 11348513 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1260946 ↔ P 11348513 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 1260946 ≠ iter k 11348513 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 547: u = 7 + 547*8 = 4383, B = 2524690, arrivals 134/72. -/
theorem cell2_arrivals :
    iter 134 2524690 = 1 ∧ iter 72 22722209 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2524690 ↔ P 22722209 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 133, value 2. -/
theorem cell2_meet : iter 133 2524690 = iter 133 22722209 := by
  decide +kernel
/-- Cell 3 at j = 547: u = 11 + 547*16 = 8763, B = 5047570, arrivals 97/162. -/
theorem cell3_arrivals :
    iter 97 5047570 = 1 ∧ iter 162 45428129 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5047570 ↔ P 45428129 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 5047570 ≠ iter k 45428129 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 547: u = 19 + 547*32 = 17523, B = 10093330, arrivals 158/109. -/
theorem cell4_arrivals :
    iter 158 10093330 = 1 ∧ iter 109 90839969 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10093330 ↔ P 90839969 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 10093330 ≠ iter k 90839969 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 547: u = 3 + 547*64 = 35011, B = 20166418, arrivals 80/164. -/
theorem cell5_arrivals :
    iter 80 20166418 = 1 ∧ iter 164 181497761 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20166418 ↔ P 181497761 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 163, value 2. -/
theorem cell5_meet : iter 163 20166418 = iter 163 181497761 := by
  decide +kernel
/-- Cell 6 at j = 547: u = 99 + 547*128 = 70115, B = 40386322, arrivals 81/138. -/
theorem cell6_arrivals :
    iter 81 40386322 = 1 ∧ iter 138 363476897 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 40386322 ↔ P 363476897 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 40386322 ≠ iter k 363476897 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 547: u = 35 + 547*256 = 140067, B = 80678674, arrivals 112/112. -/
theorem cell7_arrivals :
    iter 112 80678674 = 1 ∧ iter 112 726108065 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 80678674 ↔ P 726108065 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 44, value 431750. -/
theorem cell7_meet : iter 44 80678674 = iter 44 726108065 := by
  decide +kernel
/-- Cell 8 at j = 547: u = 419 + 547*512 = 280483, B = 161558290, arrivals 148/148. -/
theorem cell8_arrivals :
    iter 148 161558290 = 1 ∧ iter 148 1454024609 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 161558290 ↔ P 1454024609 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 34, value 1214426. -/
theorem cell8_meet : iter 34 161558290 = iter 34 1454024609 := by
  decide +kernel
/-- Cell 9 at j = 547: u = 675 + 547*1024 = 560803, B = 323022610, arrivals 103/141. -/
theorem cell9_arrivals :
    iter 103 323022610 = 1 ∧ iter 141 2907203489 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 323022610 ↔ P 2907203489 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 140, value 2. -/
theorem cell9_meet : iter 140 323022610 = iter 140 2907203489 := by
  decide +kernel
/-- Cell 10 at j = 547: u = 163 + 547*2048 = 1120419, B = 645361426, arrivals 85/188. -/
theorem cell10_arrivals :
    iter 85 645361426 = 1 ∧ iter 188 5808252833 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 645361426 ↔ P 5808252833 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 645361426 ≠ iter k 5808252833 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 547: u = 1187 + 547*4096 = 2241699, B = 1291218706, arrivals 189/216. -/
theorem cell11_arrivals :
    iter 189 1291218706 = 1 ∧ iter 216 11620968353 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1291218706 ↔ P 11620968353 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 1291218706 ≠ iter k 11620968353 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 547: u = 7331 + 547*8192 = 4488355, B = 2585292562, arrivals 190/209. -/
theorem cell12_arrivals :
    iter 190 2585292562 = 1 ∧ iter 209 23267633057 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2585292562 ↔ P 23267633057 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 2585292562 ≠ iter k 23267633057 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 547: u = 3235 + 547*16384 = 8965283, B = 5164003090, arrivals 199/153. -/
theorem cell13_arrivals :
    iter 199 5164003090 = 1 ∧ iter 153 46476027809 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5164003090 ↔ P 46476027809 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 198, value 2. -/
theorem cell13_meet : iter 198 5164003090 = iter 198 46476027809 := by
  decide +kernel
/-- Cell 14 at j = 547: u = 11427 + 547*32768 = 17935523, B = 10330861330, arrivals 116/173. -/
theorem cell14_arrivals :
    iter 116 10330861330 = 1 ∧ iter 173 92977751969 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10330861330 ↔ P 92977751969 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 10330861330 ≠ iter k 92977751969 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 547: u = 27811 + 547*131072 = 71724195, B = 41313136402, arrivals 259/259. -/
theorem cell16_arrivals :
    iter 259 41313136402 = 1 ∧ iter 259 371818227617 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 41313136402 ↔ P 371818227617 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 29, value 122685887. -/
theorem cell16_meet : iter 29 41313136402 = iter 29 371818227617 := by
  decide +kernel
/-- Cell 17 at j = 547: u = 224419 + 547*262144 = 143617187, B = 82723499794, arrivals 103/103. -/
theorem cell17_arrivals :
    iter 103 82723499794 = 1 ∧ iter 103 744511498145 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 82723499794 ↔ P 744511498145 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 62, value 45596. -/
theorem cell17_meet : iter 62 82723499794 = iter 62 744511498145 := by
  decide +kernel
/-- Cell 18 at j = 547: u = 93347 + 547*524288 = 286878883, B = 165242236690, arrivals 158/172. -/
theorem cell18_arrivals :
    iter 158 165242236690 = 1 ∧ iter 172 1487180130209 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 165242236690 ↔ P 1487180130209 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 171, value 2. -/
theorem cell18_meet : iter 171 165242236690 = iter 171 1487180130209 := by
  decide +kernel
/-- Cell 28 at j = 547: u = 409824419 + 547*452984832 = 248192527523, B = 142958895853330, arrivals 201/285. -/
theorem cell28_arrivals :
    iter 201 142958895853330 = 1 ∧ iter 285 1286630062679969 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 142958895853330 ↔ P 1286630062679969 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 284, value 2. -/
theorem cell28_meet : iter 284 142958895853330 = iter 284 1286630062679969 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 547: [1, 3, 4, 6, 10, 11, 12, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1260946 ≠ iter k 11348513 ∧
    iter k 5047570 ≠ iter k 45428129 ∧
    iter k 10093330 ≠ iter k 90839969 ∧
    iter k 40386322 ≠ iter k 363476897 ∧
    iter k 645361426 ≠ iter k 5808252833 ∧
    iter k 1291218706 ≠ iter k 11620968353 ∧
    iter k 2585292562 ≠ iter k 23267633057 ∧
    iter k 10330861330 ≠ iter k 92977751969 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell4_never_meet k, cell6_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ547
