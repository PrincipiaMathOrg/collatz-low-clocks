set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2251.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2251, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2251 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2251.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2251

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










/-- Cell 0 at j = 2251: u = 0 + 2251*2 = 4502, B = 2593234, arrivals 161/123. -/
theorem cell0_arrivals :
    iter 161 2593234 = 1 ∧ iter 123 23339105 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2593234 ↔ P 23339105 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 160, value 2. -/
theorem cell0_meet : iter 160 2593234 = iter 160 23339105 := by
  decide +kernel
/-- Cell 1 at j = 2251: u = 1 + 2251*4 = 9005, B = 5186962, arrivals 124/162. -/
theorem cell1_arrivals :
    iter 124 5186962 = 1 ∧ iter 162 46682657 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5186962 ↔ P 46682657 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 161, value 2. -/
theorem cell1_meet : iter 161 5186962 = iter 161 46682657 := by
  decide +kernel
/-- Cell 2 at j = 2251: u = 7 + 2251*8 = 18015, B = 10376722, arrivals 163/136. -/
theorem cell2_arrivals :
    iter 163 10376722 = 1 ∧ iter 136 93390497 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10376722 ↔ P 93390497 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 10376722 ≠ iter k 93390497 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2251: u = 11 + 2251*16 = 36027, B = 20751634, arrivals 118/126. -/
theorem cell3_arrivals :
    iter 118 20751634 = 1 ∧ iter 126 186764705 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20751634 ↔ P 186764705 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 125, value 2. -/
theorem cell3_meet : iter 125 20751634 = iter 125 186764705 := by
  decide +kernel
/-- Cell 4 at j = 2251: u = 19 + 2251*32 = 72051, B = 41501458, arrivals 211/211. -/
theorem cell4_arrivals :
    iter 211 41501458 = 1 ∧ iter 211 373513121 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 41501458 ↔ P 373513121 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 95, value 6770. -/
theorem cell4_meet : iter 95 41501458 = iter 95 373513121 := by
  decide +kernel
/-- Cell 5 at j = 2251: u = 3 + 2251*64 = 144067, B = 82982674, arrivals 166/147. -/
theorem cell5_arrivals :
    iter 166 82982674 = 1 ∧ iter 147 746844065 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 82982674 ↔ P 746844065 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 82982674 ≠ iter k 746844065 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2251: u = 99 + 2251*128 = 288227, B = 166018834, arrivals 167/75. -/
theorem cell6_arrivals :
    iter 167 166018834 = 1 ∧ iter 75 1494169505 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 166018834 ↔ P 1494169505 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 166, value 2. -/
theorem cell6_meet : iter 166 166018834 = iter 166 1494169505 := by
  decide +kernel
/-- Cell 7 at j = 2251: u = 35 + 2251*256 = 576291, B = 331943698, arrivals 168/168. -/
theorem cell7_arrivals :
    iter 168 331943698 = 1 ∧ iter 168 2987493281 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 331943698 ↔ P 2987493281 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 27, value 35487335. -/
theorem cell7_meet : iter 27 331943698 = iter 27 2987493281 := by
  decide +kernel
/-- Cell 8 at j = 2251: u = 419 + 2251*512 = 1152931, B = 664088338, arrivals 142/215. -/
theorem cell8_arrivals :
    iter 142 664088338 = 1 ∧ iter 215 5976795041 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 664088338 ↔ P 5976795041 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 664088338 ≠ iter k 5976795041 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2251: u = 675 + 2251*1024 = 2305699, B = 1328082706, arrivals 151/143. -/
theorem cell9_arrivals :
    iter 151 1328082706 = 1 ∧ iter 143 11952744353 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1328082706 ↔ P 11952744353 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 150, value 2. -/
theorem cell9_meet : iter 150 1328082706 = iter 150 11952744353 := by
  decide +kernel
/-- Cell 10 at j = 2251: u = 163 + 2251*2048 = 4610211, B = 2655481618, arrivals 171/171. -/
theorem cell10_arrivals :
    iter 171 2655481618 = 1 ∧ iter 171 23899334561 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2655481618 ↔ P 23899334561 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 50, value 1998371. -/
theorem cell10_meet : iter 50 2655481618 = iter 50 23899334561 := by
  decide +kernel
/-- Cell 11 at j = 2251: u = 1187 + 2251*4096 = 9221283, B = 5311459090, arrivals 172/164. -/
theorem cell11_arrivals :
    iter 172 5311459090 = 1 ∧ iter 164 47803131809 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5311459090 ↔ P 47803131809 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 171, value 2. -/
theorem cell11_meet : iter 171 5311459090 = iter 171 47803131809 := by
  decide +kernel
/-- Cell 12 at j = 2251: u = 7331 + 2251*8192 = 18447523, B = 10625773330, arrivals 127/127. -/
theorem cell12_arrivals :
    iter 127 10625773330 = 1 ∧ iter 127 95631959969 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10625773330 ↔ P 95631959969 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 33, value 53248916. -/
theorem cell12_meet : iter 33 10625773330 = iter 33 95631959969 := by
  decide +kernel
/-- Cell 13 at j = 2251: u = 3235 + 2251*16384 = 36883619, B = 21244964626, arrivals 239/166. -/
theorem cell13_arrivals :
    iter 239 21244964626 = 1 ∧ iter 166 191204681633 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21244964626 ↔ P 191204681633 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 21244964626 ≠ iter k 191204681633 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2251: u = 11427 + 2251*32768 = 73772195, B = 42492784402, arrivals 148/202. -/
theorem cell14_arrivals :
    iter 148 42492784402 = 1 ∧ iter 202 382435059617 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 42492784402 ↔ P 382435059617 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 201, value 2. -/
theorem cell14_meet : iter 201 42492784402 = iter 201 382435059617 := by
  decide +kernel
/-- Cell 16 at j = 2251: u = 27811 + 2251*131072 = 295070883, B = 169960828690, arrivals 169/169. -/
theorem cell16_arrivals :
    iter 169 169960828690 = 1 ∧ iter 169 1529647458209 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 169960828690 ↔ P 1529647458209 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 53, value 1776431. -/
theorem cell16_meet : iter 53 169960828690 = iter 53 1529647458209 := by
  decide +kernel
/-- Cell 17 at j = 2251: u = 224419 + 2251*262144 = 590310563, B = 340018884370, arrivals 135/243. -/
theorem cell17_arrivals :
    iter 135 340018884370 = 1 ∧ iter 243 3060169959329 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 340018884370 ↔ P 3060169959329 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 242, value 2. -/
theorem cell17_meet : iter 242 340018884370 = iter 242 3060169959329 := by
  decide +kernel
/-- Cell 18 at j = 2251: u = 93347 + 2251*524288 = 1180265635, B = 679833005842, arrivals 179/209. -/
theorem cell18_arrivals :
    iter 179 679833005842 = 1 ∧ iter 209 6118497052577 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 679833005842 ↔ P 6118497052577 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 208, value 2. -/
theorem cell18_meet : iter 208 679833005842 = iter 208 6118497052577 := by
  decide +kernel
/-- Cell 28 at j = 2251: u = 409824419 + 2251*452984832 = 1020078681251, B = 587565320400658, arrivals 314/211. -/
theorem cell28_arrivals :
    iter 314 587565320400658 = 1 ∧ iter 211 5288087883605921 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 587565320400658 ↔ P 5288087883605921 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 587565320400658 ≠ iter k 5288087883605921 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 5 opposite-parity cells at j = 2251: [2, 5, 8, 13, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 10376722 ≠ iter k 93390497 ∧
    iter k 82982674 ≠ iter k 746844065 ∧
    iter k 664088338 ≠ iter k 5976795041 ∧
    iter k 21244964626 ≠ iter k 191204681633 ∧
    iter k 587565320400658 ≠ iter k 5288087883605921 :=
  ⟨cell2_never_meet k, cell5_never_meet k, cell8_never_meet k, cell13_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2251
