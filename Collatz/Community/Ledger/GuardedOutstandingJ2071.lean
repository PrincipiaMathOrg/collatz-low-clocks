set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2071.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2071, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2071 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2071.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2071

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










/-- Cell 0 at j = 2071: u = 0 + 2071*2 = 4142, B = 2385874, arrivals 153/69. -/
theorem cell0_arrivals :
    iter 153 2385874 = 1 ∧ iter 69 21472865 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2385874 ↔ P 21472865 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 152, value 2. -/
theorem cell0_meet : iter 152 2385874 = iter 152 21472865 := by
  decide +kernel
/-- Cell 1 at j = 2071: u = 1 + 2071*4 = 8285, B = 4772242, arrivals 70/154. -/
theorem cell1_arrivals :
    iter 70 4772242 = 1 ∧ iter 154 42950177 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4772242 ↔ P 42950177 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 153, value 2. -/
theorem cell1_meet : iter 153 4772242 = iter 153 42950177 := by
  decide +kernel
/-- Cell 2 at j = 2071: u = 7 + 2071*8 = 16575, B = 9547282, arrivals 147/128. -/
theorem cell2_arrivals :
    iter 147 9547282 = 1 ∧ iter 128 85925537 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9547282 ↔ P 85925537 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 9547282 ≠ iter k 85925537 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2071: u = 11 + 2071*16 = 33147, B = 19092754, arrivals 137/110. -/
theorem cell3_arrivals :
    iter 137 19092754 = 1 ∧ iter 110 171834785 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19092754 ↔ P 171834785 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 19092754 ≠ iter k 171834785 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2071: u = 19 + 2071*32 = 66291, B = 38183698, arrivals 73/138. -/
theorem cell4_arrivals :
    iter 73 38183698 = 1 ∧ iter 138 343653281 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38183698 ↔ P 343653281 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 38183698 ≠ iter k 343653281 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2071: u = 3 + 2071*64 = 132547, B = 76347154, arrivals 123/120. -/
theorem cell5_arrivals :
    iter 123 76347154 = 1 ∧ iter 120 687124385 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 76347154 ↔ P 687124385 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 76347154 ≠ iter k 687124385 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2071: u = 99 + 2071*128 = 265187, B = 152747794, arrivals 151/151. -/
theorem cell6_arrivals :
    iter 151 152747794 = 1 ∧ iter 151 1374730145 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 152747794 ↔ P 1374730145 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 56, value 16166. -/
theorem cell6_meet : iter 56 152747794 = iter 56 1374730145 := by
  decide +kernel
/-- Cell 7 at j = 2071: u = 35 + 2071*256 = 530211, B = 305401618, arrivals 187/187. -/
theorem cell7_arrivals :
    iter 187 305401618 = 1 ∧ iter 187 2748614561 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 305401618 ↔ P 2748614561 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 47, value 16547618. -/
theorem cell7_meet : iter 47 305401618 = iter 47 2748614561 := by
  decide +kernel
/-- Cell 8 at j = 2071: u = 419 + 2071*512 = 1060771, B = 611004178, arrivals 142/153. -/
theorem cell8_arrivals :
    iter 142 611004178 = 1 ∧ iter 153 5499037601 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 611004178 ↔ P 5499037601 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 611004178 ≠ iter k 5499037601 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2071: u = 675 + 2071*1024 = 2121379, B = 1221914386, arrivals 135/143. -/
theorem cell9_arrivals :
    iter 135 1221914386 = 1 ∧ iter 143 10997229473 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1221914386 ↔ P 10997229473 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 142, value 2. -/
theorem cell9_meet : iter 142 1221914386 = iter 142 10997229473 := by
  decide +kernel
/-- Cell 10 at j = 2071: u = 163 + 2071*2048 = 4241571, B = 2443144978, arrivals 155/182. -/
theorem cell10_arrivals :
    iter 155 2443144978 = 1 ∧ iter 182 21988304801 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2443144978 ↔ P 21988304801 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2443144978 ≠ iter k 21988304801 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2071: u = 1187 + 2071*4096 = 8484003, B = 4886785810, arrivals 110/110. -/
theorem cell11_arrivals :
    iter 110 4886785810 = 1 ∧ iter 110 43981072289 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4886785810 ↔ P 43981072289 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 74, value 12944. -/
theorem cell11_meet : iter 74 4886785810 = iter 74 43981072289 := by
  decide +kernel
/-- Cell 12 at j = 2071: u = 7331 + 2071*8192 = 16972963, B = 9776426770, arrivals 119/146. -/
theorem cell12_arrivals :
    iter 119 9776426770 = 1 ∧ iter 146 87987840929 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9776426770 ↔ P 87987840929 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 9776426770 ≠ iter k 87987840929 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2071: u = 3235 + 2071*16384 = 33934499, B = 19546271506, arrivals 193/131. -/
theorem cell13_arrivals :
    iter 193 19546271506 = 1 ∧ iter 131 175916443553 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19546271506 ↔ P 175916443553 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 192, value 2. -/
theorem cell13_meet : iter 192 19546271506 = iter 192 175916443553 := by
  decide +kernel
/-- Cell 14 at j = 2071: u = 11427 + 2071*32768 = 67873955, B = 39095398162, arrivals 186/224. -/
theorem cell14_arrivals :
    iter 186 39095398162 = 1 ∧ iter 224 351858583457 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39095398162 ↔ P 351858583457 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 223, value 2. -/
theorem cell14_meet : iter 223 39095398162 = iter 223 351858583457 := by
  decide +kernel
/-- Cell 16 at j = 2071: u = 27811 + 2071*131072 = 271477923, B = 156371283730, arrivals 188/180. -/
theorem cell16_arrivals :
    iter 188 156371283730 = 1 ∧ iter 180 1407341553569 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 156371283730 ↔ P 1407341553569 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 187, value 2. -/
theorem cell16_meet : iter 187 156371283730 = iter 187 1407341553569 := by
  decide +kernel
/-- Cell 17 at j = 2071: u = 224419 + 2071*262144 = 543124643, B = 312839794450, arrivals 151/124. -/
theorem cell17_arrivals :
    iter 151 312839794450 = 1 ∧ iter 124 2815558150049 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 312839794450 ↔ P 2815558150049 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 312839794450 ≠ iter k 2815558150049 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2071: u = 93347 + 2071*524288 = 1085893795, B = 625474826002, arrivals 163/190. -/
theorem cell18_arrivals :
    iter 163 625474826002 = 1 ∧ iter 190 5629273434017 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 625474826002 ↔ P 5629273434017 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 625474826002 ≠ iter k 5629273434017 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2071: u = 409824419 + 2071*452984832 = 938541411491, B = 540599853018898, arrivals 279/279. -/
theorem cell28_arrivals :
    iter 279 540599853018898 = 1 ∧ iter 279 4865398677170081 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 540599853018898 ↔ P 4865398677170081 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 38, value 84659590523. -/
theorem cell28_meet : iter 38 540599853018898 = iter 38 4865398677170081 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 2071: [2, 3, 4, 5, 8, 10, 12, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 9547282 ≠ iter k 85925537 ∧
    iter k 19092754 ≠ iter k 171834785 ∧
    iter k 38183698 ≠ iter k 343653281 ∧
    iter k 76347154 ≠ iter k 687124385 ∧
    iter k 611004178 ≠ iter k 5499037601 ∧
    iter k 2443144978 ≠ iter k 21988304801 ∧
    iter k 9776426770 ≠ iter k 87987840929 ∧
    iter k 312839794450 ≠ iter k 2815558150049 ∧
    iter k 625474826002 ≠ iter k 5629273434017 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell8_never_meet k, cell10_never_meet k, cell12_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2071
