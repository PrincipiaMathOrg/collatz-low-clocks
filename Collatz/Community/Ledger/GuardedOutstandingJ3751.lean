set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3751.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3751, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3751 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3751.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3751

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










/-- Cell 0 at j = 3751: u = 0 + 3751*2 = 7502, B = 4321234, arrivals 65/149. -/
theorem cell0_arrivals :
    iter 65 4321234 = 1 ∧ iter 149 38891105 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4321234 ↔ P 38891105 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 148, value 2. -/
theorem cell0_meet : iter 148 4321234 = iter 148 38891105 := by
  decide +kernel
/-- Cell 1 at j = 3751: u = 1 + 3751*4 = 15005, B = 8642962, arrivals 66/66. -/
theorem cell1_arrivals :
    iter 66 8642962 = 1 ∧ iter 66 77786657 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8642962 ↔ P 77786657 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 51, value 362. -/
theorem cell1_meet : iter 51 8642962 = iter 51 77786657 := by
  decide +kernel
/-- Cell 2 at j = 3751: u = 7 + 3751*8 = 30015, B = 17288722, arrivals 83/151. -/
theorem cell2_arrivals :
    iter 83 17288722 = 1 ∧ iter 151 155598497 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17288722 ↔ P 155598497 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 150, value 2. -/
theorem cell2_meet : iter 150 17288722 = iter 150 155598497 := by
  decide +kernel
/-- Cell 3 at j = 3751: u = 11 + 3751*16 = 60027, B = 34575634, arrivals 76/68. -/
theorem cell3_arrivals :
    iter 76 34575634 = 1 ∧ iter 68 311180705 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34575634 ↔ P 311180705 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 75, value 2. -/
theorem cell3_meet : iter 75 34575634 = iter 75 311180705 := by
  decide +kernel
/-- Cell 4 at j = 3751: u = 19 + 3751*32 = 120051, B = 69149458, arrivals 142/123. -/
theorem cell4_arrivals :
    iter 142 69149458 = 1 ∧ iter 123 622345121 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 69149458 ↔ P 622345121 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 69149458 ≠ iter k 622345121 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3751: u = 3 + 3751*64 = 240067, B = 138278674, arrivals 154/154. -/
theorem cell5_arrivals :
    iter 154 138278674 = 1 ∧ iter 154 1244508065 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 138278674 ↔ P 1244508065 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 97, value 1883. -/
theorem cell5_meet : iter 97 138278674 = iter 97 1244508065 := by
  decide +kernel
/-- Cell 6 at j = 3751: u = 99 + 3751*128 = 480227, B = 276610834, arrivals 155/155. -/
theorem cell6_arrivals :
    iter 155 276610834 = 1 ∧ iter 155 2489497505 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 276610834 ↔ P 2489497505 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 98, value 1883. -/
theorem cell6_meet : iter 98 276610834 = iter 98 2489497505 := by
  decide +kernel
/-- Cell 7 at j = 3751: u = 35 + 3751*256 = 960291, B = 553127698, arrivals 145/210. -/
theorem cell7_arrivals :
    iter 145 553127698 = 1 ∧ iter 210 4978149281 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 553127698 ↔ P 4978149281 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 553127698 ≠ iter k 4978149281 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 3751: u = 419 + 3751*512 = 1920931, B = 1106456338, arrivals 89/138. -/
theorem cell8_arrivals :
    iter 89 1106456338 = 1 ∧ iter 138 9958107041 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1106456338 ↔ P 9958107041 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 1106456338 ≠ iter k 9958107041 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3751: u = 675 + 3751*1024 = 3841699, B = 2212818706, arrivals 128/147. -/
theorem cell9_arrivals :
    iter 128 2212818706 = 1 ∧ iter 147 19915368353 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2212818706 ↔ P 19915368353 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2212818706 ≠ iter k 19915368353 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3751: u = 163 + 3751*2048 = 7682211, B = 4424953618, arrivals 75/143. -/
theorem cell10_arrivals :
    iter 75 4424953618 = 1 ∧ iter 143 39824582561 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4424953618 ↔ P 39824582561 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 142, value 2. -/
theorem cell10_meet : iter 142 4424953618 = iter 142 39824582561 := by
  decide +kernel
/-- Cell 11 at j = 3751: u = 1187 + 3751*4096 = 15365283, B = 8850403090, arrivals 141/141. -/
theorem cell11_arrivals :
    iter 141 8850403090 = 1 ∧ iter 141 79653627809 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8850403090 ↔ P 79653627809 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 29, value 78848012. -/
theorem cell11_meet : iter 29 8850403090 = iter 29 79653627809 := by
  decide +kernel
/-- Cell 12 at j = 3751: u = 7331 + 3751*8192 = 30735523, B = 17703661330, arrivals 207/161. -/
theorem cell12_arrivals :
    iter 207 17703661330 = 1 ∧ iter 161 159332951969 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17703661330 ↔ P 159332951969 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 206, value 2. -/
theorem cell12_meet : iter 206 17703661330 = iter 206 159332951969 := by
  decide +kernel
/-- Cell 13 at j = 3751: u = 3235 + 3751*16384 = 61459619, B = 35400740626, arrivals 162/162. -/
theorem cell13_arrivals :
    iter 162 35400740626 = 1 ∧ iter 162 318606665633 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35400740626 ↔ P 318606665633 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 47, value 23680532. -/
theorem cell13_meet : iter 47 35400740626 = iter 47 318606665633 := by
  decide +kernel
/-- Cell 14 at j = 3751: u = 11427 + 3751*32768 = 122924195, B = 70804336402, arrivals 236/147. -/
theorem cell14_arrivals :
    iter 236 70804336402 = 1 ∧ iter 147 637239027617 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 70804336402 ↔ P 637239027617 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 70804336402 ≠ iter k 637239027617 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3751: u = 27811 + 3751*131072 = 491678883, B = 283207036690, arrivals 165/165. -/
theorem cell16_arrivals :
    iter 165 283207036690 = 1 ∧ iter 165 2548863330209 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 283207036690 ↔ P 2548863330209 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 30, value 420514022. -/
theorem cell16_meet : iter 30 283207036690 = iter 30 2548863330209 := by
  decide +kernel
/-- Cell 17 at j = 3751: u = 224419 + 3751*262144 = 983526563, B = 566511300370, arrivals 277/250. -/
theorem cell17_arrivals :
    iter 277 566511300370 = 1 ∧ iter 250 5098601703329 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 566511300370 ↔ P 5098601703329 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 566511300370 ≠ iter k 5098601703329 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3751: u = 93347 + 3751*524288 = 1966697635, B = 1132817837842, arrivals 110/167. -/
theorem cell18_arrivals :
    iter 110 1132817837842 = 1 ∧ iter 167 10195360540577 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1132817837842 ↔ P 10195360540577 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1132817837842 ≠ iter k 10195360540577 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3751: u = 409824419 + 3751*452984832 = 1699555929251, B = 978944215248658, arrivals 191/191. -/
theorem cell28_arrivals :
    iter 191 978944215248658 = 1 ∧ iter 191 8810497937237921 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 978944215248658 ↔ P 8810497937237921 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 45, value 32337912323. -/
theorem cell28_meet : iter 45 978944215248658 = iter 45 8810497937237921 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 3751: [4, 7, 8, 9, 14, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 69149458 ≠ iter k 622345121 ∧
    iter k 553127698 ≠ iter k 4978149281 ∧
    iter k 1106456338 ≠ iter k 9958107041 ∧
    iter k 2212818706 ≠ iter k 19915368353 ∧
    iter k 70804336402 ≠ iter k 637239027617 ∧
    iter k 566511300370 ≠ iter k 5098601703329 ∧
    iter k 1132817837842 ≠ iter k 10195360540577 :=
  ⟨cell4_never_meet k, cell7_never_meet k, cell8_never_meet k, cell9_never_meet k, cell14_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3751
