set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 329.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 329, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 329 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 329.  For the 2 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ329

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










/-- Cell 0 at j = 329: u = 0 + 329*2 = 658, B = 379090, arrivals 55/163. -/
theorem cell0_arrivals :
    iter 55 379090 = 1 ∧ iter 163 3411809 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 379090 ↔ P 3411809 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 162, value 2. -/
theorem cell0_meet : iter 162 379090 = iter 162 3411809 := by
  decide +kernel
/-- Cell 1 at j = 329: u = 1 + 329*4 = 1317, B = 758674, arrivals 118/56. -/
theorem cell1_arrivals :
    iter 118 758674 = 1 ∧ iter 56 6828065 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 758674 ↔ P 6828065 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 117, value 2. -/
theorem cell1_meet : iter 117 758674 = iter 117 6828065 := by
  decide +kernel
/-- Cell 2 at j = 329: u = 7 + 329*8 = 2639, B = 1520146, arrivals 146/89. -/
theorem cell2_arrivals :
    iter 146 1520146 = 1 ∧ iter 89 13681313 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1520146 ↔ P 13681313 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 1520146 ≠ iter k 13681313 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 329: u = 11 + 329*16 = 5275, B = 3038482, arrivals 90/74. -/
theorem cell3_arrivals :
    iter 90 3038482 = 1 ∧ iter 74 27346337 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3038482 ↔ P 27346337 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 89, value 2. -/
theorem cell3_meet : iter 89 3038482 = iter 89 27346337 := by
  decide +kernel
/-- Cell 4 at j = 329: u = 19 + 329*32 = 10547, B = 6075154, arrivals 83/121. -/
theorem cell4_arrivals :
    iter 83 6075154 = 1 ∧ iter 121 54676385 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6075154 ↔ P 54676385 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 120, value 2. -/
theorem cell4_meet : iter 120 6075154 = iter 120 54676385 := by
  decide +kernel
/-- Cell 5 at j = 329: u = 3 + 329*64 = 21059, B = 12130066, arrivals 84/84. -/
theorem cell5_arrivals :
    iter 84 12130066 = 1 ∧ iter 84 109170593 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12130066 ↔ P 109170593 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 22, value 4610837. -/
theorem cell5_meet : iter 22 12130066 = iter 22 109170593 := by
  decide +kernel
/-- Cell 6 at j = 329: u = 99 + 329*128 = 42211, B = 24313618, arrivals 150/150. -/
theorem cell6_arrivals :
    iter 150 24313618 = 1 ∧ iter 150 218822561 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24313618 ↔ P 218822561 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 20, value 4107557. -/
theorem cell6_meet : iter 20 24313618 = iter 20 218822561 := by
  decide +kernel
/-- Cell 7 at j = 329: u = 35 + 329*256 = 84259, B = 48533266, arrivals 162/162. -/
theorem cell7_arrivals :
    iter 162 48533266 = 1 ∧ iter 162 436799393 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 48533266 ↔ P 436799393 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 7288211. -/
theorem cell7_meet : iter 17 48533266 = iter 17 436799393 := by
  decide +kernel
/-- Cell 8 at j = 329: u = 419 + 329*512 = 168867, B = 97267474, arrivals 171/171. -/
theorem cell8_arrivals :
    iter 171 97267474 = 1 ∧ iter 171 875407265 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 97267474 ↔ P 875407265 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 5477474. -/
theorem cell8_meet : iter 20 97267474 = iter 20 875407265 := by
  decide +kernel
/-- Cell 9 at j = 329: u = 675 + 329*1024 = 337571, B = 194440978, arrivals 96/96. -/
theorem cell9_arrivals :
    iter 96 194440978 = 1 ∧ iter 96 1749968801 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 194440978 ↔ P 1749968801 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 21, value 5474828. -/
theorem cell9_meet : iter 21 194440978 = iter 21 1749968801 := by
  decide +kernel
/-- Cell 10 at j = 329: u = 163 + 329*2048 = 673955, B = 388198162, arrivals 65/165. -/
theorem cell10_arrivals :
    iter 65 388198162 = 1 ∧ iter 165 3493783457 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 388198162 ↔ P 3493783457 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 164, value 2. -/
theorem cell10_meet : iter 164 388198162 = iter 164 3493783457 := by
  decide +kernel
/-- Cell 11 at j = 329: u = 1187 + 329*4096 = 1348771, B = 776892178, arrivals 98/166. -/
theorem cell11_arrivals :
    iter 98 776892178 = 1 ∧ iter 166 6992029601 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 776892178 ↔ P 6992029601 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 165, value 2. -/
theorem cell11_meet : iter 165 776892178 = iter 165 6992029601 := by
  decide +kernel
/-- Cell 12 at j = 329: u = 7331 + 329*8192 = 2702499, B = 1556639506, arrivals 137/175. -/
theorem cell12_arrivals :
    iter 137 1556639506 = 1 ∧ iter 175 14009755553 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1556639506 ↔ P 14009755553 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 174, value 2. -/
theorem cell12_meet : iter 174 1556639506 = iter 174 14009755553 := by
  decide +kernel
/-- Cell 13 at j = 329: u = 3235 + 329*16384 = 5393571, B = 3106696978, arrivals 149/241. -/
theorem cell13_arrivals :
    iter 149 3106696978 = 1 ∧ iter 241 27960272801 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3106696978 ↔ P 27960272801 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 240, value 2. -/
theorem cell13_meet : iter 240 3106696978 = iter 240 27960272801 := by
  decide +kernel
/-- Cell 14 at j = 329: u = 11427 + 329*32768 = 10792099, B = 6216249106, arrivals 158/150. -/
theorem cell14_arrivals :
    iter 158 6216249106 = 1 ∧ iter 150 55946241953 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6216249106 ↔ P 55946241953 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 157, value 2. -/
theorem cell14_meet : iter 157 6216249106 = iter 157 55946241953 := by
  decide +kernel
/-- Cell 16 at j = 329: u = 27811 + 329*131072 = 43150499, B = 24854687506, arrivals 244/244. -/
theorem cell16_arrivals :
    iter 244 24854687506 = 1 ∧ iter 244 223692187553 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24854687506 ↔ P 223692187553 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 50, value 692750. -/
theorem cell16_meet : iter 50 24854687506 = iter 50 223692187553 := by
  decide +kernel
/-- Cell 17 at j = 329: u = 224419 + 329*262144 = 86469795, B = 49806602002, arrivals 142/172. -/
theorem cell17_arrivals :
    iter 142 49806602002 = 1 ∧ iter 172 448259418017 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 49806602002 ↔ P 448259418017 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 171, value 2. -/
theorem cell17_meet : iter 171 49806602002 = iter 171 448259418017 := by
  decide +kernel
/-- Cell 18 at j = 329: u = 93347 + 329*524288 = 172584099, B = 99408441106, arrivals 89/246. -/
theorem cell18_arrivals :
    iter 89 99408441106 = 1 ∧ iter 246 894675969953 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 99408441106 ↔ P 894675969953 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 99408441106 ≠ iter k 894675969953 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 329: u = 409824419 + 329*452984832 = 149441834147, B = 86078496468754, arrivals 148/162. -/
theorem cell28_arrivals :
    iter 148 86078496468754 = 1 ∧ iter 162 774706468218785 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 86078496468754 ↔ P 774706468218785 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 161, value 2. -/
theorem cell28_meet : iter 161 86078496468754 = iter 161 774706468218785 := by
  decide +kernel
/-- The 2 opposite-parity cells at j = 329: [2, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1520146 ≠ iter k 13681313 ∧
    iter k 99408441106 ≠ iter k 894675969953 :=
  ⟨cell2_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ329
