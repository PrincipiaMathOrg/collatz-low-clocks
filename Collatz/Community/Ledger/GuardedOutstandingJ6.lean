set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 6.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 6, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 6 pointwise slice only.  The j = 0..4 slices were formalized
separately and j = 5 was already drafted concurrently; none is
duplicated here.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 6.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ6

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



/-- Cell 0 at j = 6: u = 0 + 6*2 = 12, B = 6994, arrivals 70/59. -/
theorem cell0_arrivals :
    iter 70 6994 = 1 ∧ iter 59 62945 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6994 ↔ P 62945 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 6994 ≠ iter k 62945 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 6: u = 1 + 6*4 = 25, B = 14482, arrivals 68/33. -/
theorem cell1_arrivals :
    iter 68 14482 = 1 ∧ iter 33 130337 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14482 ↔ P 130337 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 14482 ≠ iter k 130337 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 6: u = 7 + 6*8 = 55, B = 31762, arrivals 85/53. -/
theorem cell2_arrivals :
    iter 85 31762 = 1 ∧ iter 53 285857 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31762 ↔ P 285857 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 84, value 2. -/
theorem cell2_meet : iter 84 31762 = iter 84 285857 := by
  decide +kernel
/-- Cell 3 at j = 6: u = 11 + 6*16 = 107, B = 61714, arrivals 92/181. -/
theorem cell3_arrivals :
    iter 92 61714 = 1 ∧ iter 181 555425 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 61714 ↔ P 555425 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 61714 ≠ iter k 555425 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 6: u = 19 + 6*32 = 211, B = 121618, arrivals 60/109. -/
theorem cell4_arrivals :
    iter 60 121618 = 1 ∧ iter 109 1094561 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 121618 ↔ P 1094561 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 121618 ≠ iter k 1094561 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 6: u = 3 + 6*64 = 387, B = 222994, arrivals 102/64. -/
theorem cell5_arrivals :
    iter 102 222994 = 1 ∧ iter 64 2006945 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 222994 ↔ P 2006945 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 101, value 2. -/
theorem cell5_meet : iter 101 222994 = iter 101 2006945 := by
  decide +kernel
/-- Cell 6 at j = 6: u = 99 + 6*128 = 867, B = 499474, arrivals 211/165. -/
theorem cell6_arrivals :
    iter 211 499474 = 1 ∧ iter 165 4495265 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 499474 ↔ P 4495265 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 210, value 2. -/
theorem cell6_meet : iter 210 499474 = iter 210 4495265 := by
  decide +kernel
/-- Cell 7 at j = 6: u = 35 + 6*256 = 1571, B = 904978, arrivals 93/77. -/
theorem cell7_arrivals :
    iter 93 904978 = 1 ∧ iter 77 8144801 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 904978 ↔ P 8144801 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 92, value 2. -/
theorem cell7_meet : iter 92 904978 = iter 92 8144801 := by
  decide +kernel
/-- Cell 8 at j = 6: u = 419 + 6*512 = 3491, B = 2010898, arrivals 94/48. -/
theorem cell8_arrivals :
    iter 94 2010898 = 1 ∧ iter 48 18098081 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2010898 ↔ P 18098081 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 93, value 2. -/
theorem cell8_meet : iter 93 2010898 = iter 93 18098081 := by
  decide +kernel
/-- Cell 9 at j = 6: u = 675 + 6*1024 = 6819, B = 3927826, arrivals 84/160. -/
theorem cell9_arrivals :
    iter 84 3927826 = 1 ∧ iter 160 35350433 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3927826 ↔ P 35350433 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 159, value 2. -/
theorem cell9_meet : iter 159 3927826 = iter 159 35350433 := by
  decide +kernel
/-- Cell 10 at j = 6: u = 163 + 6*2048 = 12451, B = 7171858, arrivals 88/96. -/
theorem cell10_arrivals :
    iter 88 7171858 = 1 ∧ iter 96 64546721 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7171858 ↔ P 64546721 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 95, value 2. -/
theorem cell10_meet : iter 95 7171858 = iter 95 64546721 := by
  decide +kernel
/-- Cell 11 at j = 6: u = 1187 + 6*4096 = 25763, B = 14839570, arrivals 135/219. -/
theorem cell11_arrivals :
    iter 135 14839570 = 1 ∧ iter 219 133556129 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14839570 ↔ P 133556129 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 218, value 2. -/
theorem cell11_meet : iter 218 14839570 = iter 218 133556129 := by
  decide +kernel
/-- Cell 12 at j = 6: u = 7331 + 6*8192 = 56483, B = 32534290, arrivals 87/133. -/
theorem cell12_arrivals :
    iter 87 32534290 = 1 ∧ iter 133 292808609 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32534290 ↔ P 292808609 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 132, value 2. -/
theorem cell12_meet : iter 132 32534290 = iter 132 292808609 := by
  decide +kernel
/-- Cell 13 at j = 6: u = 3235 + 6*16384 = 101539, B = 58486546, arrivals 164/102. -/
theorem cell13_arrivals :
    iter 164 58486546 = 1 ∧ iter 102 526378913 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 58486546 ↔ P 526378913 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 163, value 2. -/
theorem cell13_meet : iter 163 58486546 = iter 163 526378913 := by
  decide +kernel
/-- Cell 14 at j = 6: u = 11427 + 6*32768 = 208035, B = 119828242, arrivals 111/95. -/
theorem cell14_arrivals :
    iter 111 119828242 = 1 ∧ iter 95 1078454177 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 119828242 ↔ P 1078454177 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 110, value 2. -/
theorem cell14_meet : iter 110 119828242 = iter 110 1078454177 := by
  decide +kernel
/-- Cell 16 at j = 6: u = 27811 + 6*131072 = 814243, B = 469004050, arrivals 132/105. -/
theorem cell16_arrivals :
    iter 132 469004050 = 1 ∧ iter 105 4221036449 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 469004050 ↔ P 4221036449 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 469004050 ≠ iter k 4221036449 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 6: u = 224419 + 6*262144 = 1797283, B = 1035235090, arrivals 84/168. -/
theorem cell17_arrivals :
    iter 84 1035235090 = 1 ∧ iter 168 9317115809 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1035235090 ↔ P 9317115809 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 167, value 2. -/
theorem cell17_meet : iter 167 1035235090 = iter 167 9317115809 := by
  decide +kernel
/-- Cell 18 at j = 6: u = 93347 + 6*524288 = 3239075, B = 1865707282, arrivals 134/169. -/
theorem cell18_arrivals :
    iter 134 1865707282 = 1 ∧ iter 169 16791365537 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1865707282 ↔ P 16791365537 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1865707282 ≠ iter k 16791365537 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 6: u = 409824419 + 6*452984832 = 3127733411, B = 1801574444818, arrivals 144/174. -/
theorem cell28_arrivals :
    iter 144 1801574444818 = 1 ∧ iter 174 16214170003361 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1801574444818 ↔ P 16214170003361 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 173, value 2. -/
theorem cell28_meet : iter 173 1801574444818 = iter 173 16214170003361 := by
  decide +kernel
/-- The six opposite-parity cells at j = 6: [0, 1, 3, 4, 16, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 6994 ≠ iter k 62945 ∧
    iter k 14482 ≠ iter k 130337 ∧
    iter k 61714 ≠ iter k 555425 ∧
    iter k 121618 ≠ iter k 1094561 ∧
    iter k 469004050 ≠ iter k 4221036449 ∧
    iter k 1865707282 ≠ iter k 16791365537 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell3_never_meet k, cell4_never_meet k, cell16_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ6
