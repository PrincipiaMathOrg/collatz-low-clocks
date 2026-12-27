set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3031.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3031, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3031 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3031.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3031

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










/-- Cell 0 at j = 3031: u = 0 + 3031*2 = 6062, B = 3491794, arrivals 106/163. -/
theorem cell0_arrivals :
    iter 106 3491794 = 1 ∧ iter 163 31426145 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3491794 ↔ P 31426145 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3491794 ≠ iter k 31426145 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3031: u = 1 + 3031*4 = 12125, B = 6984082, arrivals 61/88. -/
theorem cell1_arrivals :
    iter 61 6984082 = 1 ∧ iter 88 62856737 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6984082 ↔ P 62856737 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 6984082 ≠ iter k 62856737 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3031: u = 7 + 3031*8 = 24255, B = 13970962, arrivals 89/127. -/
theorem cell2_arrivals :
    iter 89 13970962 = 1 ∧ iter 127 125738657 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13970962 ↔ P 125738657 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 126, value 2. -/
theorem cell2_meet : iter 126 13970962 = iter 126 125738657 := by
  decide +kernel
/-- Cell 3 at j = 3031: u = 11 + 3031*16 = 48507, B = 27940114, arrivals 166/74. -/
theorem cell3_arrivals :
    iter 166 27940114 = 1 ∧ iter 74 251461025 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27940114 ↔ P 251461025 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 165, value 2. -/
theorem cell3_meet : iter 165 27940114 = iter 165 251461025 := by
  decide +kernel
/-- Cell 4 at j = 3031: u = 19 + 3031*32 = 97011, B = 55878418, arrivals 91/213. -/
theorem cell4_arrivals :
    iter 91 55878418 = 1 ∧ iter 213 502905761 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 55878418 ↔ P 502905761 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 212, value 2. -/
theorem cell4_meet : iter 212 55878418 = iter 212 502905761 := by
  decide +kernel
/-- Cell 5 at j = 3031: u = 3 + 3031*64 = 193987, B = 111736594, arrivals 92/92. -/
theorem cell5_arrivals :
    iter 92 111736594 = 1 ∧ iter 92 1005629345 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 111736594 ↔ P 1005629345 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 33, value 15118526. -/
theorem cell5_meet : iter 33 111736594 = iter 33 1005629345 := by
  decide +kernel
/-- Cell 6 at j = 3031: u = 99 + 3031*128 = 388067, B = 223526674, arrivals 112/215. -/
theorem cell6_arrivals :
    iter 112 223526674 = 1 ∧ iter 215 2011740065 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 223526674 ↔ P 2011740065 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 223526674 ≠ iter k 2011740065 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3031: u = 35 + 3031*256 = 775971, B = 446959378, arrivals 94/94. -/
theorem cell7_arrivals :
    iter 94 446959378 = 1 ∧ iter 94 4022634401 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 446959378 ↔ P 4022634401 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 56, value 425702. -/
theorem cell7_meet : iter 56 446959378 = iter 56 4022634401 := by
  decide +kernel
/-- Cell 8 at j = 3031: u = 419 + 3031*512 = 1552291, B = 894119698, arrivals 114/114. -/
theorem cell8_arrivals :
    iter 114 894119698 = 1 ∧ iter 114 8047077281 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 894119698 ↔ P 8047077281 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 58, value 638696. -/
theorem cell8_meet : iter 58 894119698 = iter 58 8047077281 := by
  decide +kernel
/-- Cell 9 at j = 3031: u = 675 + 3031*1024 = 3104419, B = 1788145426, arrivals 172/115. -/
theorem cell9_arrivals :
    iter 172 1788145426 = 1 ∧ iter 115 16093308833 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1788145426 ↔ P 16093308833 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1788145426 ≠ iter k 16093308833 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3031: u = 163 + 3031*2048 = 6207651, B = 3575607058, arrivals 97/97. -/
theorem cell10_arrivals :
    iter 97 3575607058 = 1 ∧ iter 97 32180463521 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3575607058 ↔ P 32180463521 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 87, value 11. -/
theorem cell10_meet : iter 87 3575607058 = iter 87 32180463521 := by
  decide +kernel
/-- Cell 11 at j = 3031: u = 1187 + 3031*4096 = 12416163, B = 7151709970, arrivals 220/144. -/
theorem cell11_arrivals :
    iter 220 7151709970 = 1 ∧ iter 144 64365389729 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7151709970 ↔ P 64365389729 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 219, value 2. -/
theorem cell11_meet : iter 219 7151709970 = iter 219 64365389729 := by
  decide +kernel
/-- Cell 12 at j = 3031: u = 7331 + 3031*8192 = 24837283, B = 14306275090, arrivals 99/213. -/
theorem cell12_arrivals :
    iter 99 14306275090 = 1 ∧ iter 213 128756475809 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14306275090 ↔ P 128756475809 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 212, value 2. -/
theorem cell12_meet : iter 212 14306275090 = iter 212 128756475809 := by
  decide +kernel
/-- Cell 13 at j = 3031: u = 3235 + 3031*16384 = 49663139, B = 28605968146, arrivals 198/176. -/
theorem cell13_arrivals :
    iter 198 28605968146 = 1 ∧ iter 176 257453713313 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28605968146 ↔ P 257453713313 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 197, value 2. -/
theorem cell13_meet : iter 197 28605968146 = iter 197 257453713313 := by
  decide +kernel
/-- Cell 14 at j = 3031: u = 11427 + 3031*32768 = 99331235, B = 57214791442, arrivals 177/204. -/
theorem cell14_arrivals :
    iter 177 57214791442 = 1 ∧ iter 204 514933122977 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 57214791442 ↔ P 514933122977 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 57214791442 ≠ iter k 514933122977 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3031: u = 27811 + 3031*131072 = 397307043, B = 228848856850, arrivals 122/263. -/
theorem cell16_arrivals :
    iter 122 228848856850 = 1 ∧ iter 263 2059639711649 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 228848856850 ↔ P 2059639711649 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 228848856850 ≠ iter k 2059639711649 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3031: u = 224419 + 3031*262144 = 794782883, B = 457794940690, arrivals 123/188. -/
theorem cell17_arrivals :
    iter 123 457794940690 = 1 ∧ iter 188 4120154466209 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 457794940690 ↔ P 4120154466209 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 457794940690 ≠ iter k 4120154466209 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3031: u = 93347 + 3031*524288 = 1589210275, B = 915385118482, arrivals 143/105. -/
theorem cell18_arrivals :
    iter 143 915385118482 = 1 ∧ iter 105 8238466066337 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 915385118482 ↔ P 8238466066337 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 142, value 2. -/
theorem cell18_meet : iter 142 915385118482 = iter 142 8238466066337 := by
  decide +kernel
/-- Cell 28 at j = 3031: u = 409824419 + 3031*452984832 = 1373406850211, B = 791082345721618, arrivals 213/232. -/
theorem cell28_arrivals :
    iter 213 791082345721618 = 1 ∧ iter 232 7119741111494561 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 791082345721618 ↔ P 7119741111494561 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 791082345721618 ≠ iter k 7119741111494561 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 3031: [0, 1, 6, 9, 14, 16, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3491794 ≠ iter k 31426145 ∧
    iter k 6984082 ≠ iter k 62856737 ∧
    iter k 223526674 ≠ iter k 2011740065 ∧
    iter k 1788145426 ≠ iter k 16093308833 ∧
    iter k 57214791442 ≠ iter k 514933122977 ∧
    iter k 228848856850 ≠ iter k 2059639711649 ∧
    iter k 457794940690 ≠ iter k 4120154466209 ∧
    iter k 791082345721618 ≠ iter k 7119741111494561 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell6_never_meet k, cell9_never_meet k, cell14_never_meet k, cell16_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3031
