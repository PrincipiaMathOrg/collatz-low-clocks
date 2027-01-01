set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3103.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3103, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3103 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3103.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3103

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










/-- Cell 0 at j = 3103: u = 0 + 3103*2 = 6206, B = 3574738, arrivals 152/125. -/
theorem cell0_arrivals :
    iter 152 3574738 = 1 ∧ iter 125 32172641 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3574738 ↔ P 32172641 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3574738 ≠ iter k 32172641 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3103: u = 1 + 3103*4 = 12413, B = 7149970, arrivals 191/69. -/
theorem cell1_arrivals :
    iter 191 7149970 = 1 ∧ iter 69 64349729 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7149970 ↔ P 64349729 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 190, value 2. -/
theorem cell1_meet : iter 190 7149970 = iter 190 64349729 := by
  decide +kernel
/-- Cell 2 at j = 3103: u = 7 + 3103*8 = 24831, B = 14302738, arrivals 84/100. -/
theorem cell2_arrivals :
    iter 84 14302738 = 1 ∧ iter 100 128724641 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14302738 ↔ P 128724641 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 99, value 2. -/
theorem cell2_meet : iter 99 14302738 = iter 99 128724641 := by
  decide +kernel
/-- Cell 3 at j = 3103: u = 11 + 3103*16 = 49659, B = 28603666, arrivals 101/71. -/
theorem cell3_arrivals :
    iter 101 28603666 = 1 ∧ iter 71 257432993 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28603666 ↔ P 257432993 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 100, value 2. -/
theorem cell3_meet : iter 100 28603666 = iter 100 257432993 := by
  decide +kernel
/-- Cell 4 at j = 3103: u = 19 + 3103*32 = 99315, B = 57205522, arrivals 86/121. -/
theorem cell4_arrivals :
    iter 86 57205522 = 1 ∧ iter 121 514849697 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 57205522 ↔ P 514849697 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 57205522 ≠ iter k 514849697 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3103: u = 3 + 3103*64 = 198595, B = 114390802, arrivals 176/119. -/
theorem cell5_arrivals :
    iter 176 114390802 = 1 ∧ iter 119 1029517217 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 114390802 ↔ P 1029517217 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 114390802 ≠ iter k 1029517217 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3103: u = 99 + 3103*128 = 397283, B = 228835090, arrivals 196/88. -/
theorem cell6_arrivals :
    iter 196 228835090 = 1 ∧ iter 88 2059515809 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 228835090 ↔ P 2059515809 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 195, value 2. -/
theorem cell6_meet : iter 195 228835090 = iter 195 2059515809 := by
  decide +kernel
/-- Cell 7 at j = 3103: u = 35 + 3103*256 = 794403, B = 457576210, arrivals 124/124. -/
theorem cell7_arrivals :
    iter 124 457576210 = 1 ∧ iter 124 4118185889 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 457576210 ↔ P 4118185889 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 103070900. -/
theorem cell7_meet : iter 18 457576210 = iter 18 4118185889 := by
  decide +kernel
/-- Cell 8 at j = 3103: u = 419 + 3103*512 = 1589155, B = 915353362, arrivals 179/133. -/
theorem cell8_arrivals :
    iter 179 915353362 = 1 ∧ iter 133 8238180257 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 915353362 ↔ P 8238180257 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 178, value 2. -/
theorem cell8_meet : iter 178 915353362 = iter 178 8238180257 := by
  decide +kernel
/-- Cell 9 at j = 3103: u = 675 + 3103*1024 = 3178147, B = 1830612754, arrivals 126/134. -/
theorem cell9_arrivals :
    iter 126 1830612754 = 1 ∧ iter 134 16475514785 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1830612754 ↔ P 16475514785 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 133, value 2. -/
theorem cell9_meet : iter 133 1830612754 = iter 133 16475514785 := by
  decide +kernel
/-- Cell 10 at j = 3103: u = 163 + 3103*2048 = 6355107, B = 3660541714, arrivals 108/162. -/
theorem cell10_arrivals :
    iter 108 3660541714 = 1 ∧ iter 162 32944875425 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3660541714 ↔ P 32944875425 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 161, value 2. -/
theorem cell10_meet : iter 161 3660541714 = iter 161 32944875425 := by
  decide +kernel
/-- Cell 11 at j = 3103: u = 1187 + 3103*4096 = 12711075, B = 7321579282, arrivals 125/163. -/
theorem cell11_arrivals :
    iter 125 7321579282 = 1 ∧ iter 163 65894213537 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7321579282 ↔ P 65894213537 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 162, value 2. -/
theorem cell11_meet : iter 162 7321579282 = iter 162 65894213537 := by
  decide +kernel
/-- Cell 12 at j = 3103: u = 7331 + 3103*8192 = 25427107, B = 14646013714, arrivals 94/351. -/
theorem cell12_arrivals :
    iter 94 14646013714 = 1 ∧ iter 351 131814123425 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14646013714 ↔ P 131814123425 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 14646013714 ≠ iter k 131814123425 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3103: u = 3235 + 3103*16384 = 50842787, B = 29285445394, arrivals 176/203. -/
theorem cell13_arrivals :
    iter 176 29285445394 = 1 ∧ iter 203 263569008545 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29285445394 ↔ P 263569008545 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 29285445394 ≠ iter k 263569008545 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3103: u = 11427 + 3103*32768 = 101690531, B = 58573745938, arrivals 166/131. -/
theorem cell14_arrivals :
    iter 166 58573745938 = 1 ∧ iter 131 527163713441 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 58573745938 ↔ P 527163713441 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 58573745938 ≠ iter k 527163713441 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3103: u = 27811 + 3103*131072 = 406744227, B = 234284674834, arrivals 114/271. -/
theorem cell16_arrivals :
    iter 114 234284674834 = 1 ∧ iter 271 2108562073505 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 234284674834 ↔ P 2108562073505 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 234284674834 ≠ iter k 2108562073505 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3103: u = 224419 + 3103*262144 = 813657251, B = 468666576658, arrivals 134/207. -/
theorem cell17_arrivals :
    iter 134 468666576658 = 1 ∧ iter 207 4217999189921 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 468666576658 ↔ P 4217999189921 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 468666576658 ≠ iter k 4217999189921 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3103: u = 93347 + 3103*524288 = 1626959011, B = 937128390418, arrivals 170/235. -/
theorem cell18_arrivals :
    iter 170 937128390418 = 1 ∧ iter 235 8434155513761 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 937128390418 ↔ P 8434155513761 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 937128390418 ≠ iter k 8434155513761 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3103: u = 409824419 + 3103*452984832 = 1406021758115, B = 809868532674322, arrivals 202/202. -/
theorem cell28_arrivals :
    iter 202 809868532674322 = 1 ∧ iter 202 7288816794068897 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 809868532674322 ↔ P 7288816794068897 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 77, value 268132079. -/
theorem cell28_meet : iter 77 809868532674322 = iter 77 7288816794068897 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 3103: [0, 4, 5, 12, 13, 14, 16, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3574738 ≠ iter k 32172641 ∧
    iter k 57205522 ≠ iter k 514849697 ∧
    iter k 114390802 ≠ iter k 1029517217 ∧
    iter k 14646013714 ≠ iter k 131814123425 ∧
    iter k 29285445394 ≠ iter k 263569008545 ∧
    iter k 58573745938 ≠ iter k 527163713441 ∧
    iter k 234284674834 ≠ iter k 2108562073505 ∧
    iter k 468666576658 ≠ iter k 4217999189921 ∧
    iter k 937128390418 ≠ iter k 8434155513761 :=
  ⟨cell0_never_meet k, cell4_never_meet k, cell5_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k, cell16_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3103
