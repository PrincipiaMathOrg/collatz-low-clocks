set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 832.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 832, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 832 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 832.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ832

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










/-- Cell 0 at j = 832: u = 0 + 832*2 = 1664, B = 958546, arrivals 158/158. -/
theorem cell0_arrivals :
    iter 158 958546 = 1 ∧ iter 158 8626913 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 958546 ↔ P 8626913 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 28, value 51239. -/
theorem cell0_meet : iter 28 958546 = iter 28 8626913 := by
  decide +kernel
/-- Cell 1 at j = 832: u = 1 + 832*4 = 3329, B = 1917586, arrivals 140/83. -/
theorem cell1_arrivals :
    iter 140 1917586 = 1 ∧ iter 83 17258273 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1917586 ↔ P 17258273 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 1917586 ≠ iter k 17258273 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 832: u = 7 + 832*8 = 6663, B = 3837970, arrivals 68/152. -/
theorem cell2_arrivals :
    iter 68 3837970 = 1 ∧ iter 152 34541729 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3837970 ↔ P 34541729 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 151, value 2. -/
theorem cell2_meet : iter 151 3837970 = iter 151 34541729 := by
  decide +kernel
/-- Cell 3 at j = 832: u = 11 + 832*16 = 13323, B = 7674130, arrivals 142/115. -/
theorem cell3_arrivals :
    iter 142 7674130 = 1 ∧ iter 115 69067169 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7674130 ↔ P 69067169 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 7674130 ≠ iter k 69067169 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 832: u = 19 + 832*32 = 26643, B = 15346450, arrivals 89/162. -/
theorem cell4_arrivals :
    iter 89 15346450 = 1 ∧ iter 162 138118049 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15346450 ↔ P 138118049 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 15346450 ≠ iter k 138118049 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 832: u = 3 + 832*64 = 53251, B = 30672658, arrivals 87/87. -/
theorem cell5_arrivals :
    iter 87 30672658 = 1 ∧ iter 87 276053921 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30672658 ↔ P 276053921 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 19, value 3454571. -/
theorem cell5_meet : iter 19 30672658 = iter 19 276053921 := by
  decide +kernel
/-- Cell 6 at j = 832: u = 99 + 832*128 = 106595, B = 61398802, arrivals 183/140. -/
theorem cell6_arrivals :
    iter 183 61398802 = 1 ∧ iter 140 552589217 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 61398802 ↔ P 552589217 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 61398802 ≠ iter k 552589217 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 832: u = 35 + 832*256 = 213027, B = 122703634, arrivals 81/81. -/
theorem cell7_arrivals :
    iter 81 122703634 = 1 ∧ iter 81 1104332705 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 122703634 ↔ P 1104332705 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 12284219. -/
theorem cell7_meet : iter 16 122703634 = iter 16 1104332705 := by
  decide +kernel
/-- Cell 8 at j = 832: u = 419 + 832*512 = 426403, B = 245608210, arrivals 147/147. -/
theorem cell8_arrivals :
    iter 147 245608210 = 1 ∧ iter 147 2210473889 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 245608210 ↔ P 2210473889 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 18441416. -/
theorem cell8_meet : iter 18 245608210 = iter 18 2210473889 := by
  decide +kernel
/-- Cell 9 at j = 832: u = 675 + 832*1024 = 852643, B = 491122450, arrivals 83/194. -/
theorem cell9_arrivals :
    iter 83 491122450 = 1 ∧ iter 194 4420102049 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 491122450 ↔ P 4420102049 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 491122450 ≠ iter k 4420102049 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 832: u = 163 + 832*2048 = 1704099, B = 981561106, arrivals 122/176. -/
theorem cell10_arrivals :
    iter 122 981561106 = 1 ∧ iter 176 8834049953 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 981561106 ↔ P 8834049953 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 175, value 2. -/
theorem cell10_meet : iter 175 981561106 = iter 175 8834049953 := by
  decide +kernel
/-- Cell 11 at j = 832: u = 1187 + 832*4096 = 3409059, B = 1963618066, arrivals 93/169. -/
theorem cell11_arrivals :
    iter 93 1963618066 = 1 ∧ iter 169 17672562593 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1963618066 ↔ P 17672562593 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 168, value 2. -/
theorem cell11_meet : iter 168 1963618066 = iter 168 17672562593 := by
  decide +kernel
/-- Cell 12 at j = 832: u = 7331 + 832*8192 = 6823075, B = 3930091282, arrivals 162/189. -/
theorem cell12_arrivals :
    iter 162 3930091282 = 1 ∧ iter 189 35370821537 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3930091282 ↔ P 35370821537 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 3930091282 ≠ iter k 35370821537 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 832: u = 3235 + 832*16384 = 13634723, B = 7853600530, arrivals 152/147. -/
theorem cell13_arrivals :
    iter 152 7853600530 = 1 ∧ iter 147 70682404769 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7853600530 ↔ P 70682404769 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 7853600530 ≠ iter k 70682404769 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 832: u = 11427 + 832*32768 = 27274403, B = 15710056210, arrivals 172/172. -/
theorem cell14_arrivals :
    iter 172 15710056210 = 1 ∧ iter 172 141390505889 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15710056210 ↔ P 141390505889 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 106, value 47. -/
theorem cell14_meet : iter 106 15710056210 = iter 106 141390505889 := by
  decide +kernel
/-- Cell 16 at j = 832: u = 27811 + 832*131072 = 109079715, B = 62829915922, arrivals 182/150. -/
theorem cell16_arrivals :
    iter 182 62829915922 = 1 ∧ iter 150 565469243297 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 62829915922 ↔ P 565469243297 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 181, value 2. -/
theorem cell16_meet : iter 181 62829915922 = iter 181 565469243297 := by
  decide +kernel
/-- Cell 17 at j = 832: u = 224419 + 832*262144 = 218328227, B = 125757058834, arrivals 194/194. -/
theorem cell17_arrivals :
    iter 194 125757058834 = 1 ∧ iter 194 1131813529505 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 125757058834 ↔ P 1131813529505 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 51, value 5257649. -/
theorem cell17_meet : iter 51 125757058834 = iter 51 1131813529505 := by
  decide +kernel
/-- Cell 18 at j = 832: u = 93347 + 832*524288 = 436300963, B = 251309354770, arrivals 176/203. -/
theorem cell18_arrivals :
    iter 176 251309354770 = 1 ∧ iter 203 2261784192929 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 251309354770 ↔ P 2261784192929 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 251309354770 ≠ iter k 2261784192929 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 832: u = 409824419 + 832*452984832 = 377293204643, B = 217320885874450, arrivals 200/192. -/
theorem cell28_arrivals :
    iter 200 217320885874450 = 1 ∧ iter 192 1955887972870049 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 217320885874450 ↔ P 1955887972870049 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 199, value 2. -/
theorem cell28_meet : iter 199 217320885874450 = iter 199 1955887972870049 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 832: [1, 3, 4, 6, 9, 12, 13, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1917586 ≠ iter k 17258273 ∧
    iter k 7674130 ≠ iter k 69067169 ∧
    iter k 15346450 ≠ iter k 138118049 ∧
    iter k 61398802 ≠ iter k 552589217 ∧
    iter k 491122450 ≠ iter k 4420102049 ∧
    iter k 3930091282 ≠ iter k 35370821537 ∧
    iter k 7853600530 ≠ iter k 70682404769 ∧
    iter k 251309354770 ≠ iter k 2261784192929 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell4_never_meet k, cell6_never_meet k, cell9_never_meet k, cell12_never_meet k, cell13_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ832
