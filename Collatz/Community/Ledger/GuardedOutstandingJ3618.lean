set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3618.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3618, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3618 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3618.  For the 3 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3618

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










/-- Cell 0 at j = 3618: u = 0 + 3618*2 = 7236, B = 4168018, arrivals 76/122. -/
theorem cell0_arrivals :
    iter 76 4168018 = 1 ∧ iter 122 37512161 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4168018 ↔ P 37512161 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 121, value 2. -/
theorem cell0_meet : iter 121 4168018 = iter 121 37512161 := by
  decide +kernel
/-- Cell 1 at j = 3618: u = 1 + 3618*4 = 14473, B = 8336530, arrivals 77/77. -/
theorem cell1_arrivals :
    iter 77 8336530 = 1 ∧ iter 77 75028769 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8336530 ↔ P 75028769 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 54, value 3530. -/
theorem cell1_meet : iter 54 8336530 = iter 54 75028769 := by
  decide +kernel
/-- Cell 2 at j = 3618: u = 7 + 3618*8 = 28951, B = 16675858, arrivals 140/140. -/
theorem cell2_arrivals :
    iter 140 16675858 = 1 ∧ iter 140 150082721 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16675858 ↔ P 150082721 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 85, value 3827. -/
theorem cell2_meet : iter 85 16675858 = iter 85 150082721 := by
  decide +kernel
/-- Cell 3 at j = 3618: u = 11 + 3618*16 = 57899, B = 33349906, arrivals 79/79. -/
theorem cell3_arrivals :
    iter 79 33349906 = 1 ∧ iter 79 300149153 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33349906 ↔ P 300149153 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 20, value 5634152. -/
theorem cell3_meet : iter 20 33349906 = iter 20 300149153 := by
  decide +kernel
/-- Cell 4 at j = 3618: u = 19 + 3618*32 = 115795, B = 66698002, arrivals 58/180. -/
theorem cell4_arrivals :
    iter 58 66698002 = 1 ∧ iter 180 600282017 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 66698002 ↔ P 600282017 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 179, value 2. -/
theorem cell4_meet : iter 179 66698002 = iter 179 600282017 := by
  decide +kernel
/-- Cell 5 at j = 3618: u = 3 + 3618*64 = 231555, B = 133375762, arrivals 219/81. -/
theorem cell5_arrivals :
    iter 219 133375762 = 1 ∧ iter 81 1200381857 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 133375762 ↔ P 1200381857 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 218, value 2. -/
theorem cell5_meet : iter 218 133375762 = iter 218 1200381857 := by
  decide +kernel
/-- Cell 6 at j = 3618: u = 99 + 3618*128 = 463203, B = 266805010, arrivals 128/182. -/
theorem cell6_arrivals :
    iter 128 266805010 = 1 ∧ iter 182 2401245089 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 266805010 ↔ P 2401245089 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 181, value 2. -/
theorem cell6_meet : iter 181 266805010 = iter 181 2401245089 := by
  decide +kernel
/-- Cell 7 at j = 3618: u = 35 + 3618*256 = 926243, B = 533516050, arrivals 156/156. -/
theorem cell7_arrivals :
    iter 156 533516050 = 1 ∧ iter 156 4801644449 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 533516050 ↔ P 4801644449 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 61, value 47639. -/
theorem cell7_meet : iter 61 533516050 = iter 61 4801644449 := by
  decide +kernel
/-- Cell 8 at j = 3618: u = 419 + 3618*512 = 1852835, B = 1067233042, arrivals 114/168. -/
theorem cell8_arrivals :
    iter 114 1067233042 = 1 ∧ iter 168 9605097377 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1067233042 ↔ P 9605097377 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 167, value 2. -/
theorem cell8_meet : iter 167 1067233042 = iter 167 9605097377 := by
  decide +kernel
/-- Cell 9 at j = 3618: u = 675 + 3618*1024 = 3705507, B = 2134372114, arrivals 131/131. -/
theorem cell9_arrivals :
    iter 131 2134372114 = 1 ∧ iter 131 19209349025 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2134372114 ↔ P 19209349025 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 28, value 38030132. -/
theorem cell9_meet : iter 28 2134372114 = iter 28 19209349025 := by
  decide +kernel
/-- Cell 10 at j = 3618: u = 163 + 3618*2048 = 7409827, B = 4268060434, arrivals 86/216. -/
theorem cell10_arrivals :
    iter 86 4268060434 = 1 ∧ iter 216 38412543905 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4268060434 ↔ P 38412543905 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 215, value 2. -/
theorem cell10_meet : iter 215 4268060434 = iter 215 38412543905 := by
  decide +kernel
/-- Cell 11 at j = 3618: u = 1187 + 3618*4096 = 14820515, B = 8536616722, arrivals 141/214. -/
theorem cell11_arrivals :
    iter 141 8536616722 = 1 ∧ iter 214 76829550497 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8536616722 ↔ P 76829550497 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 8536616722 ≠ iter k 76829550497 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3618: u = 7331 + 3618*8192 = 29645987, B = 17076088594, arrivals 134/215. -/
theorem cell12_arrivals :
    iter 134 17076088594 = 1 ∧ iter 215 153684797345 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17076088594 ↔ P 153684797345 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 17076088594 ≠ iter k 153684797345 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3618: u = 3235 + 3618*16384 = 59280547, B = 34145595154, arrivals 105/227. -/
theorem cell13_arrivals :
    iter 105 34145595154 = 1 ∧ iter 227 307310356385 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34145595154 ↔ P 307310356385 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 226, value 2. -/
theorem cell13_meet : iter 226 34145595154 = iter 226 307310356385 := by
  decide +kernel
/-- Cell 14 at j = 3618: u = 11427 + 3618*32768 = 118566051, B = 68294045458, arrivals 217/163. -/
theorem cell14_arrivals :
    iter 217 68294045458 = 1 ∧ iter 163 614646409121 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 68294045458 ↔ P 614646409121 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 216, value 2. -/
theorem cell14_meet : iter 216 68294045458 = iter 216 614646409121 := by
  decide +kernel
/-- Cell 16 at j = 3618: u = 27811 + 3618*131072 = 474246307, B = 273165872914, arrivals 138/138. -/
theorem cell16_arrivals :
    iter 138 273165872914 = 1 ∧ iter 138 2458492856225 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 273165872914 ↔ P 2458492856225 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 64, value 9146726. -/
theorem cell16_meet : iter 64 273165872914 = iter 64 2458492856225 := by
  decide +kernel
/-- Cell 17 at j = 3618: u = 224419 + 3618*262144 = 948661411, B = 546428972818, arrivals 139/155. -/
theorem cell17_arrivals :
    iter 139 546428972818 = 1 ∧ iter 155 4917860755361 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 546428972818 ↔ P 4917860755361 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 154, value 2. -/
theorem cell17_meet : iter 154 546428972818 = iter 154 4917860755361 := by
  decide +kernel
/-- Cell 18 at j = 3618: u = 93347 + 3618*524288 = 1896967331, B = 1092653182738, arrivals 251/213. -/
theorem cell18_arrivals :
    iter 251 1092653182738 = 1 ∧ iter 213 9833878644641 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1092653182738 ↔ P 9833878644641 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 250, value 2. -/
theorem cell18_meet : iter 250 1092653182738 = iter 250 9833878644641 := by
  decide +kernel
/-- Cell 28 at j = 3618: u = 409824419 + 3618*452984832 = 1639308946595, B = 944241953238802, arrivals 180/245. -/
theorem cell28_arrivals :
    iter 180 944241953238802 = 1 ∧ iter 245 8498177579149217 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 944241953238802 ↔ P 8498177579149217 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 944241953238802 ≠ iter k 8498177579149217 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 3 opposite-parity cells at j = 3618: [11, 12, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 8536616722 ≠ iter k 76829550497 ∧
    iter k 17076088594 ≠ iter k 153684797345 ∧
    iter k 944241953238802 ≠ iter k 8498177579149217 :=
  ⟨cell11_never_meet k, cell12_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3618
