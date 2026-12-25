set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2210.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2210, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2210 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2210.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2210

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










/-- Cell 0 at j = 2210: u = 0 + 2210*2 = 4420, B = 2546002, arrivals 58/142. -/
theorem cell0_arrivals :
    iter 58 2546002 = 1 ∧ iter 142 22914017 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2546002 ↔ P 22914017 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 141, value 2. -/
theorem cell0_meet : iter 141 2546002 = iter 141 22914017 := by
  decide +kernel
/-- Cell 1 at j = 2210: u = 1 + 2210*4 = 8841, B = 5092498, arrivals 86/89. -/
theorem cell1_arrivals :
    iter 86 5092498 = 1 ∧ iter 89 45832481 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5092498 ↔ P 45832481 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 5092498 ≠ iter k 45832481 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2210: u = 7 + 2210*8 = 17687, B = 10187794, arrivals 87/117. -/
theorem cell2_arrivals :
    iter 87 10187794 = 1 ∧ iter 117 91690145 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10187794 ↔ P 91690145 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 116, value 2. -/
theorem cell2_meet : iter 116 10187794 = iter 116 91690145 := by
  decide +kernel
/-- Cell 3 at j = 2210: u = 11 + 2210*16 = 35371, B = 20373778, arrivals 164/164. -/
theorem cell3_arrivals :
    iter 164 20373778 = 1 ∧ iter 164 183364001 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20373778 ↔ P 183364001 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 65, value 3071. -/
theorem cell3_meet : iter 65 20373778 = iter 65 183364001 := by
  decide +kernel
/-- Cell 4 at j = 2210: u = 19 + 2210*32 = 70739, B = 40745746, arrivals 108/92. -/
theorem cell4_arrivals :
    iter 108 40745746 = 1 ∧ iter 92 366711713 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 40745746 ↔ P 366711713 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 107, value 2. -/
theorem cell4_meet : iter 107 40745746 = iter 107 366711713 := by
  decide +kernel
/-- Cell 5 at j = 2210: u = 3 + 2210*64 = 141443, B = 81471250, arrivals 112/112. -/
theorem cell5_arrivals :
    iter 112 81471250 = 1 ∧ iter 112 733241249 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 81471250 ↔ P 733241249 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 22, value 10322849. -/
theorem cell5_meet : iter 22 81471250 = iter 22 733241249 := by
  decide +kernel
/-- Cell 6 at j = 2210: u = 99 + 2210*128 = 282979, B = 162995986, arrivals 148/148. -/
theorem cell6_arrivals :
    iter 148 162995986 = 1 ∧ iter 148 1466963873 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 162995986 ↔ P 1466963873 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 90, value 3503. -/
theorem cell6_meet : iter 90 162995986 = iter 90 1466963873 := by
  decide +kernel
/-- Cell 7 at j = 2210: u = 35 + 2210*256 = 565795, B = 325898002, arrivals 149/92. -/
theorem cell7_arrivals :
    iter 149 325898002 = 1 ∧ iter 92 2933082017 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 325898002 ↔ P 2933082017 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 325898002 ≠ iter k 2933082017 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 2210: u = 419 + 2210*512 = 1131939, B = 651996946, arrivals 234/169. -/
theorem cell8_arrivals :
    iter 234 651996946 = 1 ∧ iter 169 5867972513 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 651996946 ↔ P 5867972513 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 651996946 ≠ iter k 5867972513 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2210: u = 675 + 2210*1024 = 2263715, B = 1303899922, arrivals 105/208. -/
theorem cell9_arrivals :
    iter 105 1303899922 = 1 ∧ iter 208 11735099297 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1303899922 ↔ P 11735099297 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1303899922 ≠ iter k 11735099297 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2210: u = 163 + 2210*2048 = 4526243, B = 2607116050, arrivals 95/190. -/
theorem cell10_arrivals :
    iter 95 2607116050 = 1 ∧ iter 190 23464044449 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2607116050 ↔ P 23464044449 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2607116050 ≠ iter k 23464044449 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2210: u = 1187 + 2210*4096 = 9053347, B = 5214727954, arrivals 153/99. -/
theorem cell11_arrivals :
    iter 153 5214727954 = 1 ∧ iter 99 46932551585 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5214727954 ↔ P 46932551585 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 152, value 2. -/
theorem cell11_meet : iter 152 5214727954 = iter 152 46932551585 := by
  decide +kernel
/-- Cell 12 at j = 2210: u = 7331 + 2210*8192 = 18111651, B = 10432311058, arrivals 238/116. -/
theorem cell12_arrivals :
    iter 238 10432311058 = 1 ∧ iter 116 93890799521 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10432311058 ↔ P 93890799521 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 237, value 2. -/
theorem cell12_meet : iter 237 10432311058 = iter 237 93890799521 := by
  decide +kernel
/-- Cell 13 at j = 2210: u = 3235 + 2210*16384 = 36211875, B = 20858040082, arrivals 182/117. -/
theorem cell13_arrivals :
    iter 182 20858040082 = 1 ∧ iter 117 187722360737 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20858040082 ↔ P 187722360737 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 20858040082 ≠ iter k 187722360737 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2210: u = 11427 + 2210*32768 = 72428707, B = 41718935314, arrivals 183/121. -/
theorem cell14_arrivals :
    iter 183 41718935314 = 1 ∧ iter 121 375470417825 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 41718935314 ↔ P 375470417825 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 182, value 2. -/
theorem cell14_meet : iter 182 41718935314 = iter 182 375470417825 := by
  decide +kernel
/-- Cell 16 at j = 2210: u = 27811 + 2210*131072 = 289696931, B = 166865432338, arrivals 261/261. -/
theorem cell16_arrivals :
    iter 261 166865432338 = 1 ∧ iter 261 1501788891041 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 166865432338 ↔ P 1501788891041 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 45, value 446483522. -/
theorem cell16_meet : iter 45 166865432338 = iter 45 1501788891041 := by
  decide +kernel
/-- Cell 17 at j = 2210: u = 224419 + 2210*262144 = 579562659, B = 333828091666, arrivals 178/300. -/
theorem cell17_arrivals :
    iter 178 333828091666 = 1 ∧ iter 300 3004452824993 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 333828091666 ↔ P 3004452824993 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 299, value 2. -/
theorem cell17_meet : iter 299 333828091666 = iter 299 3004452824993 := by
  decide +kernel
/-- Cell 18 at j = 2210: u = 93347 + 2210*524288 = 1158769827, B = 667451420434, arrivals 187/309. -/
theorem cell18_arrivals :
    iter 187 667451420434 = 1 ∧ iter 309 6007062783905 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 667451420434 ↔ P 6007062783905 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 308, value 2. -/
theorem cell18_meet : iter 308 667451420434 = iter 308 6007062783905 := by
  decide +kernel
/-- Cell 28 at j = 2210: u = 409824419 + 2210*452984832 = 1001506303139, B = 576867630608146, arrivals 192/390. -/
theorem cell28_arrivals :
    iter 192 576867630608146 = 1 ∧ iter 390 5191808675473313 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 576867630608146 ↔ P 5191808675473313 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 389, value 2. -/
theorem cell28_meet : iter 389 576867630608146 = iter 389 5191808675473313 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 2210: [1, 7, 8, 9, 10, 13]. -/
theorem never_meet_cells (k : Nat) :
    iter k 5092498 ≠ iter k 45832481 ∧
    iter k 325898002 ≠ iter k 2933082017 ∧
    iter k 651996946 ≠ iter k 5867972513 ∧
    iter k 1303899922 ≠ iter k 11735099297 ∧
    iter k 2607116050 ≠ iter k 23464044449 ∧
    iter k 20858040082 ≠ iter k 187722360737 :=
  ⟨cell1_never_meet k, cell7_never_meet k, cell8_never_meet k, cell9_never_meet k, cell10_never_meet k, cell13_never_meet k⟩

end GuardedOutstandingJ2210
