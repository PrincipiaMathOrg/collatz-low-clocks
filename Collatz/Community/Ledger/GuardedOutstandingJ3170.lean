set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3170.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3170, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3170 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3170.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3170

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










/-- Cell 0 at j = 3170: u = 0 + 3170*2 = 6340, B = 3651922, arrivals 133/95. -/
theorem cell0_arrivals :
    iter 133 3651922 = 1 ∧ iter 95 32867297 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3651922 ↔ P 32867297 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 132, value 2. -/
theorem cell0_meet : iter 132 3651922 = iter 132 32867297 := by
  decide +kernel
/-- Cell 1 at j = 3170: u = 1 + 3170*4 = 12681, B = 7304338, arrivals 134/218. -/
theorem cell1_arrivals :
    iter 134 7304338 = 1 ∧ iter 218 65739041 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7304338 ↔ P 65739041 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 217, value 2. -/
theorem cell1_meet : iter 217 7304338 = iter 217 65739041 := by
  decide +kernel
/-- Cell 2 at j = 3170: u = 7 + 3170*8 = 25367, B = 14611474, arrivals 130/154. -/
theorem cell2_arrivals :
    iter 130 14611474 = 1 ∧ iter 154 131503265 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14611474 ↔ P 131503265 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 153, value 2. -/
theorem cell2_meet : iter 153 14611474 = iter 153 131503265 := by
  decide +kernel
/-- Cell 3 at j = 3170: u = 11 + 3170*16 = 50731, B = 29221138, arrivals 131/63. -/
theorem cell3_arrivals :
    iter 131 29221138 = 1 ∧ iter 63 262990241 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29221138 ↔ P 262990241 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 130, value 2. -/
theorem cell3_meet : iter 130 29221138 = iter 130 262990241 := by
  decide +kernel
/-- Cell 4 at j = 3170: u = 19 + 3170*32 = 101459, B = 58440466, arrivals 110/132. -/
theorem cell4_arrivals :
    iter 110 58440466 = 1 ∧ iter 132 525964193 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 58440466 ↔ P 525964193 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 131, value 2. -/
theorem cell4_meet : iter 131 58440466 = iter 131 525964193 := by
  decide +kernel
/-- Cell 5 at j = 3170: u = 3 + 3170*64 = 202883, B = 116860690, arrivals 119/119. -/
theorem cell5_arrivals :
    iter 119 116860690 = 1 ∧ iter 119 1051746209 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 116860690 ↔ P 1051746209 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 26, value 8328872. -/
theorem cell5_meet : iter 26 116860690 = iter 26 1051746209 := by
  decide +kernel
/-- Cell 6 at j = 3170: u = 99 + 3170*128 = 405859, B = 233774866, arrivals 166/101. -/
theorem cell6_arrivals :
    iter 166 233774866 = 1 ∧ iter 101 2103973793 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 233774866 ↔ P 2103973793 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 233774866 ≠ iter k 2103973793 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3170: u = 35 + 3170*256 = 811555, B = 467455762, arrivals 102/159. -/
theorem cell7_arrivals :
    iter 102 467455762 = 1 ∧ iter 159 4207101857 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 467455762 ↔ P 4207101857 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 467455762 ≠ iter k 4207101857 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 3170: u = 419 + 3170*512 = 1623459, B = 935112466, arrivals 122/122. -/
theorem cell8_arrivals :
    iter 122 935112466 = 1 ∧ iter 122 8416012193 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 935112466 ↔ P 8416012193 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 98, value 236. -/
theorem cell8_meet : iter 98 935112466 = iter 98 8416012193 := by
  decide +kernel
/-- Cell 9 at j = 3170: u = 675 + 3170*1024 = 3246755, B = 1870130962, arrivals 104/123. -/
theorem cell9_arrivals :
    iter 104 1870130962 = 1 ∧ iter 123 16831178657 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1870130962 ↔ P 16831178657 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1870130962 ≠ iter k 16831178657 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3170: u = 163 + 3170*2048 = 6492323, B = 3739578130, arrivals 162/138. -/
theorem cell10_arrivals :
    iter 162 3739578130 = 1 ∧ iter 138 33656203169 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3739578130 ↔ P 33656203169 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 161, value 2. -/
theorem cell10_meet : iter 161 3739578130 = iter 161 33656203169 := by
  decide +kernel
/-- Cell 11 at j = 3170: u = 1187 + 3170*4096 = 12985507, B = 7479652114, arrivals 139/139. -/
theorem cell11_arrivals :
    iter 139 7479652114 = 1 ∧ iter 139 67316869025 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7479652114 ↔ P 67316869025 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 83, value 6854402. -/
theorem cell11_meet : iter 83 7479652114 = iter 83 67316869025 := by
  decide +kernel
/-- Cell 12 at j = 3170: u = 7331 + 3170*8192 = 25975971, B = 14962159378, arrivals 91/145. -/
theorem cell12_arrivals :
    iter 91 14962159378 = 1 ∧ iter 145 134659434401 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14962159378 ↔ P 134659434401 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 144, value 2. -/
theorem cell12_meet : iter 144 14962159378 = iter 144 134659434401 := by
  decide +kernel
/-- Cell 13 at j = 3170: u = 3235 + 3170*16384 = 51940515, B = 29917736722, arrivals 157/165. -/
theorem cell13_arrivals :
    iter 157 29917736722 = 1 ∧ iter 165 269259630497 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29917736722 ↔ P 269259630497 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 164, value 2. -/
theorem cell13_meet : iter 164 29917736722 = iter 164 269259630497 := by
  decide +kernel
/-- Cell 14 at j = 3170: u = 11427 + 3170*32768 = 103885987, B = 59838328594, arrivals 128/166. -/
theorem cell14_arrivals :
    iter 128 59838328594 = 1 ∧ iter 166 538544957345 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 59838328594 ↔ P 538544957345 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 165, value 2. -/
theorem cell14_meet : iter 165 59838328594 = iter 165 538544957345 := by
  decide +kernel
/-- Cell 16 at j = 3170: u = 27811 + 3170*131072 = 415526051, B = 239343005458, arrivals 111/160. -/
theorem cell16_arrivals :
    iter 111 239343005458 = 1 ∧ iter 160 2154087049121 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 239343005458 ↔ P 2154087049121 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 239343005458 ≠ iter k 2154087049121 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3170: u = 224419 + 3170*262144 = 831220899, B = 478783237906, arrivals 150/207. -/
theorem cell17_arrivals :
    iter 150 478783237906 = 1 ∧ iter 207 4309049141153 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 478783237906 ↔ P 4309049141153 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 478783237906 ≠ iter k 4309049141153 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3170: u = 93347 + 3170*524288 = 1662086307, B = 957361712914, arrivals 281/235. -/
theorem cell18_arrivals :
    iter 281 957361712914 = 1 ∧ iter 235 8616255416225 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 957361712914 ↔ P 8616255416225 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 280, value 2. -/
theorem cell18_meet : iter 280 957361712914 = iter 280 8616255416225 := by
  decide +kernel
/-- Cell 28 at j = 3170: u = 409824419 + 3170*452984832 = 1436371741859, B = 827350123310866, arrivals 259/267. -/
theorem cell28_arrivals :
    iter 259 827350123310866 = 1 ∧ iter 267 7446151109797793 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 827350123310866 ↔ P 7446151109797793 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 266, value 2. -/
theorem cell28_meet : iter 266 827350123310866 = iter 266 7446151109797793 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 3170: [6, 7, 9, 16, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 233774866 ≠ iter k 2103973793 ∧
    iter k 467455762 ≠ iter k 4207101857 ∧
    iter k 1870130962 ≠ iter k 16831178657 ∧
    iter k 239343005458 ≠ iter k 2154087049121 ∧
    iter k 478783237906 ≠ iter k 4309049141153 :=
  ⟨cell6_never_meet k, cell7_never_meet k, cell9_never_meet k, cell16_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ3170
