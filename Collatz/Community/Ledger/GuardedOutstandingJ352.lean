set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 352.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 352, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 352 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 352.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ352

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










/-- Cell 0 at j = 352: u = 0 + 352*2 = 704, B = 405586, arrivals 60/198. -/
theorem cell0_arrivals :
    iter 60 405586 = 1 ∧ iter 198 3650273 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 405586 ↔ P 3650273 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 197, value 2. -/
theorem cell0_meet : iter 197 405586 = iter 197 3650273 := by
  decide +kernel
/-- Cell 1 at j = 352: u = 1 + 352*4 = 1409, B = 811666, arrivals 80/134. -/
theorem cell1_arrivals :
    iter 80 811666 = 1 ∧ iter 134 7304993 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 811666 ↔ P 7304993 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 133, value 2. -/
theorem cell1_meet : iter 133 811666 = iter 133 7304993 := by
  decide +kernel
/-- Cell 2 at j = 352: u = 7 + 352*8 = 2823, B = 1626130, arrivals 70/116. -/
theorem cell2_arrivals :
    iter 70 1626130 = 1 ∧ iter 116 14635169 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1626130 ↔ P 14635169 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 115, value 2. -/
theorem cell2_meet : iter 115 1626130 = iter 115 14635169 := by
  decide +kernel
/-- Cell 3 at j = 352: u = 11 + 352*16 = 5643, B = 3250450, arrivals 174/155. -/
theorem cell3_arrivals :
    iter 174 3250450 = 1 ∧ iter 155 29254049 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3250450 ↔ P 29254049 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 3250450 ≠ iter k 29254049 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 352: u = 19 + 352*32 = 11283, B = 6499090, arrivals 102/137. -/
theorem cell4_arrivals :
    iter 102 6499090 = 1 ∧ iter 137 58491809 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6499090 ↔ P 58491809 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 6499090 ≠ iter k 58491809 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 352: u = 3 + 352*64 = 22531, B = 12977938, arrivals 119/119. -/
theorem cell5_arrivals :
    iter 119 12977938 = 1 ∧ iter 119 116801441 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12977938 ↔ P 116801441 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 20, value 2192501. -/
theorem cell5_meet : iter 20 12977938 = iter 20 116801441 := by
  decide +kernel
/-- Cell 6 at j = 352: u = 99 + 352*128 = 45155, B = 26009362, arrivals 177/147. -/
theorem cell6_arrivals :
    iter 177 26009362 = 1 ∧ iter 147 234084257 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26009362 ↔ P 234084257 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 176, value 2. -/
theorem cell6_meet : iter 176 26009362 = iter 176 234084257 := by
  decide +kernel
/-- Cell 7 at j = 352: u = 35 + 352*256 = 90147, B = 51924754, arrivals 67/67. -/
theorem cell7_arrivals :
    iter 67 51924754 = 1 ∧ iter 67 467322785 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 51924754 ↔ P 467322785 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 5198339. -/
theorem cell7_meet : iter 16 51924754 = iter 16 467322785 := by
  decide +kernel
/-- Cell 8 at j = 352: u = 419 + 352*512 = 180643, B = 104050450, arrivals 87/87. -/
theorem cell8_arrivals :
    iter 87 104050450 = 1 ∧ iter 87 936454049 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 104050450 ↔ P 936454049 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 7812596. -/
theorem cell8_meet : iter 18 104050450 = iter 18 936454049 := by
  decide +kernel
/-- Cell 9 at j = 352: u = 675 + 352*1024 = 361123, B = 208006930, arrivals 142/142. -/
theorem cell9_arrivals :
    iter 142 208006930 = 1 ∧ iter 142 1872062369 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 208006930 ↔ P 1872062369 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 53, value 19568. -/
theorem cell9_meet : iter 53 208006930 = iter 53 1872062369 := by
  decide +kernel
/-- Cell 10 at j = 352: u = 163 + 352*2048 = 721059, B = 415330066, arrivals 54/138. -/
theorem cell10_arrivals :
    iter 54 415330066 = 1 ∧ iter 138 3737970593 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 415330066 ↔ P 3737970593 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 137, value 2. -/
theorem cell10_meet : iter 137 415330066 = iter 137 3737970593 := by
  decide +kernel
/-- Cell 11 at j = 352: u = 1187 + 352*4096 = 1442979, B = 831155986, arrivals 125/155. -/
theorem cell11_arrivals :
    iter 125 831155986 = 1 ∧ iter 155 7480403873 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 831155986 ↔ P 7480403873 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 154, value 2. -/
theorem cell11_meet : iter 154 831155986 = iter 154 7480403873 := by
  decide +kernel
/-- Cell 12 at j = 352: u = 7331 + 352*8192 = 2890915, B = 1665167122, arrivals 80/229. -/
theorem cell12_arrivals :
    iter 80 1665167122 = 1 ∧ iter 229 14986504097 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1665167122 ↔ P 14986504097 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 1665167122 ≠ iter k 14986504097 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 352: u = 3235 + 352*16384 = 5770403, B = 3323752210, arrivals 165/141. -/
theorem cell13_arrivals :
    iter 165 3323752210 = 1 ∧ iter 141 29913769889 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3323752210 ↔ P 29913769889 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 164, value 2. -/
theorem cell13_meet : iter 164 3323752210 = iter 164 29913769889 := by
  decide +kernel
/-- Cell 14 at j = 352: u = 11427 + 352*32768 = 11545763, B = 6650359570, arrivals 158/93. -/
theorem cell14_arrivals :
    iter 158 6650359570 = 1 ∧ iter 93 59853236129 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6650359570 ↔ P 59853236129 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 6650359570 ≠ iter k 59853236129 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 352: u = 27811 + 352*131072 = 46165155, B = 26591129362, arrivals 168/168. -/
theorem cell16_arrivals :
    iter 168 26591129362 = 1 ∧ iter 168 239320164257 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26591129362 ↔ P 239320164257 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 102, value 47. -/
theorem cell16_meet : iter 102 26591129362 = iter 102 239320164257 := by
  decide +kernel
/-- Cell 17 at j = 352: u = 224419 + 352*262144 = 92499107, B = 53279485714, arrivals 131/234. -/
theorem cell17_arrivals :
    iter 131 53279485714 = 1 ∧ iter 234 479515371425 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 53279485714 ↔ P 479515371425 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 53279485714 ≠ iter k 479515371425 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 352: u = 93347 + 352*524288 = 184642723, B = 106354208530, arrivals 94/94. -/
theorem cell18_arrivals :
    iter 94 106354208530 = 1 ∧ iter 94 957187876769 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 106354208530 ↔ P 957187876769 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 42, value 9368660. -/
theorem cell18_meet : iter 42 106354208530 = iter 42 957187876769 := by
  decide +kernel
/-- Cell 28 at j = 352: u = 409824419 + 352*452984832 = 159860485283, B = 92079639523090, arrivals 213/332. -/
theorem cell28_arrivals :
    iter 213 92079639523090 = 1 ∧ iter 332 828716755707809 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 92079639523090 ↔ P 828716755707809 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 92079639523090 ≠ iter k 828716755707809 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 6 opposite-parity cells at j = 352: [3, 4, 12, 14, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3250450 ≠ iter k 29254049 ∧
    iter k 6499090 ≠ iter k 58491809 ∧
    iter k 1665167122 ≠ iter k 14986504097 ∧
    iter k 6650359570 ≠ iter k 59853236129 ∧
    iter k 53279485714 ≠ iter k 479515371425 ∧
    iter k 92079639523090 ≠ iter k 828716755707809 :=
  ⟨cell3_never_meet k, cell4_never_meet k, cell12_never_meet k, cell14_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ352
