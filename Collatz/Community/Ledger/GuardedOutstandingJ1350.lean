set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1350.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1350, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1350 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1350.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1350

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










/-- Cell 0 at j = 1350: u = 0 + 1350*2 = 2700, B = 1555282, arrivals 81/184. -/
theorem cell0_arrivals :
    iter 81 1555282 = 1 ∧ iter 184 13997537 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1555282 ↔ P 13997537 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1555282 ≠ iter k 13997537 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1350: u = 1 + 1350*4 = 5401, B = 3111058, arrivals 104/104. -/
theorem cell1_arrivals :
    iter 104 3111058 = 1 ∧ iter 104 27999521 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3111058 ↔ P 27999521 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 19, value 350390. -/
theorem cell1_meet : iter 19 3111058 = iter 19 27999521 := by
  decide +kernel
/-- Cell 2 at j = 1350: u = 7 + 1350*8 = 10807, B = 6224914, arrivals 91/175. -/
theorem cell2_arrivals :
    iter 91 6224914 = 1 ∧ iter 175 56024225 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6224914 ↔ P 56024225 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 174, value 2. -/
theorem cell2_meet : iter 174 6224914 = iter 174 56024225 := by
  decide +kernel
/-- Cell 3 at j = 1350: u = 11 + 1350*16 = 21611, B = 12448018, arrivals 176/92. -/
theorem cell3_arrivals :
    iter 176 12448018 = 1 ∧ iter 92 112032161 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12448018 ↔ P 112032161 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 175, value 2. -/
theorem cell3_meet : iter 175 12448018 = iter 175 112032161 := by
  decide +kernel
/-- Cell 4 at j = 1350: u = 19 + 1350*32 = 43219, B = 24894226, arrivals 93/177. -/
theorem cell4_arrivals :
    iter 93 24894226 = 1 ∧ iter 177 224048033 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24894226 ↔ P 224048033 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 176, value 2. -/
theorem cell4_meet : iter 176 24894226 = iter 176 224048033 := by
  decide +kernel
/-- Cell 5 at j = 1350: u = 3 + 1350*64 = 86403, B = 49768210, arrivals 140/140. -/
theorem cell5_arrivals :
    iter 140 49768210 = 1 ∧ iter 140 447913889 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 49768210 ↔ P 447913889 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 28, value 23942729. -/
theorem cell5_meet : iter 28 49768210 = iter 28 447913889 := by
  decide +kernel
/-- Cell 6 at j = 1350: u = 99 + 1350*128 = 172899, B = 99589906, arrivals 179/171. -/
theorem cell6_arrivals :
    iter 179 99589906 = 1 ∧ iter 171 896309153 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 99589906 ↔ P 896309153 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 178, value 2. -/
theorem cell6_meet : iter 178 99589906 = iter 178 896309153 := by
  decide +kernel
/-- Cell 7 at j = 1350: u = 35 + 1350*256 = 345635, B = 199085842, arrivals 134/96. -/
theorem cell7_arrivals :
    iter 134 199085842 = 1 ∧ iter 96 1791772577 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 199085842 ↔ P 1791772577 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 133, value 2. -/
theorem cell7_meet : iter 133 199085842 = iter 133 1791772577 := by
  decide +kernel
/-- Cell 8 at j = 1350: u = 419 + 1350*512 = 691619, B = 398372626, arrivals 181/111. -/
theorem cell8_arrivals :
    iter 181 398372626 = 1 ∧ iter 111 3585353633 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 398372626 ↔ P 3585353633 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 180, value 2. -/
theorem cell8_meet : iter 180 398372626 = iter 180 3585353633 := by
  decide +kernel
/-- Cell 9 at j = 1350: u = 675 + 1350*1024 = 1383075, B = 796651282, arrivals 98/182. -/
theorem cell9_arrivals :
    iter 98 796651282 = 1 ∧ iter 182 7169861537 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 796651282 ↔ P 7169861537 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 181, value 2. -/
theorem cell9_meet : iter 181 796651282 = iter 181 7169861537 := by
  decide +kernel
/-- Cell 10 at j = 1350: u = 163 + 1350*2048 = 2764963, B = 1592618770, arrivals 113/113. -/
theorem cell10_arrivals :
    iter 113 1592618770 = 1 ∧ iter 113 14333568929 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1592618770 ↔ P 14333568929 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 72, value 151859. -/
theorem cell10_meet : iter 72 1592618770 = iter 72 14333568929 := by
  decide +kernel
/-- Cell 11 at j = 1350: u = 1187 + 1350*4096 = 5530787, B = 3185733394, arrivals 146/146. -/
theorem cell11_arrivals :
    iter 146 3185733394 = 1 ∧ iter 146 28671600545 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3185733394 ↔ P 28671600545 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 50, value 2397404. -/
theorem cell11_meet : iter 50 3185733394 = iter 50 28671600545 := by
  decide +kernel
/-- Cell 12 at j = 1350: u = 7331 + 1350*8192 = 11066531, B = 6374321938, arrivals 185/158. -/
theorem cell12_arrivals :
    iter 185 6374321938 = 1 ∧ iter 158 57368897441 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6374321938 ↔ P 57368897441 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 6374321938 ≠ iter k 57368897441 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1350: u = 3235 + 1350*16384 = 22121635, B = 12742061842, arrivals 186/289. -/
theorem cell13_arrivals :
    iter 186 12742061842 = 1 ∧ iter 289 114678556577 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12742061842 ↔ P 114678556577 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 12742061842 ≠ iter k 114678556577 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1350: u = 11427 + 1350*32768 = 44248227, B = 25486978834, arrivals 133/217. -/
theorem cell14_arrivals :
    iter 133 25486978834 = 1 ∧ iter 217 229382809505 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25486978834 ↔ P 229382809505 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 216, value 2. -/
theorem cell14_meet : iter 216 25486978834 = iter 216 229382809505 := by
  decide +kernel
/-- Cell 16 at j = 1350: u = 27811 + 1350*131072 = 176975011, B = 101937606418, arrivals 119/119. -/
theorem cell16_arrivals :
    iter 119 101937606418 = 1 ∧ iter 119 917438457761 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 101937606418 ↔ P 917438457761 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 70, value 1439984. -/
theorem cell16_meet : iter 70 101937606418 = iter 70 917438457761 := by
  decide +kernel
/-- Cell 17 at j = 1350: u = 224419 + 1350*262144 = 354118819, B = 203972439826, arrivals 152/152. -/
theorem cell17_arrivals :
    iter 152 203972439826 = 1 ∧ iter 152 1835751958433 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 203972439826 ↔ P 1835751958433 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 129, value 344. -/
theorem cell17_meet : iter 129 203972439826 = iter 129 1835751958433 := by
  decide +kernel
/-- Cell 18 at j = 1350: u = 93347 + 1350*524288 = 707882147, B = 407740116754, arrivals 191/153. -/
theorem cell18_arrivals :
    iter 191 407740116754 = 1 ∧ iter 153 3669661050785 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 407740116754 ↔ P 3669661050785 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 190, value 2. -/
theorem cell18_meet : iter 190 407740116754 = iter 190 3669661050785 := by
  decide +kernel
/-- Cell 28 at j = 1350: u = 409824419 + 1350*452984832 = 611939347619, B = 352477064228626, arrivals 210/337. -/
theorem cell28_arrivals :
    iter 210 352477064228626 = 1 ∧ iter 337 3172293578057633 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 352477064228626 ↔ P 3172293578057633 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 352477064228626 ≠ iter k 3172293578057633 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 4 opposite-parity cells at j = 1350: [0, 12, 13, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1555282 ≠ iter k 13997537 ∧
    iter k 6374321938 ≠ iter k 57368897441 ∧
    iter k 12742061842 ≠ iter k 114678556577 ∧
    iter k 352477064228626 ≠ iter k 3172293578057633 :=
  ⟨cell0_never_meet k, cell12_never_meet k, cell13_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1350
