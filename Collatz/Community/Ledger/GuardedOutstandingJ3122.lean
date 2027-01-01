set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3122.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3122, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3122 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3122.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3122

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










/-- Cell 0 at j = 3122: u = 0 + 3122*2 = 6244, B = 3596626, arrivals 79/125. -/
theorem cell0_arrivals :
    iter 79 3596626 = 1 ∧ iter 125 32369633 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3596626 ↔ P 32369633 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 124, value 2. -/
theorem cell0_meet : iter 124 3596626 = iter 124 32369633 := by
  decide +kernel
/-- Cell 1 at j = 3122: u = 1 + 3122*4 = 12489, B = 7193746, arrivals 80/126. -/
theorem cell1_arrivals :
    iter 80 7193746 = 1 ∧ iter 126 64743713 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7193746 ↔ P 64743713 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 125, value 2. -/
theorem cell1_meet : iter 125 7193746 = iter 125 64743713 := by
  decide +kernel
/-- Cell 2 at j = 3122: u = 7 + 3122*8 = 24983, B = 14390290, arrivals 65/146. -/
theorem cell2_arrivals :
    iter 65 14390290 = 1 ∧ iter 146 129512609 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14390290 ↔ P 129512609 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 14390290 ≠ iter k 129512609 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3122: u = 11 + 3122*16 = 49963, B = 28778770, arrivals 147/155. -/
theorem cell3_arrivals :
    iter 147 28778770 = 1 ∧ iter 155 259008929 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28778770 ↔ P 259008929 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 154, value 2. -/
theorem cell3_meet : iter 154 28778770 = iter 154 259008929 := by
  decide +kernel
/-- Cell 4 at j = 3122: u = 19 + 3122*32 = 99923, B = 57555730, arrivals 91/148. -/
theorem cell4_arrivals :
    iter 91 57555730 = 1 ∧ iter 148 518001569 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 57555730 ↔ P 518001569 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 57555730 ≠ iter k 518001569 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3122: u = 3 + 3122*64 = 199811, B = 115091218, arrivals 149/100. -/
theorem cell5_arrivals :
    iter 149 115091218 = 1 ∧ iter 100 1035820961 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 115091218 ↔ P 1035820961 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 115091218 ≠ iter k 1035820961 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3122: u = 99 + 3122*128 = 399715, B = 230235922, arrivals 169/169. -/
theorem cell6_arrivals :
    iter 169 230235922 = 1 ∧ iter 169 2072123297 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 230235922 ↔ P 2072123297 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 32, value 62304167. -/
theorem cell6_meet : iter 32 230235922 = iter 32 2072123297 := by
  decide +kernel
/-- Cell 7 at j = 3122: u = 35 + 3122*256 = 799267, B = 460377874, arrivals 170/102. -/
theorem cell7_arrivals :
    iter 170 460377874 = 1 ∧ iter 102 4143400865 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 460377874 ↔ P 4143400865 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 169, value 2. -/
theorem cell7_meet : iter 169 460377874 = iter 169 4143400865 := by
  decide +kernel
/-- Cell 8 at j = 3122: u = 419 + 3122*512 = 1598883, B = 920956690, arrivals 141/141. -/
theorem cell8_arrivals :
    iter 141 920956690 = 1 ∧ iter 141 8288610209 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 920956690 ↔ P 8288610209 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 155586926. -/
theorem cell8_meet : iter 20 920956690 = iter 20 8288610209 := by
  decide +kernel
/-- Cell 9 at j = 3122: u = 675 + 3122*1024 = 3197603, B = 1841819410, arrivals 88/161. -/
theorem cell9_arrivals :
    iter 88 1841819410 = 1 ∧ iter 161 16576374689 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1841819410 ↔ P 16576374689 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1841819410 ≠ iter k 16576374689 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3122: u = 163 + 3122*2048 = 6394019, B = 3682955026, arrivals 105/116. -/
theorem cell10_arrivals :
    iter 105 3682955026 = 1 ∧ iter 116 33146595233 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3682955026 ↔ P 33146595233 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3682955026 ≠ iter k 33146595233 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3122: u = 1187 + 3122*4096 = 12788899, B = 7366405906, arrivals 90/90. -/
theorem cell11_arrivals :
    iter 90 7366405906 = 1 ∧ iter 90 66297653153 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7366405906 ↔ P 66297653153 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 51, value 923924. -/
theorem cell11_meet : iter 51 7366405906 = iter 51 66297653153 := by
  decide +kernel
/-- Cell 12 at j = 3122: u = 7331 + 3122*8192 = 25582755, B = 14735666962, arrivals 99/145. -/
theorem cell12_arrivals :
    iter 99 14735666962 = 1 ∧ iter 145 132621002657 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14735666962 ↔ P 132621002657 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 144, value 2. -/
theorem cell12_meet : iter 144 14735666962 = iter 144 132621002657 := by
  decide +kernel
/-- Cell 13 at j = 3122: u = 3235 + 3122*16384 = 51154083, B = 29464751890, arrivals 160/184. -/
theorem cell13_arrivals :
    iter 160 29464751890 = 1 ∧ iter 184 265182767009 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29464751890 ↔ P 265182767009 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 183, value 2. -/
theorem cell13_meet : iter 183 29464751890 = iter 183 265182767009 := by
  decide +kernel
/-- Cell 14 at j = 3122: u = 11427 + 3122*32768 = 102313123, B = 58932358930, arrivals 177/177. -/
theorem cell14_arrivals :
    iter 177 58932358930 = 1 ∧ iter 177 530391230369 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 58932358930 ↔ P 530391230369 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 120, value 1883. -/
theorem cell14_meet : iter 120 58932358930 = iter 120 530391230369 := by
  decide +kernel
/-- Cell 16 at j = 3122: u = 27811 + 3122*131072 = 409234595, B = 235719126802, arrivals 179/163. -/
theorem cell16_arrivals :
    iter 179 235719126802 = 1 ∧ iter 163 2121472141217 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 235719126802 ↔ P 2121472141217 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 178, value 2. -/
theorem cell16_meet : iter 178 235719126802 = iter 178 2121472141217 := by
  decide +kernel
/-- Cell 17 at j = 3122: u = 224419 + 3122*262144 = 818637987, B = 471535480594, arrivals 180/150. -/
theorem cell17_arrivals :
    iter 180 471535480594 = 1 ∧ iter 150 4243819325345 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 471535480594 ↔ P 4243819325345 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 179, value 2. -/
theorem cell17_meet : iter 179 471535480594 = iter 179 4243819325345 := by
  decide +kernel
/-- Cell 18 at j = 3122: u = 93347 + 3122*524288 = 1636920483, B = 942866198290, arrivals 189/165. -/
theorem cell18_arrivals :
    iter 189 942866198290 = 1 ∧ iter 165 8485795784609 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 942866198290 ↔ P 8485795784609 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 188, value 2. -/
theorem cell18_meet : iter 188 942866198290 = iter 188 8485795784609 := by
  decide +kernel
/-- Cell 28 at j = 3122: u = 409824419 + 3122*452984832 = 1414628469923, B = 814825998675730, arrivals 254/221. -/
theorem cell28_arrivals :
    iter 254 814825998675730 = 1 ∧ iter 221 7333433988081569 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 814825998675730 ↔ P 7333433988081569 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 814825998675730 ≠ iter k 7333433988081569 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 6 opposite-parity cells at j = 3122: [2, 4, 5, 9, 10, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 14390290 ≠ iter k 129512609 ∧
    iter k 57555730 ≠ iter k 518001569 ∧
    iter k 115091218 ≠ iter k 1035820961 ∧
    iter k 1841819410 ≠ iter k 16576374689 ∧
    iter k 3682955026 ≠ iter k 33146595233 ∧
    iter k 814825998675730 ≠ iter k 7333433988081569 :=
  ⟨cell2_never_meet k, cell4_never_meet k, cell5_never_meet k, cell9_never_meet k, cell10_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3122
