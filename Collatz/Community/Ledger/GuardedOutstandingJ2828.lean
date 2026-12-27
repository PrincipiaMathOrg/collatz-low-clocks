set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2828.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2828, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2828 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2828.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2828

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










/-- Cell 0 at j = 2828: u = 0 + 2828*2 = 5656, B = 3257938, arrivals 220/71. -/
theorem cell0_arrivals :
    iter 220 3257938 = 1 ∧ iter 71 29321441 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3257938 ↔ P 29321441 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3257938 ≠ iter k 29321441 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2828: u = 1 + 2828*4 = 11313, B = 6516370, arrivals 80/148. -/
theorem cell1_arrivals :
    iter 80 6516370 = 1 ∧ iter 148 58647329 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6516370 ↔ P 58647329 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 147, value 2. -/
theorem cell1_meet : iter 147 6516370 = iter 147 58647329 := by
  decide +kernel
/-- Cell 2 at j = 2828: u = 7 + 2828*8 = 22631, B = 13035538, arrivals 146/203. -/
theorem cell2_arrivals :
    iter 146 13035538 = 1 ∧ iter 203 117319841 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13035538 ↔ P 117319841 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 13035538 ≠ iter k 117319841 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2828: u = 11 + 2828*16 = 45259, B = 26069266, arrivals 120/120. -/
theorem cell3_arrivals :
    iter 120 26069266 = 1 ∧ iter 120 234623393 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26069266 ↔ P 234623393 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 48, value 706259. -/
theorem cell3_meet : iter 48 26069266 = iter 48 234623393 := by
  decide +kernel
/-- Cell 4 at j = 2828: u = 19 + 2828*32 = 90515, B = 52136722, arrivals 83/121. -/
theorem cell4_arrivals :
    iter 83 52136722 = 1 ∧ iter 121 469230497 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 52136722 ↔ P 469230497 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 120, value 2. -/
theorem cell4_meet : iter 120 52136722 = iter 120 469230497 := by
  decide +kernel
/-- Cell 5 at j = 2828: u = 3 + 2828*64 = 180995, B = 104253202, arrivals 76/84. -/
theorem cell5_arrivals :
    iter 76 104253202 = 1 ∧ iter 84 938278817 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 104253202 ↔ P 938278817 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 83, value 2. -/
theorem cell5_meet : iter 83 104253202 = iter 83 938278817 := by
  decide +kernel
/-- Cell 6 at j = 2828: u = 99 + 2828*128 = 362083, B = 208559890, arrivals 245/245. -/
theorem cell6_arrivals :
    iter 245 208559890 = 1 ∧ iter 245 1877039009 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 208559890 ↔ P 1877039009 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 20, value 11744741. -/
theorem cell6_meet : iter 20 208559890 = iter 20 1877039009 := by
  decide +kernel
/-- Cell 7 at j = 2828: u = 35 + 2828*256 = 724003, B = 417025810, arrivals 181/181. -/
theorem cell7_arrivals :
    iter 181 417025810 = 1 ∧ iter 181 3753232289 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 417025810 ↔ P 3753232289 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 41749670. -/
theorem cell7_meet : iter 16 417025810 = iter 16 3753232289 := by
  decide +kernel
/-- Cell 8 at j = 2828: u = 419 + 2828*512 = 1448355, B = 834252562, arrivals 152/152. -/
theorem cell8_arrivals :
    iter 152 834252562 = 1 ∧ iter 152 7508273057 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 834252562 ↔ P 7508273057 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 59, value 99326. -/
theorem cell8_meet : iter 59 834252562 = iter 59 7508273057 := by
  decide +kernel
/-- Cell 9 at j = 2828: u = 675 + 2828*1024 = 2896547, B = 1668411154, arrivals 164/126. -/
theorem cell9_arrivals :
    iter 164 1668411154 = 1 ∧ iter 126 15015700385 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1668411154 ↔ P 15015700385 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 163, value 2. -/
theorem cell9_meet : iter 163 1668411154 = iter 163 15015700385 := by
  decide +kernel
/-- Cell 10 at j = 2828: u = 163 + 2828*2048 = 5791907, B = 3336138514, arrivals 165/230. -/
theorem cell10_arrivals :
    iter 165 3336138514 = 1 ∧ iter 230 30025246625 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3336138514 ↔ P 30025246625 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3336138514 ≠ iter k 30025246625 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2828: u = 1187 + 2828*4096 = 11584675, B = 6672772882, arrivals 90/177. -/
theorem cell11_arrivals :
    iter 90 6672772882 = 1 ∧ iter 177 60054955937 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6672772882 ↔ P 60054955937 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 6672772882 ≠ iter k 60054955937 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2828: u = 7331 + 2828*8192 = 23174307, B = 13348400914, arrivals 121/213. -/
theorem cell12_arrivals :
    iter 121 13348400914 = 1 ∧ iter 213 120135608225 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13348400914 ↔ P 120135608225 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 212, value 2. -/
theorem cell12_meet : iter 212 13348400914 = iter 212 120135608225 := by
  decide +kernel
/-- Cell 13 at j = 2828: u = 3235 + 2828*16384 = 46337187, B = 26690219794, arrivals 130/176. -/
theorem cell13_arrivals :
    iter 130 26690219794 = 1 ∧ iter 176 240211978145 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26690219794 ↔ P 240211978145 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 175, value 2. -/
theorem cell13_meet : iter 175 26690219794 = iter 175 240211978145 := by
  decide +kernel
/-- Cell 14 at j = 2828: u = 11427 + 2828*32768 = 92679331, B = 53383294738, arrivals 253/253. -/
theorem cell14_arrivals :
    iter 253 53383294738 = 1 ∧ iter 253 480449652641 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 53383294738 ↔ P 480449652641 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 53, value 45194906. -/
theorem cell14_meet : iter 53 53383294738 = iter 53 480449652641 := by
  decide +kernel
/-- Cell 16 at j = 2828: u = 27811 + 2828*131072 = 370699427, B = 213522870034, arrivals 255/217. -/
theorem cell16_arrivals :
    iter 255 213522870034 = 1 ∧ iter 217 1921705830305 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 213522870034 ↔ P 1921705830305 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 254, value 2. -/
theorem cell16_meet : iter 254 213522870034 = iter 254 1921705830305 := by
  decide +kernel
/-- Cell 17 at j = 2828: u = 224419 + 2828*262144 = 741567651, B = 427142967058, arrivals 161/218. -/
theorem cell17_arrivals :
    iter 161 427142967058 = 1 ∧ iter 218 3844286703521 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 427142967058 ↔ P 3844286703521 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 427142967058 ≠ iter k 3844286703521 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2828: u = 93347 + 2828*524288 = 1482779811, B = 854081171218, arrivals 284/135. -/
theorem cell18_arrivals :
    iter 284 854081171218 = 1 ∧ iter 135 7686730540961 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 854081171218 ↔ P 7686730540961 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 854081171218 ≠ iter k 7686730540961 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2828: u = 409824419 + 2828*452984832 = 1281450929315, B = 738115735285522, arrivals 189/189. -/
theorem cell28_arrivals :
    iter 189 738115735285522 = 1 ∧ iter 189 6643041617569697 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 738115735285522 ↔ P 6643041617569697 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 50, value 6857582321. -/
theorem cell28_meet : iter 50 738115735285522 = iter 50 6643041617569697 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 2828: [0, 2, 10, 11, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3257938 ≠ iter k 29321441 ∧
    iter k 13035538 ≠ iter k 117319841 ∧
    iter k 3336138514 ≠ iter k 30025246625 ∧
    iter k 6672772882 ≠ iter k 60054955937 ∧
    iter k 427142967058 ≠ iter k 3844286703521 ∧
    iter k 854081171218 ≠ iter k 7686730540961 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell10_never_meet k, cell11_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2828
