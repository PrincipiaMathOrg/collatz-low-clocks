set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1490.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1490, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1490 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1490.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1490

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










/-- Cell 0 at j = 1490: u = 0 + 1490*2 = 2980, B = 1716562, arrivals 151/143. -/
theorem cell0_arrivals :
    iter 151 1716562 = 1 ∧ iter 143 15449057 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1716562 ↔ P 15449057 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 150, value 2. -/
theorem cell0_meet : iter 150 1716562 = iter 150 15449057 := by
  decide +kernel
/-- Cell 1 at j = 1490: u = 1 + 1490*4 = 5961, B = 3433618, arrivals 125/144. -/
theorem cell1_arrivals :
    iter 125 3433618 = 1 ∧ iter 144 30902561 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3433618 ↔ P 30902561 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 3433618 ≠ iter k 30902561 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1490: u = 7 + 1490*8 = 11927, B = 6870034, arrivals 88/61. -/
theorem cell2_arrivals :
    iter 88 6870034 = 1 ∧ iter 61 61830305 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6870034 ↔ P 61830305 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 6870034 ≠ iter k 61830305 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1490: u = 11 + 1490*16 = 23851, B = 13738258, arrivals 165/108. -/
theorem cell3_arrivals :
    iter 165 13738258 = 1 ∧ iter 108 123644321 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13738258 ↔ P 123644321 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 13738258 ≠ iter k 123644321 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1490: u = 19 + 1490*32 = 47699, B = 27474706, arrivals 109/177. -/
theorem cell4_arrivals :
    iter 109 27474706 = 1 ∧ iter 177 247272353 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27474706 ↔ P 247272353 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 176, value 2. -/
theorem cell4_meet : iter 176 27474706 = iter 176 247272353 := by
  decide +kernel
/-- Cell 5 at j = 1490: u = 3 + 1490*64 = 95363, B = 54929170, arrivals 129/129. -/
theorem cell5_arrivals :
    iter 129 54929170 = 1 ∧ iter 129 494362529 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 54929170 ↔ P 494362529 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 93, value 443. -/
theorem cell5_meet : iter 93 54929170 = iter 93 494362529 := by
  decide +kernel
/-- Cell 6 at j = 1490: u = 99 + 1490*128 = 190819, B = 109911826, arrivals 214/92. -/
theorem cell6_arrivals :
    iter 214 109911826 = 1 ∧ iter 92 989206433 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 109911826 ↔ P 989206433 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 213, value 2. -/
theorem cell6_meet : iter 213 109911826 = iter 213 989206433 := by
  decide +kernel
/-- Cell 7 at j = 1490: u = 35 + 1490*256 = 381475, B = 219729682, arrivals 142/123. -/
theorem cell7_arrivals :
    iter 142 219729682 = 1 ∧ iter 123 1977567137 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 219729682 ↔ P 1977567137 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 219729682 ≠ iter k 1977567137 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 1490: u = 419 + 1490*512 = 763299, B = 439660306, arrivals 94/94. -/
theorem cell8_arrivals :
    iter 94 439660306 = 1 ∧ iter 94 3956942753 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 439660306 ↔ P 3956942753 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 74276453. -/
theorem cell8_meet : iter 20 439660306 = iter 20 3956942753 := by
  decide +kernel
/-- Cell 9 at j = 1490: u = 675 + 1490*1024 = 1526435, B = 879226642, arrivals 163/163. -/
theorem cell9_arrivals :
    iter 163 879226642 = 1 ∧ iter 163 7913039777 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 879226642 ↔ P 7913039777 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 25, value 41776040. -/
theorem cell9_meet : iter 25 879226642 = iter 25 7913039777 := by
  decide +kernel
/-- Cell 10 at j = 1490: u = 163 + 1490*2048 = 3051683, B = 1757769490, arrivals 126/161. -/
theorem cell10_arrivals :
    iter 126 1757769490 = 1 ∧ iter 161 15819925409 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1757769490 ↔ P 15819925409 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1757769490 ≠ iter k 15819925409 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1490: u = 1187 + 1490*4096 = 6104227, B = 3516034834, arrivals 184/184. -/
theorem cell11_arrivals :
    iter 184 3516034834 = 1 ∧ iter 184 31644313505 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3516034834 ↔ P 31644313505 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 66, value 7152185. -/
theorem cell11_meet : iter 66 3516034834 = iter 66 31644313505 := by
  decide +kernel
/-- Cell 12 at j = 1490: u = 7331 + 1490*8192 = 12213411, B = 7034924818, arrivals 174/166. -/
theorem cell12_arrivals :
    iter 174 7034924818 = 1 ∧ iter 166 63314323361 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7034924818 ↔ P 63314323361 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 173, value 2. -/
theorem cell12_meet : iter 173 7034924818 = iter 173 63314323361 := by
  decide +kernel
/-- Cell 13 at j = 1490: u = 3235 + 1490*16384 = 24415395, B = 14063267602, arrivals 175/175. -/
theorem cell13_arrivals :
    iter 175 14063267602 = 1 ∧ iter 175 126569408417 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14063267602 ↔ P 126569408417 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 44, value 25086152. -/
theorem cell13_meet : iter 44 14063267602 = iter 44 126569408417 := by
  decide +kernel
/-- Cell 14 at j = 1490: u = 11427 + 1490*32768 = 48835747, B = 28129390354, arrivals 138/165. -/
theorem cell14_arrivals :
    iter 138 28129390354 = 1 ∧ iter 165 253164513185 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28129390354 ↔ P 253164513185 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 28129390354 ≠ iter k 253164513185 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1490: u = 27811 + 1490*131072 = 195325091, B = 112507252498, arrivals 132/224. -/
theorem cell16_arrivals :
    iter 132 112507252498 = 1 ∧ iter 224 1012565272481 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 112507252498 ↔ P 1012565272481 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 223, value 2. -/
theorem cell16_meet : iter 223 112507252498 = iter 223 1012565272481 := by
  decide +kernel
/-- Cell 17 at j = 1490: u = 224419 + 1490*262144 = 390818979, B = 225111731986, arrivals 179/171. -/
theorem cell17_arrivals :
    iter 179 225111731986 = 1 ∧ iter 171 2026005587873 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 225111731986 ↔ P 2026005587873 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 178, value 2. -/
theorem cell17_meet : iter 178 225111731986 = iter 178 2026005587873 := by
  decide +kernel
/-- Cell 18 at j = 1490: u = 93347 + 1490*524288 = 781282467, B = 450018701074, arrivals 153/226. -/
theorem cell18_arrivals :
    iter 153 450018701074 = 1 ∧ iter 226 4050168309665 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 450018701074 ↔ P 4050168309665 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 450018701074 ≠ iter k 4050168309665 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1490: u = 409824419 + 1490*452984832 = 675357224099, B = 389005761081106, arrivals 193/147. -/
theorem cell28_arrivals :
    iter 193 389005761081106 = 1 ∧ iter 147 3501051849729953 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 389005761081106 ↔ P 3501051849729953 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 192, value 2. -/
theorem cell28_meet : iter 192 389005761081106 = iter 192 3501051849729953 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 1490: [1, 2, 3, 7, 10, 14, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3433618 ≠ iter k 30902561 ∧
    iter k 6870034 ≠ iter k 61830305 ∧
    iter k 13738258 ≠ iter k 123644321 ∧
    iter k 219729682 ≠ iter k 1977567137 ∧
    iter k 1757769490 ≠ iter k 15819925409 ∧
    iter k 28129390354 ≠ iter k 253164513185 ∧
    iter k 450018701074 ≠ iter k 4050168309665 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell7_never_meet k, cell10_never_meet k, cell14_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1490
