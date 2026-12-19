set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 518.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 518, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 518 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 518.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ518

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










/-- Cell 0 at j = 518: u = 0 + 518*2 = 1036, B = 596818, arrivals 67/124. -/
theorem cell0_arrivals :
    iter 67 596818 = 1 ∧ iter 124 5371361 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 596818 ↔ P 5371361 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 596818 ≠ iter k 5371361 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 518: u = 1 + 518*4 = 2073, B = 1194130, arrivals 68/95. -/
theorem cell1_arrivals :
    iter 68 1194130 = 1 ∧ iter 95 10747169 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1194130 ↔ P 10747169 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 1194130 ≠ iter k 10747169 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 518: u = 7 + 518*8 = 4151, B = 2391058, arrivals 96/126. -/
theorem cell2_arrivals :
    iter 96 2391058 = 1 ∧ iter 126 21519521 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2391058 ↔ P 21519521 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 125, value 2. -/
theorem cell2_meet : iter 125 2391058 = iter 125 21519521 := by
  decide +kernel
/-- Cell 3 at j = 518: u = 11 + 518*16 = 8299, B = 4780306, arrivals 173/154. -/
theorem cell3_arrivals :
    iter 173 4780306 = 1 ∧ iter 154 43022753 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4780306 ↔ P 43022753 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 4780306 ≠ iter k 43022753 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 518: u = 19 + 518*32 = 16595, B = 9558802, arrivals 71/155. -/
theorem cell4_arrivals :
    iter 71 9558802 = 1 ∧ iter 155 86029217 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9558802 ↔ P 86029217 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 154, value 2. -/
theorem cell4_meet : iter 154 9558802 = iter 154 86029217 := by
  decide +kernel
/-- Cell 5 at j = 518: u = 3 + 518*64 = 33155, B = 19097362, arrivals 72/102. -/
theorem cell5_arrivals :
    iter 72 19097362 = 1 ∧ iter 102 171876257 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19097362 ↔ P 171876257 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 101, value 2. -/
theorem cell5_meet : iter 101 19097362 = iter 101 171876257 := by
  decide +kernel
/-- Cell 6 at j = 518: u = 99 + 518*128 = 66403, B = 38248210, arrivals 130/157. -/
theorem cell6_arrivals :
    iter 130 38248210 = 1 ∧ iter 157 344233889 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38248210 ↔ P 344233889 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 38248210 ≠ iter k 344233889 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 518: u = 35 + 518*256 = 132643, B = 76402450, arrivals 177/131. -/
theorem cell7_arrivals :
    iter 177 76402450 = 1 ∧ iter 131 687622049 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 76402450 ↔ P 687622049 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 176, value 2. -/
theorem cell7_meet : iter 176 76402450 = iter 176 687622049 := by
  decide +kernel
/-- Cell 8 at j = 518: u = 419 + 518*512 = 265635, B = 153005842, arrivals 159/75. -/
theorem cell8_arrivals :
    iter 159 153005842 = 1 ∧ iter 75 1377052577 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 153005842 ↔ P 1377052577 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 158, value 2. -/
theorem cell8_meet : iter 158 153005842 = iter 158 1377052577 := by
  decide +kernel
/-- Cell 9 at j = 518: u = 675 + 518*1024 = 531107, B = 305917714, arrivals 133/141. -/
theorem cell9_arrivals :
    iter 133 305917714 = 1 ∧ iter 141 2753259425 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 305917714 ↔ P 2753259425 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 140, value 2. -/
theorem cell9_meet : iter 140 305917714 = iter 140 2753259425 := by
  decide +kernel
/-- Cell 10 at j = 518: u = 163 + 518*2048 = 1061027, B = 611151634, arrivals 134/161. -/
theorem cell10_arrivals :
    iter 134 611151634 = 1 ∧ iter 161 5500364705 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 611151634 ↔ P 5500364705 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 611151634 ≠ iter k 5500364705 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 518: u = 1187 + 518*4096 = 2122915, B = 1222799122, arrivals 143/143. -/
theorem cell11_arrivals :
    iter 143 1222799122 = 1 ∧ iter 143 11005192097 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1222799122 ↔ P 11005192097 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 44, value 6543713. -/
theorem cell11_meet : iter 44 1222799122 = iter 44 11005192097 := by
  decide +kernel
/-- Cell 12 at j = 518: u = 7331 + 518*8192 = 4250787, B = 2448453394, arrivals 106/182. -/
theorem cell12_arrivals :
    iter 106 2448453394 = 1 ∧ iter 182 22036080545 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2448453394 ↔ P 22036080545 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 181, value 2. -/
theorem cell12_meet : iter 181 2448453394 = iter 181 22036080545 := by
  decide +kernel
/-- Cell 13 at j = 518: u = 3235 + 518*16384 = 8490147, B = 4890324754, arrivals 183/194. -/
theorem cell13_arrivals :
    iter 183 4890324754 = 1 ∧ iter 194 44012922785 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4890324754 ↔ P 44012922785 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 4890324754 ≠ iter k 44012922785 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 518: u = 11427 + 518*32768 = 16985251, B = 9783504658, arrivals 84/146. -/
theorem cell14_arrivals :
    iter 84 9783504658 = 1 ∧ iter 146 88051541921 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9783504658 ↔ P 88051541921 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 145, value 2. -/
theorem cell14_meet : iter 145 9783504658 = iter 145 88051541921 := by
  decide +kernel
/-- Cell 16 at j = 518: u = 27811 + 518*131072 = 67923107, B = 39123709714, arrivals 270/270. -/
theorem cell16_arrivals :
    iter 270 39123709714 = 1 ∧ iter 270 352113387425 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39123709714 ↔ P 352113387425 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 40, value 13785509. -/
theorem cell16_meet : iter 40 39123709714 = iter 40 352113387425 := by
  decide +kernel
/-- Cell 17 at j = 518: u = 224419 + 518*262144 = 136015011, B = 78344646418, arrivals 163/163. -/
theorem cell17_arrivals :
    iter 163 78344646418 = 1 ∧ iter 163 705101817761 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 78344646418 ↔ P 705101817761 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 65, value 11804879. -/
theorem cell17_meet : iter 65 78344646418 = iter 65 705101817761 := by
  decide +kernel
/-- Cell 18 at j = 518: u = 93347 + 518*524288 = 271674531, B = 156484529938, arrivals 123/150. -/
theorem cell18_arrivals :
    iter 123 156484529938 = 1 ∧ iter 150 1408360769441 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 156484529938 ↔ P 1408360769441 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 156484529938 ≠ iter k 1408360769441 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 518: u = 409824419 + 518*452984832 = 235055967395, B = 135392237219602, arrivals 174/258. -/
theorem cell28_arrivals :
    iter 174 135392237219602 = 1 ∧ iter 258 1218530134976417 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 135392237219602 ↔ P 1218530134976417 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 257, value 2. -/
theorem cell28_meet : iter 257 135392237219602 = iter 257 1218530134976417 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 518: [0, 1, 3, 6, 10, 13, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 596818 ≠ iter k 5371361 ∧
    iter k 1194130 ≠ iter k 10747169 ∧
    iter k 4780306 ≠ iter k 43022753 ∧
    iter k 38248210 ≠ iter k 344233889 ∧
    iter k 611151634 ≠ iter k 5500364705 ∧
    iter k 4890324754 ≠ iter k 44012922785 ∧
    iter k 156484529938 ≠ iter k 1408360769441 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell3_never_meet k, cell6_never_meet k, cell10_never_meet k, cell13_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ518
