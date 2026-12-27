set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1545.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1545, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1545 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1545.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1545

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










/-- Cell 0 at j = 1545: u = 0 + 1545*2 = 3090, B = 1779922, arrivals 170/170. -/
theorem cell0_arrivals :
    iter 170 1779922 = 1 ∧ iter 170 16019297 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1779922 ↔ P 16019297 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 92, value 776. -/
theorem cell0_meet : iter 92 1779922 = iter 92 16019297 := by
  decide +kernel
/-- Cell 1 at j = 1545: u = 1 + 1545*4 = 6181, B = 3560338, arrivals 106/114. -/
theorem cell1_arrivals :
    iter 106 3560338 = 1 ∧ iter 114 32043041 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3560338 ↔ P 32043041 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 113, value 2. -/
theorem cell1_meet : iter 113 3560338 = iter 113 32043041 := by
  decide +kernel
/-- Cell 2 at j = 1545: u = 7 + 1545*8 = 12367, B = 7123474, arrivals 83/145. -/
theorem cell2_arrivals :
    iter 83 7123474 = 1 ∧ iter 145 64111265 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7123474 ↔ P 64111265 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 144, value 2. -/
theorem cell2_meet : iter 144 7123474 = iter 144 64111265 := by
  decide +kernel
/-- Cell 3 at j = 1545: u = 11 + 1545*16 = 24731, B = 14245138, arrivals 116/84. -/
theorem cell3_arrivals :
    iter 116 14245138 = 1 ∧ iter 84 128206241 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14245138 ↔ P 128206241 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 115, value 2. -/
theorem cell3_meet : iter 115 14245138 = iter 115 128206241 := by
  decide +kernel
/-- Cell 4 at j = 1545: u = 19 + 1545*32 = 49459, B = 28488466, arrivals 212/101. -/
theorem cell4_arrivals :
    iter 212 28488466 = 1 ∧ iter 101 256396193 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28488466 ↔ P 256396193 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 28488466 ≠ iter k 256396193 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1545: u = 3 + 1545*64 = 98883, B = 56956690, arrivals 175/175. -/
theorem cell5_arrivals :
    iter 175 56956690 = 1 ∧ iter 175 512610209 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 56956690 ↔ P 512610209 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 20, value 9622295. -/
theorem cell5_meet : iter 20 56956690 = iter 20 512610209 := by
  decide +kernel
/-- Cell 6 at j = 1545: u = 99 + 1545*128 = 197859, B = 113966866, arrivals 157/87. -/
theorem cell6_arrivals :
    iter 157 113966866 = 1 ∧ iter 87 1025701793 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 113966866 ↔ P 1025701793 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 156, value 2. -/
theorem cell6_meet : iter 156 113966866 = iter 156 1025701793 := by
  decide +kernel
/-- Cell 7 at j = 1545: u = 35 + 1545*256 = 395555, B = 227839762, arrivals 204/204. -/
theorem cell7_arrivals :
    iter 204 227839762 = 1 ∧ iter 204 2050557857 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 227839762 ↔ P 2050557857 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 34214555. -/
theorem cell7_meet : iter 17 227839762 = iter 17 2050557857 := by
  decide +kernel
/-- Cell 8 at j = 1545: u = 419 + 1545*512 = 791459, B = 455880466, arrivals 132/132. -/
theorem cell8_arrivals :
    iter 132 455880466 = 1 ∧ iter 132 4102924193 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 455880466 ↔ P 4102924193 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 25672232. -/
theorem cell8_meet : iter 20 455880466 = iter 20 4102924193 := by
  decide +kernel
/-- Cell 9 at j = 1545: u = 675 + 1545*1024 = 1582755, B = 911666962, arrivals 144/144. -/
theorem cell9_arrivals :
    iter 144 911666962 = 1 ∧ iter 144 8205002657 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 911666962 ↔ P 8205002657 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 21, value 25669586. -/
theorem cell9_meet : iter 21 911666962 = iter 21 8205002657 := by
  decide +kernel
/-- Cell 10 at j = 1545: u = 163 + 1545*2048 = 3164323, B = 1822650130, arrivals 145/180. -/
theorem cell10_arrivals :
    iter 145 1822650130 = 1 ∧ iter 180 16403851169 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1822650130 ↔ P 16403851169 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1822650130 ≠ iter k 16403851169 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1545: u = 1187 + 1545*4096 = 6329507, B = 3645796114, arrivals 135/124. -/
theorem cell11_arrivals :
    iter 135 3645796114 = 1 ∧ iter 124 32812165025 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3645796114 ↔ P 32812165025 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 3645796114 ≠ iter k 32812165025 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1545: u = 7331 + 1545*8192 = 12663971, B = 7294447378, arrivals 93/155. -/
theorem cell12_arrivals :
    iter 93 7294447378 = 1 ∧ iter 155 65650026401 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7294447378 ↔ P 65650026401 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 154, value 2. -/
theorem cell12_meet : iter 154 7294447378 = iter 154 65650026401 := by
  decide +kernel
/-- Cell 13 at j = 1545: u = 3235 + 1545*16384 = 25316515, B = 14582312722, arrivals 126/164. -/
theorem cell13_arrivals :
    iter 126 14582312722 = 1 ∧ iter 164 131240814497 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14582312722 ↔ P 131240814497 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 163, value 2. -/
theorem cell13_meet : iter 163 14582312722 = iter 163 131240814497 := by
  decide +kernel
/-- Cell 14 at j = 1545: u = 11427 + 1545*32768 = 50637987, B = 29167480594, arrivals 146/165. -/
theorem cell14_arrivals :
    iter 146 29167480594 = 1 ∧ iter 165 262507325345 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29167480594 ↔ P 262507325345 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 29167480594 ≠ iter k 262507325345 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1545: u = 27811 + 1545*131072 = 202534051, B = 116659613458, arrivals 167/186. -/
theorem cell16_arrivals :
    iter 167 116659613458 = 1 ∧ iter 186 1049936521121 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 116659613458 ↔ P 1049936521121 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 116659613458 ≠ iter k 1049936521121 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1545: u = 224419 + 1545*262144 = 405236899, B = 233416453906, arrivals 98/160. -/
theorem cell17_arrivals :
    iter 98 233416453906 = 1 ∧ iter 160 2100748085153 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 233416453906 ↔ P 2100748085153 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 159, value 2. -/
theorem cell17_meet : iter 159 233416453906 = iter 159 2100748085153 := by
  decide +kernel
/-- Cell 18 at j = 1545: u = 93347 + 1545*524288 = 810118307, B = 466628144914, arrivals 199/99. -/
theorem cell18_arrivals :
    iter 199 466628144914 = 1 ∧ iter 99 4199653304225 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 466628144914 ↔ P 4199653304225 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 198, value 2. -/
theorem cell18_meet : iter 198 466628144914 = iter 198 4199653304225 := by
  decide +kernel
/-- Cell 28 at j = 1545: u = 409824419 + 1545*452984832 = 700271389859, B = 403356320558866, arrivals 239/212. -/
theorem cell28_arrivals :
    iter 239 403356320558866 = 1 ∧ iter 212 3630206885029793 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 403356320558866 ↔ P 3630206885029793 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 403356320558866 ≠ iter k 3630206885029793 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 6 opposite-parity cells at j = 1545: [4, 10, 11, 14, 16, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 28488466 ≠ iter k 256396193 ∧
    iter k 1822650130 ≠ iter k 16403851169 ∧
    iter k 3645796114 ≠ iter k 32812165025 ∧
    iter k 29167480594 ≠ iter k 262507325345 ∧
    iter k 116659613458 ≠ iter k 1049936521121 ∧
    iter k 403356320558866 ≠ iter k 3630206885029793 :=
  ⟨cell4_never_meet k, cell10_never_meet k, cell11_never_meet k, cell14_never_meet k, cell16_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1545
