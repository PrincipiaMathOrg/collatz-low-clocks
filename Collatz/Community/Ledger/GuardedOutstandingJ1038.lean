set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1038.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1038, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1038 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1038.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1038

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










/-- Cell 0 at j = 1038: u = 0 + 1038*2 = 2076, B = 1195858, arrivals 98/133. -/
theorem cell0_arrivals :
    iter 98 1195858 = 1 ∧ iter 133 10762721 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1195858 ↔ P 10762721 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1195858 ≠ iter k 10762721 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1038: u = 1 + 1038*4 = 4153, B = 2392210, arrivals 126/69. -/
theorem cell1_arrivals :
    iter 126 2392210 = 1 ∧ iter 69 21529889 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2392210 ↔ P 21529889 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 2392210 ≠ iter k 21529889 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1038: u = 7 + 1038*8 = 8311, B = 4787218, arrivals 154/154. -/
theorem cell2_arrivals :
    iter 154 4787218 = 1 ∧ iter 154 43084961 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4787218 ↔ P 43084961 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 54, value 2027. -/
theorem cell2_meet : iter 54 4787218 = iter 54 43084961 := by
  decide +kernel
/-- Cell 3 at j = 1038: u = 11 + 1038*16 = 16619, B = 9572626, arrivals 98/174. -/
theorem cell3_arrivals :
    iter 98 9572626 = 1 ∧ iter 174 86153633 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9572626 ↔ P 86153633 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 173, value 2. -/
theorem cell3_meet : iter 173 9572626 = iter 173 86153633 := by
  decide +kernel
/-- Cell 4 at j = 1038: u = 19 + 1038*32 = 33235, B = 19143442, arrivals 129/175. -/
theorem cell4_arrivals :
    iter 129 19143442 = 1 ∧ iter 175 172290977 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19143442 ↔ P 172290977 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 174, value 2. -/
theorem cell4_meet : iter 174 19143442 = iter 174 172290977 := by
  decide +kernel
/-- Cell 5 at j = 1038: u = 3 + 1038*64 = 66435, B = 38266642, arrivals 73/138. -/
theorem cell5_arrivals :
    iter 73 38266642 = 1 ∧ iter 138 344399777 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38266642 ↔ P 344399777 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 38266642 ≠ iter k 344399777 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1038: u = 99 + 1038*128 = 132963, B = 76586770, arrivals 158/158. -/
theorem cell6_arrivals :
    iter 158 76586770 = 1 ∧ iter 158 689280929 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 76586770 ↔ P 689280929 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 43, value 273233. -/
theorem cell6_meet : iter 43 76586770 = iter 43 689280929 := by
  decide +kernel
/-- Cell 7 at j = 1038: u = 35 + 1038*256 = 265763, B = 153079570, arrivals 140/140. -/
theorem cell7_arrivals :
    iter 140 153079570 = 1 ∧ iter 140 1377716129 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 153079570 ↔ P 1377716129 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 24, value 4849004. -/
theorem cell7_meet : iter 24 153079570 = iter 24 1377716129 := by
  decide +kernel
/-- Cell 8 at j = 1038: u = 419 + 1038*512 = 531875, B = 306360082, arrivals 106/106. -/
theorem cell8_arrivals :
    iter 106 306360082 = 1 ∧ iter 106 2757240737 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 306360082 ↔ P 2757240737 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 34504427. -/
theorem cell8_meet : iter 19 306360082 = iter 19 2757240737 := by
  decide +kernel
/-- Cell 9 at j = 1038: u = 675 + 1038*1024 = 1063587, B = 612626194, arrivals 104/104. -/
theorem cell9_arrivals :
    iter 104 612626194 = 1 ∧ iter 104 5513635745 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 612626194 ↔ P 5513635745 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 39, value 3885536. -/
theorem cell9_meet : iter 39 612626194 = iter 39 5513635745 := by
  decide +kernel
/-- Cell 10 at j = 1038: u = 163 + 1038*2048 = 2125987, B = 1224568594, arrivals 157/265. -/
theorem cell10_arrivals :
    iter 157 1224568594 = 1 ∧ iter 265 11021117345 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1224568594 ↔ P 11021117345 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 264, value 2. -/
theorem cell10_meet : iter 264 1224568594 = iter 264 11021117345 := by
  decide +kernel
/-- Cell 11 at j = 1038: u = 1187 + 1038*4096 = 4252835, B = 2449633042, arrivals 182/106. -/
theorem cell11_arrivals :
    iter 182 2449633042 = 1 ∧ iter 106 22046697377 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2449633042 ↔ P 22046697377 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 181, value 2. -/
theorem cell11_meet : iter 181 2449633042 = iter 181 22046697377 := by
  decide +kernel
/-- Cell 12 at j = 1038: u = 7331 + 1038*8192 = 8510627, B = 4902121234, arrivals 164/164. -/
theorem cell12_arrivals :
    iter 164 4902121234 = 1 ∧ iter 164 44119091105 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4902121234 ↔ P 44119091105 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 89, value 290. -/
theorem cell12_meet : iter 89 4902121234 = iter 89 44119091105 := by
  decide +kernel
/-- Cell 13 at j = 1038: u = 3235 + 1038*16384 = 17009827, B = 9797660434, arrivals 249/249. -/
theorem cell13_arrivals :
    iter 249 9797660434 = 1 ∧ iter 249 88178943905 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9797660434 ↔ P 88178943905 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 84, value 1496441. -/
theorem cell13_meet : iter 84 9797660434 = iter 84 88178943905 := by
  decide +kernel
/-- Cell 14 at j = 1038: u = 11427 + 1038*32768 = 34024611, B = 19598176018, arrivals 109/112. -/
theorem cell14_arrivals :
    iter 109 19598176018 = 1 ∧ iter 112 176383584161 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19598176018 ↔ P 176383584161 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 19598176018 ≠ iter k 176383584161 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1038: u = 27811 + 1038*131072 = 136080547, B = 78382395154, arrivals 163/163. -/
theorem cell16_arrivals :
    iter 163 78382395154 = 1 ∧ iter 163 705441556385 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 78382395154 ↔ P 705441556385 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 151, value 452. -/
theorem cell16_meet : iter 151 78382395154 = iter 151 705441556385 := by
  decide +kernel
/-- Cell 17 at j = 1038: u = 224419 + 1038*262144 = 272329891, B = 156862017298, arrivals 112/234. -/
theorem cell17_arrivals :
    iter 112 156862017298 = 1 ∧ iter 234 1411758155681 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 156862017298 ↔ P 1411758155681 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 233, value 2. -/
theorem cell17_meet : iter 233 156862017298 = iter 233 1411758155681 := by
  decide +kernel
/-- Cell 18 at j = 1038: u = 93347 + 1038*524288 = 544304291, B = 313519271698, arrivals 151/165. -/
theorem cell18_arrivals :
    iter 151 313519271698 = 1 ∧ iter 165 2821673445281 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 313519271698 ↔ P 2821673445281 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 164, value 2. -/
theorem cell18_meet : iter 164 313519271698 = iter 164 2821673445281 := by
  decide +kernel
/-- Cell 28 at j = 1038: u = 409824419 + 1038*452984832 = 470608080035, B = 271070254100242, arrivals 381/202. -/
theorem cell28_arrivals :
    iter 381 271070254100242 = 1 ∧ iter 202 2439632286902177 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 271070254100242 ↔ P 2439632286902177 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 271070254100242 ≠ iter k 2439632286902177 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 5 opposite-parity cells at j = 1038: [0, 1, 5, 14, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1195858 ≠ iter k 10762721 ∧
    iter k 2392210 ≠ iter k 21529889 ∧
    iter k 38266642 ≠ iter k 344399777 ∧
    iter k 19598176018 ≠ iter k 176383584161 ∧
    iter k 271070254100242 ≠ iter k 2439632286902177 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell5_never_meet k, cell14_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1038
