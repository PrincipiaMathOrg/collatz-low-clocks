set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2038.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2038, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2038 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2038.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2038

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










/-- Cell 0 at j = 2038: u = 0 + 2038*2 = 4076, B = 2347858, arrivals 126/145. -/
theorem cell0_arrivals :
    iter 126 2347858 = 1 ∧ iter 145 21130721 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2347858 ↔ P 21130721 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2347858 ≠ iter k 21130721 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2038: u = 1 + 2038*4 = 8153, B = 4696210, arrivals 116/127. -/
theorem cell1_arrivals :
    iter 116 4696210 = 1 ∧ iter 127 42265889 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4696210 ↔ P 42265889 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 4696210 ≠ iter k 42265889 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2038: u = 7 + 2038*8 = 16311, B = 9395218, arrivals 109/90. -/
theorem cell2_arrivals :
    iter 109 9395218 = 1 ∧ iter 90 84556961 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9395218 ↔ P 84556961 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 9395218 ≠ iter k 84556961 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2038: u = 11 + 2038*16 = 32619, B = 18788626, arrivals 118/118. -/
theorem cell3_arrivals :
    iter 118 18788626 = 1 ∧ iter 118 169097633 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18788626 ↔ P 169097633 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 67, value 2126. -/
theorem cell3_meet : iter 67 18788626 = iter 67 169097633 := by
  decide +kernel
/-- Cell 4 at j = 2038: u = 19 + 2038*32 = 65235, B = 37575442, arrivals 122/92. -/
theorem cell4_arrivals :
    iter 122 37575442 = 1 ∧ iter 92 338178977 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37575442 ↔ P 338178977 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 121, value 2. -/
theorem cell4_meet : iter 121 37575442 = iter 121 338178977 := by
  decide +kernel
/-- Cell 5 at j = 2038: u = 3 + 2038*64 = 130435, B = 75130642, arrivals 131/139. -/
theorem cell5_arrivals :
    iter 131 75130642 = 1 ∧ iter 139 676175777 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 75130642 ↔ P 676175777 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 138, value 2. -/
theorem cell5_meet : iter 138 75130642 = iter 138 676175777 := by
  decide +kernel
/-- Cell 6 at j = 2038: u = 99 + 2038*128 = 260963, B = 150314770, arrivals 140/140. -/
theorem cell6_arrivals :
    iter 140 150314770 = 1 ∧ iter 140 1352832929 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 150314770 ↔ P 1352832929 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 30, value 54235595. -/
theorem cell6_meet : iter 30 150314770 = iter 30 1352832929 := by
  decide +kernel
/-- Cell 7 at j = 2038: u = 35 + 2038*256 = 521763, B = 300535570, arrivals 141/76. -/
theorem cell7_arrivals :
    iter 141 300535570 = 1 ∧ iter 76 2704820129 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 300535570 ↔ P 2704820129 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 300535570 ≠ iter k 2704820129 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 2038: u = 419 + 2038*512 = 1043875, B = 601272082, arrivals 153/199. -/
theorem cell8_arrivals :
    iter 153 601272082 = 1 ∧ iter 199 5411448737 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 601272082 ↔ P 5411448737 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 198, value 2. -/
theorem cell8_meet : iter 198 601272082 = iter 198 5411448737 := by
  decide +kernel
/-- Cell 9 at j = 2038: u = 675 + 2038*1024 = 2087587, B = 1202450194, arrivals 124/200. -/
theorem cell9_arrivals :
    iter 124 1202450194 = 1 ∧ iter 200 10822051745 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1202450194 ↔ P 10822051745 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 199, value 2. -/
theorem cell9_meet : iter 199 1202450194 = iter 199 10822051745 := by
  decide +kernel
/-- Cell 10 at j = 2038: u = 163 + 2038*2048 = 4173987, B = 2404216594, arrivals 136/136. -/
theorem cell10_arrivals :
    iter 136 2404216594 = 1 ∧ iter 136 21637949345 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2404216594 ↔ P 21637949345 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 59, value 7728311. -/
theorem cell10_meet : iter 59 2404216594 = iter 59 21637949345 := by
  decide +kernel
/-- Cell 11 at j = 2038: u = 1187 + 2038*4096 = 8348835, B = 4808929042, arrivals 183/137. -/
theorem cell11_arrivals :
    iter 183 4808929042 = 1 ∧ iter 137 43280361377 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4808929042 ↔ P 43280361377 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 182, value 2. -/
theorem cell11_meet : iter 182 4808929042 = iter 182 43280361377 := by
  decide +kernel
/-- Cell 12 at j = 2038: u = 7331 + 2038*8192 = 16702627, B = 9620713234, arrivals 203/203. -/
theorem cell12_arrivals :
    iter 203 9620713234 = 1 ∧ iter 203 86586419105 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9620713234 ↔ P 86586419105 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 42, value 7627331. -/
theorem cell12_meet : iter 42 9620713234 = iter 42 86586419105 := by
  decide +kernel
/-- Cell 13 at j = 2038: u = 3235 + 2038*16384 = 33393827, B = 19234844434, arrivals 101/147. -/
theorem cell13_arrivals :
    iter 101 19234844434 = 1 ∧ iter 147 173113599905 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19234844434 ↔ P 173113599905 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 146, value 2. -/
theorem cell13_meet : iter 146 19234844434 = iter 146 173113599905 := by
  decide +kernel
/-- Cell 14 at j = 2038: u = 11427 + 2038*32768 = 66792611, B = 38472544018, arrivals 102/205. -/
theorem cell14_arrivals :
    iter 102 38472544018 = 1 ∧ iter 205 346252896161 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38472544018 ↔ P 346252896161 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 38472544018 ≠ iter k 346252896161 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2038: u = 27811 + 2038*131072 = 267152547, B = 153879867154, arrivals 207/188. -/
theorem cell16_arrivals :
    iter 207 153879867154 = 1 ∧ iter 188 1384918804385 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 153879867154 ↔ P 1384918804385 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 153879867154 ≠ iter k 1384918804385 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2038: u = 224419 + 2038*262144 = 534473891, B = 307856961298, arrivals 208/170. -/
theorem cell17_arrivals :
    iter 208 307856961298 = 1 ∧ iter 170 2770712651681 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 307856961298 ↔ P 2770712651681 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 207, value 2. -/
theorem cell17_meet : iter 207 307856961298 = iter 207 2770712651681 := by
  decide +kernel
/-- Cell 18 at j = 2038: u = 93347 + 2038*524288 = 1068592291, B = 615509159698, arrivals 152/144. -/
theorem cell18_arrivals :
    iter 152 615509159698 = 1 ∧ iter 144 5539582437281 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 615509159698 ↔ P 5539582437281 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 151, value 2. -/
theorem cell18_meet : iter 151 615509159698 = iter 151 5539582437281 := by
  decide +kernel
/-- Cell 28 at j = 2038: u = 409824419 + 2038*452984832 = 923592912035, B = 531989517332242, arrivals 195/271. -/
theorem cell28_arrivals :
    iter 195 531989517332242 = 1 ∧ iter 271 4787905655990177 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 531989517332242 ↔ P 4787905655990177 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 270, value 2. -/
theorem cell28_meet : iter 270 531989517332242 = iter 270 4787905655990177 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 2038: [0, 1, 2, 7, 14, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2347858 ≠ iter k 21130721 ∧
    iter k 4696210 ≠ iter k 42265889 ∧
    iter k 9395218 ≠ iter k 84556961 ∧
    iter k 300535570 ≠ iter k 2704820129 ∧
    iter k 38472544018 ≠ iter k 346252896161 ∧
    iter k 153879867154 ≠ iter k 1384918804385 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell7_never_meet k, cell14_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ2038
