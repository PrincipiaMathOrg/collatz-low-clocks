set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3804.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3804, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3804 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3804.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3804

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










/-- Cell 0 at j = 3804: u = 0 + 3804*2 = 7608, B = 4382290, arrivals 46/146. -/
theorem cell0_arrivals :
    iter 46 4382290 = 1 ∧ iter 146 39440609 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4382290 ↔ P 39440609 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 145, value 2. -/
theorem cell0_meet : iter 145 4382290 = iter 145 39440609 := by
  decide +kernel
/-- Cell 1 at j = 3804: u = 1 + 3804*4 = 15217, B = 8765074, arrivals 131/131. -/
theorem cell1_arrivals :
    iter 131 8765074 = 1 ∧ iter 131 78885665 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8765074 ↔ P 78885665 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 102, value 911. -/
theorem cell1_meet : iter 102 8765074 = iter 102 78885665 := by
  decide +kernel
/-- Cell 2 at j = 3804: u = 7 + 3804*8 = 30439, B = 17532946, arrivals 105/132. -/
theorem cell2_arrivals :
    iter 105 17532946 = 1 ∧ iter 132 157796513 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17532946 ↔ P 157796513 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 17532946 ≠ iter k 157796513 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3804: u = 11 + 3804*16 = 60875, B = 35064082, arrivals 106/103. -/
theorem cell3_arrivals :
    iter 106 35064082 = 1 ∧ iter 103 315576737 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35064082 ↔ P 315576737 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 35064082 ≠ iter k 315576737 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3804: u = 19 + 3804*32 = 121747, B = 70126354, arrivals 115/134. -/
theorem cell4_arrivals :
    iter 115 70126354 = 1 ∧ iter 134 631137185 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 70126354 ↔ P 631137185 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 70126354 ≠ iter k 631137185 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3804: u = 3 + 3804*64 = 243459, B = 140232466, arrivals 116/105. -/
theorem cell5_arrivals :
    iter 116 140232466 = 1 ∧ iter 105 1262092193 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 140232466 ↔ P 1262092193 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 140232466 ≠ iter k 1262092193 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3804: u = 99 + 3804*128 = 487011, B = 280518418, arrivals 136/152. -/
theorem cell6_arrivals :
    iter 136 280518418 = 1 ∧ iter 152 2524665761 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 280518418 ↔ P 2524665761 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 151, value 2. -/
theorem cell6_meet : iter 151 280518418 = iter 151 2524665761 := by
  decide +kernel
/-- Cell 7 at j = 3804: u = 35 + 3804*256 = 973859, B = 560942866, arrivals 137/137. -/
theorem cell7_arrivals :
    iter 137 560942866 = 1 ∧ iter 137 5048485793 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 560942866 ↔ P 5048485793 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 56157626. -/
theorem cell7_meet : iter 16 560942866 = iter 16 5048485793 := by
  decide +kernel
/-- Cell 8 at j = 3804: u = 419 + 3804*512 = 1948067, B = 1122086674, arrivals 111/127. -/
theorem cell8_arrivals :
    iter 111 1122086674 = 1 ∧ iter 127 10098780065 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1122086674 ↔ P 10098780065 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 126, value 2. -/
theorem cell8_meet : iter 126 1122086674 = iter 126 10098780065 := by
  decide +kernel
/-- Cell 9 at j = 3804: u = 675 + 3804*1024 = 3895971, B = 2244079378, arrivals 155/155. -/
theorem cell9_arrivals :
    iter 155 2244079378 = 1 ∧ iter 155 20196714401 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2244079378 ↔ P 20196714401 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 27, value 79969781. -/
theorem cell9_meet : iter 27 2244079378 = iter 27 20196714401 := by
  decide +kernel
/-- Cell 10 at j = 3804: u = 163 + 3804*2048 = 7790755, B = 4487474962, arrivals 140/278. -/
theorem cell10_arrivals :
    iter 140 4487474962 = 1 ∧ iter 278 40387274657 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4487474962 ↔ P 40387274657 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 277, value 2. -/
theorem cell10_meet : iter 277 4487474962 = iter 277 40387274657 := by
  decide +kernel
/-- Cell 11 at j = 3804: u = 1187 + 3804*4096 = 15582371, B = 8975445778, arrivals 141/179. -/
theorem cell11_arrivals :
    iter 141 8975445778 = 1 ∧ iter 179 80779012001 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8975445778 ↔ P 80779012001 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 178, value 2. -/
theorem cell11_meet : iter 178 8975445778 = iter 178 80779012001 := by
  decide +kernel
/-- Cell 12 at j = 3804: u = 7331 + 3804*8192 = 31169699, B = 17953746706, arrivals 115/264. -/
theorem cell12_arrivals :
    iter 115 17953746706 = 1 ∧ iter 264 161583720353 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17953746706 ↔ P 161583720353 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 17953746706 ≠ iter k 161583720353 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3804: u = 3235 + 3804*16384 = 62327971, B = 35900911378, arrivals 243/159. -/
theorem cell13_arrivals :
    iter 243 35900911378 = 1 ∧ iter 159 323108202401 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35900911378 ↔ P 323108202401 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 242, value 2. -/
theorem cell13_meet : iter 242 35900911378 = iter 242 323108202401 := by
  decide +kernel
/-- Cell 14 at j = 3804: u = 11427 + 3804*32768 = 124660899, B = 71804677906, arrivals 152/160. -/
theorem cell14_arrivals :
    iter 152 71804677906 = 1 ∧ iter 160 646242101153 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 71804677906 ↔ P 646242101153 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 159, value 2. -/
theorem cell14_meet : iter 159 71804677906 = iter 159 646242101153 := by
  decide +kernel
/-- Cell 16 at j = 3804: u = 27811 + 3804*131072 = 498625699, B = 287208402706, arrivals 154/154. -/
theorem cell16_arrivals :
    iter 154 287208402706 = 1 ∧ iter 154 2584875624353 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 287208402706 ↔ P 2584875624353 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 78, value 1283708. -/
theorem cell16_meet : iter 78 287208402706 = iter 78 2584875624353 := by
  decide +kernel
/-- Cell 17 at j = 3804: u = 224419 + 3804*262144 = 997420195, B = 574514032402, arrivals 120/155. -/
theorem cell17_arrivals :
    iter 120 574514032402 = 1 ∧ iter 155 5170626291617 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 574514032402 ↔ P 5170626291617 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 574514032402 ≠ iter k 5170626291617 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3804: u = 93347 + 3804*524288 = 1994484899, B = 1148823301906, arrivals 221/221. -/
theorem cell18_arrivals :
    iter 221 1148823301906 = 1 ∧ iter 221 10339409717153 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1148823301906 ↔ P 10339409717153 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 71, value 8114210. -/
theorem cell18_meet : iter 71 1148823301906 = iter 71 10339409717153 := by
  decide +kernel
/-- Cell 28 at j = 3804: u = 409824419 + 3804*452984832 = 1723564125347, B = 992772936199954, arrivals 226/226. -/
theorem cell28_arrivals :
    iter 226 992772936199954 = 1 ∧ iter 226 8934956425799585 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 992772936199954 ↔ P 8934956425799585 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 123, value 1319213. -/
theorem cell28_meet : iter 123 992772936199954 = iter 123 8934956425799585 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 3804: [2, 3, 4, 5, 12, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 17532946 ≠ iter k 157796513 ∧
    iter k 35064082 ≠ iter k 315576737 ∧
    iter k 70126354 ≠ iter k 631137185 ∧
    iter k 140232466 ≠ iter k 1262092193 ∧
    iter k 17953746706 ≠ iter k 161583720353 ∧
    iter k 574514032402 ≠ iter k 5170626291617 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell12_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ3804
