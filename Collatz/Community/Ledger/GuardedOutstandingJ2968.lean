set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2968.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2968, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2968 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2968.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2968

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










/-- Cell 0 at j = 2968: u = 0 + 2968*2 = 5936, B = 3419218, arrivals 125/125. -/
theorem cell0_arrivals :
    iter 125 3419218 = 1 ∧ iter 125 30772961 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3419218 ↔ P 30772961 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 39, value 195176. -/
theorem cell0_meet : iter 39 3419218 = iter 39 30772961 := by
  decide +kernel
/-- Cell 1 at j = 2968: u = 1 + 2968*4 = 11873, B = 6838930, arrivals 172/61. -/
theorem cell1_arrivals :
    iter 172 6838930 = 1 ∧ iter 61 61550369 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6838930 ↔ P 61550369 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 6838930 ≠ iter k 61550369 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2968: u = 7 + 2968*8 = 23751, B = 13680658, arrivals 146/127. -/
theorem cell2_arrivals :
    iter 146 13680658 = 1 ∧ iter 127 123125921 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13680658 ↔ P 123125921 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 13680658 ≠ iter k 123125921 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2968: u = 11 + 2968*16 = 47499, B = 27359506, arrivals 231/166. -/
theorem cell3_arrivals :
    iter 231 27359506 = 1 ∧ iter 166 246235553 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27359506 ↔ P 246235553 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 27359506 ≠ iter k 246235553 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2968: u = 19 + 2968*32 = 94995, B = 54717202, arrivals 159/148. -/
theorem cell4_arrivals :
    iter 159 54717202 = 1 ∧ iter 148 492454817 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 54717202 ↔ P 492454817 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 54717202 ≠ iter k 492454817 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2968: u = 3 + 2968*64 = 189955, B = 109414162, arrivals 168/149. -/
theorem cell5_arrivals :
    iter 168 109414162 = 1 ∧ iter 149 984727457 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 109414162 ↔ P 984727457 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 109414162 ≠ iter k 984727457 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2968: u = 99 + 2968*128 = 380003, B = 218881810, arrivals 131/131. -/
theorem cell6_arrivals :
    iter 131 218881810 = 1 ∧ iter 131 1969936289 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 218881810 ↔ P 1969936289 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 107, value 236. -/
theorem cell6_meet : iter 107 218881810 = iter 107 1969936289 := by
  decide +kernel
/-- Cell 7 at j = 2968: u = 35 + 2968*256 = 759843, B = 437669650, arrivals 170/170. -/
theorem cell7_arrivals :
    iter 170 437669650 = 1 ∧ iter 170 3939026849 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 437669650 ↔ P 3939026849 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 43816385. -/
theorem cell7_meet : iter 16 437669650 = iter 16 3939026849 := by
  decide +kernel
/-- Cell 8 at j = 2968: u = 419 + 2968*512 = 1520035, B = 875540242, arrivals 114/114. -/
theorem cell8_arrivals :
    iter 114 875540242 = 1 ∧ iter 114 7879862177 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 875540242 ↔ P 7879862177 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 65739665. -/
theorem cell8_meet : iter 18 875540242 = iter 18 7879862177 := by
  decide +kernel
/-- Cell 9 at j = 2968: u = 675 + 2968*1024 = 3039907, B = 1750986514, arrivals 172/172. -/
theorem cell9_arrivals :
    iter 172 1750986514 = 1 ∧ iter 172 15758878625 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1750986514 ↔ P 15758878625 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 26, value 41598650. -/
theorem cell9_meet : iter 26 1750986514 = iter 26 15758878625 := by
  decide +kernel
/-- Cell 10 at j = 2968: u = 163 + 2968*2048 = 6078627, B = 3501289234, arrivals 154/165. -/
theorem cell10_arrivals :
    iter 154 3501289234 = 1 ∧ iter 165 31511603105 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3501289234 ↔ P 31511603105 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3501289234 ≠ iter k 31511603105 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2968: u = 1187 + 2968*4096 = 12158115, B = 7003074322, arrivals 182/71. -/
theorem cell11_arrivals :
    iter 182 7003074322 = 1 ∧ iter 71 63027668897 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7003074322 ↔ P 63027668897 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 7003074322 ≠ iter k 63027668897 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2968: u = 7331 + 2968*8192 = 24321187, B = 14009003794, arrivals 156/175. -/
theorem cell12_arrivals :
    iter 156 14009003794 = 1 ∧ iter 175 126081034145 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14009003794 ↔ P 126081034145 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 14009003794 ≠ iter k 126081034145 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2968: u = 3235 + 2968*16384 = 48630947, B = 28011425554, arrivals 138/138. -/
theorem cell13_arrivals :
    iter 138 28011425554 = 1 ∧ iter 138 252102829985 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28011425554 ↔ P 252102829985 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 61, value 7503509. -/
theorem cell13_meet : iter 61 28011425554 = iter 61 252102829985 := by
  decide +kernel
/-- Cell 14 at j = 2968: u = 11427 + 2968*32768 = 97266851, B = 56025706258, arrivals 177/177. -/
theorem cell14_arrivals :
    iter 177 56025706258 = 1 ∧ iter 177 504231356321 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 56025706258 ↔ P 504231356321 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 43, value 2467631. -/
theorem cell14_meet : iter 43 56025706258 = iter 43 504231356321 := by
  decide +kernel
/-- Cell 16 at j = 2968: u = 27811 + 2968*131072 = 389049507, B = 224092516114, arrivals 179/141. -/
theorem cell16_arrivals :
    iter 179 224092516114 = 1 ∧ iter 141 2016832645025 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 224092516114 ↔ P 2016832645025 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 178, value 2. -/
theorem cell16_meet : iter 178 224092516114 = iter 178 2016832645025 := by
  decide +kernel
/-- Cell 17 at j = 2968: u = 224419 + 2968*262144 = 778267811, B = 448282259218, arrivals 107/272. -/
theorem cell17_arrivals :
    iter 107 448282259218 = 1 ∧ iter 272 4034540332961 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 448282259218 ↔ P 4034540332961 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 448282259218 ≠ iter k 4034540332961 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2968: u = 93347 + 2968*524288 = 1556180131, B = 896359755538, arrivals 181/157. -/
theorem cell18_arrivals :
    iter 181 896359755538 = 1 ∧ iter 157 8067237799841 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 896359755538 ↔ P 8067237799841 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 180, value 2. -/
theorem cell18_meet : iter 180 896359755538 = iter 180 8067237799841 := by
  decide +kernel
/-- Cell 28 at j = 2968: u = 409824419 + 2968*452984832 = 1344868805795, B = 774644432138002, arrivals 162/259. -/
theorem cell28_arrivals :
    iter 162 774644432138002 = 1 ∧ iter 259 6971799889242017 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 774644432138002 ↔ P 6971799889242017 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 774644432138002 ≠ iter k 6971799889242017 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 10 opposite-parity cells at j = 2968: [1, 2, 3, 4, 5, 10, 11, 12, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 6838930 ≠ iter k 61550369 ∧
    iter k 13680658 ≠ iter k 123125921 ∧
    iter k 27359506 ≠ iter k 246235553 ∧
    iter k 54717202 ≠ iter k 492454817 ∧
    iter k 109414162 ≠ iter k 984727457 ∧
    iter k 3501289234 ≠ iter k 31511603105 ∧
    iter k 7003074322 ≠ iter k 63027668897 ∧
    iter k 14009003794 ≠ iter k 126081034145 ∧
    iter k 448282259218 ≠ iter k 4034540332961 ∧
    iter k 774644432138002 ≠ iter k 6971799889242017 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2968
