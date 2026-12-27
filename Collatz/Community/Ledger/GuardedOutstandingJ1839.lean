set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1839.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1839, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1839 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1839.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1839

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










/-- Cell 0 at j = 1839: u = 0 + 1839*2 = 3678, B = 2118610, arrivals 121/72. -/
theorem cell0_arrivals :
    iter 121 2118610 = 1 ∧ iter 72 19067489 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2118610 ↔ P 19067489 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2118610 ≠ iter k 19067489 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1839: u = 1 + 1839*4 = 7357, B = 4237714, arrivals 73/122. -/
theorem cell1_arrivals :
    iter 73 4237714 = 1 ∧ iter 122 38139425 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4237714 ↔ P 38139425 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 4237714 ≠ iter k 38139425 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1839: u = 7 + 1839*8 = 14719, B = 8478226, arrivals 104/101. -/
theorem cell2_arrivals :
    iter 104 8478226 = 1 ∧ iter 101 76304033 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8478226 ↔ P 76304033 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 8478226 ≠ iter k 76304033 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1839: u = 11 + 1839*16 = 29435, B = 16954642, arrivals 75/75. -/
theorem cell3_arrivals :
    iter 75 16954642 = 1 ∧ iter 75 152591777 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16954642 ↔ P 152591777 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 24, value 179021. -/
theorem cell3_meet : iter 24 16954642 = iter 24 152591777 := by
  decide +kernel
/-- Cell 4 at j = 1839: u = 19 + 1839*32 = 58867, B = 33907474, arrivals 76/160. -/
theorem cell4_arrivals :
    iter 76 33907474 = 1 ∧ iter 160 305167265 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33907474 ↔ P 305167265 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 159, value 2. -/
theorem cell4_meet : iter 159 33907474 = iter 159 305167265 := by
  decide +kernel
/-- Cell 5 at j = 1839: u = 3 + 1839*64 = 117699, B = 67794706, arrivals 180/161. -/
theorem cell5_arrivals :
    iter 180 67794706 = 1 ∧ iter 161 610152353 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 67794706 ↔ P 610152353 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 67794706 ≠ iter k 610152353 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1839: u = 99 + 1839*128 = 235491, B = 135642898, arrivals 105/162. -/
theorem cell6_arrivals :
    iter 105 135642898 = 1 ∧ iter 162 1220786081 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 135642898 ↔ P 1220786081 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 135642898 ≠ iter k 1220786081 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1839: u = 35 + 1839*256 = 470819, B = 271191826, arrivals 201/201. -/
theorem cell7_arrivals :
    iter 201 271191826 = 1 ∧ iter 201 2440726433 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 271191826 ↔ P 2440726433 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 61087061. -/
theorem cell7_meet : iter 18 271191826 = iter 18 2440726433 := by
  decide +kernel
/-- Cell 8 at j = 1839: u = 419 + 1839*512 = 941987, B = 542584594, arrivals 267/126. -/
theorem cell8_arrivals :
    iter 267 542584594 = 1 ∧ iter 126 4883261345 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 542584594 ↔ P 4883261345 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 542584594 ≠ iter k 4883261345 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1839: u = 675 + 1839*1024 = 1883811, B = 1085075218, arrivals 165/241. -/
theorem cell9_arrivals :
    iter 165 1085075218 = 1 ∧ iter 241 9765676961 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1085075218 ↔ P 9765676961 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 240, value 2. -/
theorem cell9_meet : iter 240 1085075218 = iter 240 9765676961 := by
  decide +kernel
/-- Cell 10 at j = 1839: u = 163 + 1839*2048 = 3766435, B = 2169466642, arrivals 166/128. -/
theorem cell10_arrivals :
    iter 166 2169466642 = 1 ∧ iter 128 19525199777 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2169466642 ↔ P 19525199777 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 165, value 2. -/
theorem cell10_meet : iter 165 2169466642 = iter 165 19525199777 := by
  decide +kernel
/-- Cell 11 at j = 1839: u = 1187 + 1839*4096 = 7533731, B = 4339429138, arrivals 194/194. -/
theorem cell11_arrivals :
    iter 194 4339429138 = 1 ∧ iter 194 39054862241 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4339429138 ↔ P 39054862241 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 107, value 377903. -/
theorem cell11_meet : iter 107 4339429138 = iter 107 39054862241 := by
  decide +kernel
/-- Cell 12 at j = 1839: u = 7331 + 1839*8192 = 15072419, B = 8681713426, arrivals 111/195. -/
theorem cell12_arrivals :
    iter 111 8681713426 = 1 ∧ iter 195 78135420833 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8681713426 ↔ P 78135420833 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 194, value 2. -/
theorem cell12_meet : iter 194 8681713426 = iter 194 78135420833 := by
  decide +kernel
/-- Cell 13 at j = 1839: u = 3235 + 1839*16384 = 30133411, B = 17356844818, arrivals 123/134. -/
theorem cell13_arrivals :
    iter 123 17356844818 = 1 ∧ iter 134 156211603361 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17356844818 ↔ P 156211603361 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 17356844818 ≠ iter k 156211603361 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1839: u = 11427 + 1839*32768 = 60271779, B = 34716544786, arrivals 116/189. -/
theorem cell14_arrivals :
    iter 116 34716544786 = 1 ∧ iter 189 312448903073 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34716544786 ↔ P 312448903073 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 34716544786 ≠ iter k 312448903073 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1839: u = 27811 + 1839*131072 = 241069219, B = 138855870226, arrivals 137/191. -/
theorem cell16_arrivals :
    iter 137 138855870226 = 1 ∧ iter 191 1249702832033 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 138855870226 ↔ P 1249702832033 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 190, value 2. -/
theorem cell16_meet : iter 190 138855870226 = iter 190 1249702832033 := by
  decide +kernel
/-- Cell 17 at j = 1839: u = 224419 + 1839*262144 = 482307235, B = 277808967442, arrivals 138/138. -/
theorem cell17_arrivals :
    iter 138 277808967442 = 1 ∧ iter 138 2500280706977 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 277808967442 ↔ P 2500280706977 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 56, value 3266615. -/
theorem cell17_meet : iter 56 277808967442 = iter 56 2500280706977 := by
  decide +kernel
/-- Cell 18 at j = 1839: u = 93347 + 1839*524288 = 964258979, B = 555413171986, arrivals 174/139. -/
theorem cell18_arrivals :
    iter 174 555413171986 = 1 ∧ iter 139 4998718547873 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 555413171986 ↔ P 4998718547873 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 555413171986 ≠ iter k 4998718547873 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1839: u = 409824419 + 1839*452984832 = 833448930467, B = 480066583949074, arrivals 209/209. -/
theorem cell28_arrivals :
    iter 209 480066583949074 = 1 ∧ iter 209 4320599255541665 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 480066583949074 ↔ P 4320599255541665 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 61, value 529205519. -/
theorem cell28_meet : iter 61 480066583949074 = iter 61 4320599255541665 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 1839: [0, 1, 2, 5, 6, 8, 13, 14, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2118610 ≠ iter k 19067489 ∧
    iter k 4237714 ≠ iter k 38139425 ∧
    iter k 8478226 ≠ iter k 76304033 ∧
    iter k 67794706 ≠ iter k 610152353 ∧
    iter k 135642898 ≠ iter k 1220786081 ∧
    iter k 542584594 ≠ iter k 4883261345 ∧
    iter k 17356844818 ≠ iter k 156211603361 ∧
    iter k 34716544786 ≠ iter k 312448903073 ∧
    iter k 555413171986 ≠ iter k 4998718547873 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell5_never_meet k, cell6_never_meet k, cell8_never_meet k, cell13_never_meet k, cell14_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1839
