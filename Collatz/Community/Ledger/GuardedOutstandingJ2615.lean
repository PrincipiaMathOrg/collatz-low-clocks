set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2615.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2615, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2615 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2615.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2615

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










/-- Cell 0 at j = 2615: u = 0 + 2615*2 = 5230, B = 3012562, arrivals 109/109. -/
theorem cell0_arrivals :
    iter 109 3012562 = 1 ∧ iter 109 27113057 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3012562 ↔ P 27113057 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 85, value 692. -/
theorem cell0_meet : iter 85 3012562 = iter 85 27113057 := by
  decide +kernel
/-- Cell 1 at j = 2615: u = 1 + 2615*4 = 10461, B = 6025618, arrivals 110/159. -/
theorem cell1_arrivals :
    iter 110 6025618 = 1 ∧ iter 159 54230561 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6025618 ↔ P 54230561 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 6025618 ≠ iter k 54230561 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2615: u = 7 + 2615*8 = 20927, B = 12054034, arrivals 168/92. -/
theorem cell2_arrivals :
    iter 168 12054034 = 1 ∧ iter 92 108486305 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12054034 ↔ P 108486305 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 167, value 2. -/
theorem cell2_meet : iter 167 12054034 = iter 167 108486305 := by
  decide +kernel
/-- Cell 3 at j = 2615: u = 11 + 2615*16 = 41851, B = 24106258, arrivals 169/188. -/
theorem cell3_arrivals :
    iter 169 24106258 = 1 ∧ iter 188 216956321 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24106258 ↔ P 216956321 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 24106258 ≠ iter k 216956321 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2615: u = 19 + 2615*32 = 83699, B = 48210706, arrivals 97/151. -/
theorem cell4_arrivals :
    iter 97 48210706 = 1 ∧ iter 151 433896353 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 48210706 ↔ P 433896353 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 150, value 2. -/
theorem cell4_meet : iter 150 48210706 = iter 150 433896353 := by
  decide +kernel
/-- Cell 5 at j = 2615: u = 3 + 2615*64 = 167363, B = 96401170, arrivals 152/114. -/
theorem cell5_arrivals :
    iter 152 96401170 = 1 ∧ iter 114 867610529 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 96401170 ↔ P 867610529 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 151, value 2. -/
theorem cell5_meet : iter 151 96401170 = iter 151 867610529 := by
  decide +kernel
/-- Cell 6 at j = 2615: u = 99 + 2615*128 = 334819, B = 192855826, arrivals 210/172. -/
theorem cell6_arrivals :
    iter 210 192855826 = 1 ∧ iter 172 1735702433 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 192855826 ↔ P 1735702433 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 209, value 2. -/
theorem cell6_meet : iter 209 192855826 = iter 209 1735702433 := by
  decide +kernel
/-- Cell 7 at j = 2615: u = 35 + 2615*256 = 669475, B = 385617682, arrivals 135/173. -/
theorem cell7_arrivals :
    iter 135 385617682 = 1 ∧ iter 173 3470559137 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 385617682 ↔ P 3470559137 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 172, value 2. -/
theorem cell7_meet : iter 172 385617682 = iter 172 3470559137 := by
  decide +kernel
/-- Cell 8 at j = 2615: u = 419 + 2615*512 = 1339299, B = 771436306, arrivals 174/174. -/
theorem cell8_arrivals :
    iter 174 771436306 = 1 ∧ iter 174 6942926753 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 771436306 ↔ P 6942926753 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 24, value 24436289. -/
theorem cell8_meet : iter 24 771436306 = iter 24 6942926753 := by
  decide +kernel
/-- Cell 9 at j = 2615: u = 675 + 2615*1024 = 2678435, B = 1542778642, arrivals 194/194. -/
theorem cell9_arrivals :
    iter 194 1542778642 = 1 ∧ iter 194 13885007777 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1542778642 ↔ P 13885007777 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 24, value 16289867. -/
theorem cell9_meet : iter 24 1542778642 = iter 24 13885007777 := by
  decide +kernel
/-- Cell 10 at j = 2615: u = 163 + 2615*2048 = 5355683, B = 3084873490, arrivals 119/119. -/
theorem cell10_arrivals :
    iter 119 3084873490 = 1 ∧ iter 119 27763861409 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3084873490 ↔ P 27763861409 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 56, value 108821. -/
theorem cell10_meet : iter 56 3084873490 = iter 56 27763861409 := by
  decide +kernel
/-- Cell 11 at j = 2615: u = 1187 + 2615*4096 = 10712227, B = 6170242834, arrivals 158/169. -/
theorem cell11_arrivals :
    iter 158 6170242834 = 1 ∧ iter 169 55532185505 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6170242834 ↔ P 55532185505 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 6170242834 ≠ iter k 55532185505 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2615: u = 7331 + 2615*8192 = 21429411, B = 12343340818, arrivals 189/140. -/
theorem cell12_arrivals :
    iter 189 12343340818 = 1 ∧ iter 140 111090067361 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12343340818 ↔ P 111090067361 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 12343340818 ≠ iter k 111090067361 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2615: u = 3235 + 2615*16384 = 42847395, B = 24680099602, arrivals 122/209. -/
theorem cell13_arrivals :
    iter 122 24680099602 = 1 ∧ iter 209 222120896417 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24680099602 ↔ P 222120896417 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 24680099602 ≠ iter k 222120896417 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2615: u = 11427 + 2615*32768 = 85699747, B = 49363054354, arrivals 161/180. -/
theorem cell14_arrivals :
    iter 161 49363054354 = 1 ∧ iter 180 444267489185 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 49363054354 ↔ P 444267489185 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 49363054354 ≠ iter k 444267489185 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2615: u = 27811 + 2615*131072 = 342781091, B = 197441908498, arrivals 163/182. -/
theorem cell16_arrivals :
    iter 163 197441908498 = 1 ∧ iter 182 1776977176481 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 197441908498 ↔ P 1776977176481 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 197441908498 ≠ iter k 1776977176481 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2615: u = 224419 + 2615*262144 = 685730979, B = 394981043986, arrivals 275/164. -/
theorem cell17_arrivals :
    iter 275 394981043986 = 1 ∧ iter 164 3554829395873 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 394981043986 ↔ P 3554829395873 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 394981043986 ≠ iter k 3554829395873 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2615: u = 93347 + 2615*524288 = 1371106467, B = 789757325074, arrivals 165/146. -/
theorem cell18_arrivals :
    iter 165 789757325074 = 1 ∧ iter 146 7107815925665 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 789757325074 ↔ P 7107815925665 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 789757325074 ≠ iter k 7107815925665 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2615: u = 409824419 + 2615*452984832 = 1184965160099, B = 682539932217106, arrivals 254/216. -/
theorem cell28_arrivals :
    iter 254 682539932217106 = 1 ∧ iter 216 6142859389953953 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 682539932217106 ↔ P 6142859389953953 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 253, value 2. -/
theorem cell28_meet : iter 253 682539932217106 = iter 253 6142859389953953 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 2615: [1, 3, 11, 12, 13, 14, 16, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 6025618 ≠ iter k 54230561 ∧
    iter k 24106258 ≠ iter k 216956321 ∧
    iter k 6170242834 ≠ iter k 55532185505 ∧
    iter k 12343340818 ≠ iter k 111090067361 ∧
    iter k 24680099602 ≠ iter k 222120896417 ∧
    iter k 49363054354 ≠ iter k 444267489185 ∧
    iter k 197441908498 ≠ iter k 1776977176481 ∧
    iter k 394981043986 ≠ iter k 3554829395873 ∧
    iter k 789757325074 ≠ iter k 7107815925665 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k, cell16_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2615
