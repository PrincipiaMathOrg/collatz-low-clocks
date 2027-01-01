set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3493.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3493, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3493 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3493.  For the 11 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3493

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










/-- Cell 0 at j = 3493: u = 0 + 3493*2 = 6986, B = 4024018, arrivals 111/65. -/
theorem cell0_arrivals :
    iter 111 4024018 = 1 ∧ iter 65 36216161 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4024018 ↔ P 36216161 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 110, value 2. -/
theorem cell0_meet : iter 110 4024018 = iter 110 36216161 := by
  decide +kernel
/-- Cell 1 at j = 3493: u = 1 + 3493*4 = 13973, B = 8048530, arrivals 93/112. -/
theorem cell1_arrivals :
    iter 93 8048530 = 1 ∧ iter 112 72436769 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8048530 ↔ P 72436769 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 8048530 ≠ iter k 72436769 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3493: u = 7 + 3493*8 = 27951, B = 16099858, arrivals 67/178. -/
theorem cell2_arrivals :
    iter 67 16099858 = 1 ∧ iter 178 144898721 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16099858 ↔ P 144898721 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 16099858 ≠ iter k 144898721 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3493: u = 11 + 3493*16 = 55899, B = 32197906, arrivals 95/152. -/
theorem cell3_arrivals :
    iter 95 32197906 = 1 ∧ iter 152 289781153 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32197906 ↔ P 289781153 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 32197906 ≠ iter k 289781153 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3493: u = 19 + 3493*32 = 111795, B = 64394002, arrivals 153/118. -/
theorem cell4_arrivals :
    iter 153 64394002 = 1 ∧ iter 118 579546017 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 64394002 ↔ P 579546017 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 64394002 ≠ iter k 579546017 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3493: u = 3 + 3493*64 = 223555, B = 128767762, arrivals 192/97. -/
theorem cell5_arrivals :
    iter 192 128767762 = 1 ∧ iter 97 1158909857 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 128767762 ↔ P 1158909857 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 128767762 ≠ iter k 1158909857 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3493: u = 99 + 3493*128 = 447203, B = 257589010, arrivals 182/98. -/
theorem cell6_arrivals :
    iter 182 257589010 = 1 ∧ iter 98 2318301089 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 257589010 ↔ P 2318301089 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 181, value 2. -/
theorem cell6_meet : iter 181 257589010 = iter 181 2318301089 := by
  decide +kernel
/-- Cell 7 at j = 3493: u = 35 + 3493*256 = 894243, B = 515084050, arrivals 72/118. -/
theorem cell7_arrivals :
    iter 72 515084050 = 1 ∧ iter 118 4635756449 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 515084050 ↔ P 4635756449 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 117, value 2. -/
theorem cell7_meet : iter 117 515084050 = iter 117 4635756449 := by
  decide +kernel
/-- Cell 8 at j = 3493: u = 419 + 3493*512 = 1788835, B = 1030369042, arrivals 157/157. -/
theorem cell8_arrivals :
    iter 157 1030369042 = 1 ∧ iter 157 9273321377 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1030369042 ↔ P 9273321377 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 25, value 48957500. -/
theorem cell8_meet : iter 25 1030369042 = iter 25 9273321377 := by
  decide +kernel
/-- Cell 9 at j = 3493: u = 675 + 3493*1024 = 3577507, B = 2060644114, arrivals 177/177. -/
theorem cell9_arrivals :
    iter 177 2060644114 = 1 ∧ iter 177 18545797025 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2060644114 ↔ P 18545797025 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 61, value 183998. -/
theorem cell9_meet : iter 61 2060644114 = iter 61 18545797025 := by
  decide +kernel
/-- Cell 10 at j = 3493: u = 163 + 3493*2048 = 7153827, B = 4120604434, arrivals 124/124. -/
theorem cell10_arrivals :
    iter 124 4120604434 = 1 ∧ iter 124 37085439905 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4120604434 ↔ P 37085439905 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 54, value 5232827. -/
theorem cell10_meet : iter 54 4120604434 = iter 54 37085439905 := by
  decide +kernel
/-- Cell 11 at j = 3493: u = 1187 + 3493*4096 = 14308515, B = 8241704722, arrivals 171/171. -/
theorem cell11_arrivals :
    iter 171 8241704722 = 1 ∧ iter 171 74175342497 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8241704722 ↔ P 74175342497 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 35, value 30976229. -/
theorem cell11_meet : iter 35 8241704722 = iter 35 74175342497 := by
  decide +kernel
/-- Cell 12 at j = 3493: u = 7331 + 3493*8192 = 28621987, B = 16486264594, arrivals 107/126. -/
theorem cell12_arrivals :
    iter 107 16486264594 = 1 ∧ iter 126 148376381345 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16486264594 ↔ P 148376381345 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 16486264594 ≠ iter k 148376381345 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3493: u = 3235 + 3493*16384 = 57232547, B = 32965947154, arrivals 124/124. -/
theorem cell13_arrivals :
    iter 124 32965947154 = 1 ∧ iter 124 296693524385 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32965947154 ↔ P 296693524385 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 100, value 692. -/
theorem cell13_meet : iter 100 32965947154 = iter 100 296693524385 := by
  decide +kernel
/-- Cell 14 at j = 3493: u = 11427 + 3493*32768 = 114470051, B = 65934749458, arrivals 266/125. -/
theorem cell14_arrivals :
    iter 266 65934749458 = 1 ∧ iter 125 593412745121 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 65934749458 ↔ P 593412745121 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 65934749458 ≠ iter k 593412745121 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3493: u = 27811 + 3493*131072 = 457862307, B = 263728688914, arrivals 192/127. -/
theorem cell16_arrivals :
    iter 192 263728688914 = 1 ∧ iter 127 2373558200225 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 263728688914 ↔ P 2373558200225 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 263728688914 ≠ iter k 2373558200225 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3493: u = 224419 + 3493*262144 = 915893411, B = 527554604818, arrivals 112/193. -/
theorem cell17_arrivals :
    iter 112 527554604818 = 1 ∧ iter 193 4747991443361 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 527554604818 ↔ P 4747991443361 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 527554604818 ≠ iter k 4747991443361 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3493: u = 93347 + 3493*524288 = 1831431331, B = 1054904446738, arrivals 167/308. -/
theorem cell18_arrivals :
    iter 167 1054904446738 = 1 ∧ iter 308 9494140020641 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1054904446738 ↔ P 9494140020641 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1054904446738 ≠ iter k 9494140020641 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3493: u = 409824419 + 3493*452984832 = 1582685842595, B = 911627045334802, arrivals 256/321. -/
theorem cell28_arrivals :
    iter 256 911627045334802 = 1 ∧ iter 321 8204643408013217 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 911627045334802 ↔ P 8204643408013217 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 911627045334802 ≠ iter k 8204643408013217 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 11 opposite-parity cells at j = 3493: [1, 2, 3, 4, 5, 12, 14, 16, 17, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 8048530 ≠ iter k 72436769 ∧
    iter k 16099858 ≠ iter k 144898721 ∧
    iter k 32197906 ≠ iter k 289781153 ∧
    iter k 64394002 ≠ iter k 579546017 ∧
    iter k 128767762 ≠ iter k 1158909857 ∧
    iter k 16486264594 ≠ iter k 148376381345 ∧
    iter k 65934749458 ≠ iter k 593412745121 ∧
    iter k 263728688914 ≠ iter k 2373558200225 ∧
    iter k 527554604818 ≠ iter k 4747991443361 ∧
    iter k 1054904446738 ≠ iter k 9494140020641 ∧
    iter k 911627045334802 ≠ iter k 8204643408013217 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell12_never_meet k, cell14_never_meet k, cell16_never_meet k, cell17_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3493
