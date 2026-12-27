set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1904.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1904, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1904 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1904.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1904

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










/-- Cell 0 at j = 1904: u = 0 + 1904*2 = 3808, B = 2193490, arrivals 137/137. -/
theorem cell0_arrivals :
    iter 137 2193490 = 1 ∧ iter 137 19741409 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2193490 ↔ P 19741409 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 71, value 47. -/
theorem cell0_meet : iter 71 2193490 = iter 71 19741409 := by
  decide +kernel
/-- Cell 1 at j = 1904: u = 1 + 1904*4 = 7617, B = 4387474, arrivals 100/65. -/
theorem cell1_arrivals :
    iter 100 4387474 = 1 ∧ iter 65 39487265 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4387474 ↔ P 39487265 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 4387474 ≠ iter k 39487265 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1904: u = 7 + 1904*8 = 15239, B = 8777746, arrivals 63/115. -/
theorem cell2_arrivals :
    iter 63 8777746 = 1 ∧ iter 115 78999713 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8777746 ↔ P 78999713 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 114, value 2. -/
theorem cell2_meet : iter 114 8777746 = iter 114 78999713 := by
  decide +kernel
/-- Cell 3 at j = 1904: u = 11 + 1904*16 = 30475, B = 17553682, arrivals 116/102. -/
theorem cell3_arrivals :
    iter 116 17553682 = 1 ∧ iter 102 157983137 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17553682 ↔ P 157983137 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 115, value 2. -/
theorem cell3_meet : iter 115 17553682 = iter 115 157983137 := by
  decide +kernel
/-- Cell 4 at j = 1904: u = 19 + 1904*32 = 60947, B = 35105554, arrivals 103/233. -/
theorem cell4_arrivals :
    iter 103 35105554 = 1 ∧ iter 233 315949985 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35105554 ↔ P 315949985 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 232, value 2. -/
theorem cell4_meet : iter 232 35105554 = iter 232 315949985 := by
  decide +kernel
/-- Cell 5 at j = 1904: u = 3 + 1904*64 = 121859, B = 70190866, arrivals 150/85. -/
theorem cell5_arrivals :
    iter 150 70190866 = 1 ∧ iter 85 631717793 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 70190866 ↔ P 631717793 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 70190866 ≠ iter k 631717793 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1904: u = 99 + 1904*128 = 243811, B = 140435218, arrivals 124/86. -/
theorem cell6_arrivals :
    iter 124 140435218 = 1 ∧ iter 86 1263916961 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 140435218 ↔ P 1263916961 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 123, value 2. -/
theorem cell6_meet : iter 123 140435218 = iter 123 1263916961 := by
  decide +kernel
/-- Cell 7 at j = 1904: u = 35 + 1904*256 = 487459, B = 280776466, arrivals 144/144. -/
theorem cell7_arrivals :
    iter 144 280776466 = 1 ∧ iter 144 2526988193 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 280776466 ↔ P 2526988193 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 28109351. -/
theorem cell7_meet : iter 16 280776466 = iter 16 2526988193 := by
  decide +kernel
/-- Cell 8 at j = 1904: u = 419 + 1904*512 = 975267, B = 561753874, arrivals 107/107. -/
theorem cell8_arrivals :
    iter 107 561753874 = 1 ∧ iter 107 5055784865 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 561753874 ↔ P 5055784865 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 42179114. -/
theorem cell8_meet : iter 18 561753874 = iter 18 5055784865 := by
  decide +kernel
/-- Cell 9 at j = 1904: u = 675 + 1904*1024 = 1950371, B = 1123413778, arrivals 154/89. -/
theorem cell9_arrivals :
    iter 154 1123413778 = 1 ∧ iter 89 10110724001 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1123413778 ↔ P 10110724001 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1123413778 ≠ iter k 10110724001 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1904: u = 163 + 1904*2048 = 3899555, B = 2246143762, arrivals 147/155. -/
theorem cell10_arrivals :
    iter 147 2246143762 = 1 ∧ iter 155 20215293857 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2246143762 ↔ P 20215293857 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 154, value 2. -/
theorem cell10_meet : iter 154 2246143762 = iter 154 20215293857 := by
  decide +kernel
/-- Cell 11 at j = 1904: u = 1187 + 1904*4096 = 7799971, B = 4492783378, arrivals 232/110. -/
theorem cell11_arrivals :
    iter 232 4492783378 = 1 ∧ iter 110 40435050401 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4492783378 ↔ P 40435050401 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 231, value 2. -/
theorem cell11_meet : iter 231 4492783378 = iter 231 40435050401 := by
  decide +kernel
/-- Cell 12 at j = 1904: u = 7331 + 1904*8192 = 15604899, B = 8988421906, arrivals 125/141. -/
theorem cell12_arrivals :
    iter 125 8988421906 = 1 ∧ iter 141 80895797153 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8988421906 ↔ P 80895797153 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 140, value 2. -/
theorem cell12_meet : iter 140 8988421906 = iter 140 80895797153 := by
  decide +kernel
/-- Cell 13 at j = 1904: u = 3235 + 1904*16384 = 31198371, B = 17970261778, arrivals 215/126. -/
theorem cell13_arrivals :
    iter 215 17970261778 = 1 ∧ iter 126 161732356001 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17970261778 ↔ P 161732356001 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 17970261778 ≠ iter k 161732356001 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1904: u = 11427 + 1904*32768 = 62401699, B = 35943378706, arrivals 235/235. -/
theorem cell14_arrivals :
    iter 235 35943378706 = 1 ∧ iter 235 323490408353 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35943378706 ↔ P 323490408353 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 41, value 18997346. -/
theorem cell14_meet : iter 41 35943378706 = iter 41 323490408353 := by
  decide +kernel
/-- Cell 16 at j = 1904: u = 27811 + 1904*131072 = 249588899, B = 143763205906, arrivals 96/191. -/
theorem cell16_arrivals :
    iter 96 143763205906 = 1 ∧ iter 191 1293868853153 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 143763205906 ↔ P 1293868853153 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 143763205906 ≠ iter k 1293868853153 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1904: u = 224419 + 1904*262144 = 499346595, B = 287623638802, arrivals 162/162. -/
theorem cell17_arrivals :
    iter 162 287623638802 = 1 ∧ iter 162 2588612749217 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 287623638802 ↔ P 2588612749217 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 69, value 902891. -/
theorem cell17_meet : iter 69 287623638802 = iter 69 2588612749217 := by
  decide +kernel
/-- Cell 18 at j = 1904: u = 93347 + 1904*524288 = 998337699, B = 575042514706, arrivals 117/239. -/
theorem cell18_arrivals :
    iter 117 575042514706 = 1 ∧ iter 239 5175382632353 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 575042514706 ↔ P 5175382632353 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 238, value 2. -/
theorem cell18_meet : iter 238 575042514706 = iter 238 5175382632353 := by
  decide +kernel
/-- Cell 28 at j = 1904: u = 409824419 + 1904*452984832 = 862892944547, B = 497026336059154, arrivals 187/187. -/
theorem cell28_arrivals :
    iter 187 497026336059154 = 1 ∧ iter 187 4473237024532385 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 497026336059154 ↔ P 4473237024532385 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 120, value 5283650. -/
theorem cell28_meet : iter 120 497026336059154 = iter 120 4473237024532385 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 1904: [1, 5, 9, 13, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4387474 ≠ iter k 39487265 ∧
    iter k 70190866 ≠ iter k 631717793 ∧
    iter k 1123413778 ≠ iter k 10110724001 ∧
    iter k 17970261778 ≠ iter k 161732356001 ∧
    iter k 143763205906 ≠ iter k 1293868853153 :=
  ⟨cell1_never_meet k, cell5_never_meet k, cell9_never_meet k, cell13_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ1904
