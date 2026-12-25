set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1257.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1257, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1257 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1257.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1257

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










/-- Cell 0 at j = 1257: u = 0 + 1257*2 = 2514, B = 1448146, arrivals 81/49. -/
theorem cell0_arrivals :
    iter 81 1448146 = 1 ∧ iter 49 13033313 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1448146 ↔ P 13033313 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 80, value 2. -/
theorem cell0_meet : iter 80 1448146 = iter 80 13033313 := by
  decide +kernel
/-- Cell 1 at j = 1257: u = 1 + 1257*4 = 5029, B = 2896786, arrivals 204/112. -/
theorem cell1_arrivals :
    iter 204 2896786 = 1 ∧ iter 112 26071073 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2896786 ↔ P 26071073 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 203, value 2. -/
theorem cell1_meet : iter 203 2896786 = iter 203 26071073 := by
  decide +kernel
/-- Cell 2 at j = 1257: u = 7 + 1257*8 = 10063, B = 5796370, arrivals 121/121. -/
theorem cell2_arrivals :
    iter 121 5796370 = 1 ∧ iter 121 52167329 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5796370 ↔ P 52167329 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 82, value 1181. -/
theorem cell2_meet : iter 82 5796370 = iter 82 52167329 := by
  decide +kernel
/-- Cell 3 at j = 1257: u = 11 + 1257*16 = 20123, B = 11590930, arrivals 84/149. -/
theorem cell3_arrivals :
    iter 84 11590930 = 1 ∧ iter 149 104318369 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11590930 ↔ P 104318369 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 11590930 ≠ iter k 104318369 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1257: u = 19 + 1257*32 = 40243, B = 23180050, arrivals 161/161. -/
theorem cell4_arrivals :
    iter 161 23180050 = 1 ∧ iter 161 208620449 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23180050 ↔ P 208620449 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 24, value 2202779. -/
theorem cell4_meet : iter 24 23180050 = iter 24 208620449 := by
  decide +kernel
/-- Cell 5 at j = 1257: u = 3 + 1257*64 = 80451, B = 46339858, arrivals 143/143. -/
theorem cell5_arrivals :
    iter 143 46339858 = 1 ∧ iter 143 417058721 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 46339858 ↔ P 417058721 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 23, value 8807267. -/
theorem cell5_meet : iter 23 46339858 = iter 23 417058721 := by
  decide +kernel
/-- Cell 6 at j = 1257: u = 99 + 1257*128 = 160995, B = 92733202, arrivals 163/144. -/
theorem cell6_arrivals :
    iter 163 92733202 = 1 ∧ iter 144 834598817 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 92733202 ↔ P 834598817 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 92733202 ≠ iter k 834598817 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1257: u = 35 + 1257*256 = 321827, B = 185372434, arrivals 164/164. -/
theorem cell7_arrivals :
    iter 164 185372434 = 1 ∧ iter 164 1668351905 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 185372434 ↔ P 1668351905 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 27837263. -/
theorem cell7_meet : iter 17 185372434 = iter 17 1668351905 := by
  decide +kernel
/-- Cell 8 at j = 1257: u = 419 + 1257*512 = 644003, B = 370945810, arrivals 89/89. -/
theorem cell8_arrivals :
    iter 89 370945810 = 1 ∧ iter 89 3338512289 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 370945810 ↔ P 3338512289 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 20889263. -/
theorem cell8_meet : iter 20 370945810 = iter 20 3338512289 := by
  decide +kernel
/-- Cell 9 at j = 1257: u = 675 + 1257*1024 = 1287843, B = 741797650, arrivals 155/155. -/
theorem cell9_arrivals :
    iter 155 741797650 = 1 ∧ iter 155 6676178849 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 741797650 ↔ P 6676178849 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 21, value 20886617. -/
theorem cell9_meet : iter 21 741797650 = iter 21 6676178849 := by
  decide +kernel
/-- Cell 10 at j = 1257: u = 163 + 1257*2048 = 2574499, B = 1482911506, arrivals 167/143. -/
theorem cell10_arrivals :
    iter 167 1482911506 = 1 ∧ iter 143 13346203553 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1482911506 ↔ P 13346203553 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 166, value 2. -/
theorem cell10_meet : iter 166 1482911506 = iter 166 13346203553 := by
  decide +kernel
/-- Cell 11 at j = 1257: u = 1187 + 1257*4096 = 5149859, B = 2966318866, arrivals 157/157. -/
theorem cell11_arrivals :
    iter 157 2966318866 = 1 ∧ iter 157 26696869793 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2966318866 ↔ P 26696869793 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 31, value 19820144. -/
theorem cell11_meet : iter 31 2966318866 = iter 31 26696869793 := by
  decide +kernel
/-- Cell 12 at j = 1257: u = 7331 + 1257*8192 = 10304675, B = 5935492882, arrivals 150/215. -/
theorem cell12_arrivals :
    iter 150 5935492882 = 1 ∧ iter 215 53419435937 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5935492882 ↔ P 53419435937 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 5935492882 ≠ iter k 53419435937 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1257: u = 3235 + 1257*16384 = 20597923, B = 11864403730, arrivals 94/132. -/
theorem cell13_arrivals :
    iter 94 11864403730 = 1 ∧ iter 132 106779633569 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11864403730 ↔ P 106779633569 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 131, value 2. -/
theorem cell13_meet : iter 131 11864403730 = iter 131 106779633569 := by
  decide +kernel
/-- Cell 14 at j = 1257: u = 11427 + 1257*32768 = 41200803, B = 23731662610, arrivals 171/133. -/
theorem cell14_arrivals :
    iter 171 23731662610 = 1 ∧ iter 133 213584963489 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23731662610 ↔ P 213584963489 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 170, value 2. -/
theorem cell14_meet : iter 170 23731662610 = iter 170 213584963489 := by
  decide +kernel
/-- Cell 16 at j = 1257: u = 27811 + 1257*131072 = 164785315, B = 94916341522, arrivals 97/173. -/
theorem cell16_arrivals :
    iter 97 94916341522 = 1 ∧ iter 173 854247073697 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 94916341522 ↔ P 854247073697 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 172, value 2. -/
theorem cell16_meet : iter 172 94916341522 = iter 172 854247073697 := by
  decide +kernel
/-- Cell 17 at j = 1257: u = 224419 + 1257*262144 = 329739427, B = 189929910034, arrivals 98/231. -/
theorem cell17_arrivals :
    iter 98 189929910034 = 1 ∧ iter 231 1709369190305 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 189929910034 ↔ P 1709369190305 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 189929910034 ≠ iter k 1709369190305 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1257: u = 93347 + 1257*524288 = 659123363, B = 379655057170, arrivals 137/137. -/
theorem cell18_arrivals :
    iter 137 379655057170 = 1 ∧ iter 137 3416895514529 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 379655057170 ↔ P 3416895514529 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 63, value 25424849. -/
theorem cell18_meet : iter 63 379655057170 = iter 63 3416895514529 := by
  decide +kernel
/-- Cell 28 at j = 1257: u = 409824419 + 1257*452984832 = 569811758243, B = 328211572748050, arrivals 191/191. -/
theorem cell28_arrivals :
    iter 191 328211572748050 = 1 ∧ iter 191 2953904154732449 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 328211572748050 ↔ P 2953904154732449 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 139, value 130988. -/
theorem cell28_meet : iter 139 328211572748050 = iter 139 2953904154732449 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 1257: [3, 6, 12, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 11590930 ≠ iter k 104318369 ∧
    iter k 92733202 ≠ iter k 834598817 ∧
    iter k 5935492882 ≠ iter k 53419435937 ∧
    iter k 189929910034 ≠ iter k 1709369190305 :=
  ⟨cell3_never_meet k, cell6_never_meet k, cell12_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ1257
