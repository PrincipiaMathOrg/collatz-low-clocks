set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2531.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2531, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2531 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2531.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2531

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










/-- Cell 0 at j = 2531: u = 0 + 2531*2 = 5062, B = 2915794, arrivals 63/147. -/
theorem cell0_arrivals :
    iter 63 2915794 = 1 ∧ iter 147 26242145 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2915794 ↔ P 26242145 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 146, value 2. -/
theorem cell0_meet : iter 146 2915794 = iter 146 26242145 := by
  decide +kernel
/-- Cell 1 at j = 2531: u = 1 + 2531*4 = 10125, B = 5832082, arrivals 121/159. -/
theorem cell1_arrivals :
    iter 121 5832082 = 1 ∧ iter 159 52488737 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5832082 ↔ P 52488737 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 158, value 2. -/
theorem cell1_meet : iter 158 5832082 = iter 158 52488737 := by
  decide +kernel
/-- Cell 2 at j = 2531: u = 7 + 2531*8 = 20255, B = 11666962, arrivals 68/68. -/
theorem cell2_arrivals :
    iter 68 11666962 = 1 ∧ iter 68 105002657 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11666962 ↔ P 105002657 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 46, value 5204. -/
theorem cell2_meet : iter 46 11666962 = iter 46 105002657 := by
  decide +kernel
/-- Cell 3 at j = 2531: u = 11 + 2531*16 = 40507, B = 23332114, arrivals 69/153. -/
theorem cell3_arrivals :
    iter 69 23332114 = 1 ∧ iter 153 209989025 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23332114 ↔ P 209989025 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 152, value 2. -/
theorem cell3_meet : iter 152 23332114 = iter 152 209989025 := by
  decide +kernel
/-- Cell 4 at j = 2531: u = 19 + 2531*32 = 81011, B = 46662418, arrivals 143/119. -/
theorem cell4_arrivals :
    iter 143 46662418 = 1 ∧ iter 119 419961761 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 46662418 ↔ P 419961761 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 142, value 2. -/
theorem cell4_meet : iter 142 46662418 = iter 142 419961761 := by
  decide +kernel
/-- Cell 5 at j = 2531: u = 3 + 2531*64 = 161987, B = 93304594, arrivals 163/98. -/
theorem cell5_arrivals :
    iter 163 93304594 = 1 ∧ iter 98 839741345 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 93304594 ↔ P 839741345 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 93304594 ≠ iter k 839741345 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2531: u = 99 + 2531*128 = 324067, B = 186662674, arrivals 183/183. -/
theorem cell6_arrivals :
    iter 183 186662674 = 1 ∧ iter 183 1679964065 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 186662674 ↔ P 1679964065 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 101, value 12845. -/
theorem cell6_meet : iter 101 186662674 = iter 101 1679964065 := by
  decide +kernel
/-- Cell 7 at j = 2531: u = 35 + 2531*256 = 647971, B = 373231378, arrivals 146/165. -/
theorem cell7_arrivals :
    iter 146 373231378 = 1 ∧ iter 165 3359082401 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 373231378 ↔ P 3359082401 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 373231378 ≠ iter k 3359082401 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 2531: u = 419 + 2531*512 = 1296291, B = 746663698, arrivals 147/185. -/
theorem cell8_arrivals :
    iter 147 746663698 = 1 ∧ iter 185 6719973281 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 746663698 ↔ P 6719973281 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 184, value 2. -/
theorem cell8_meet : iter 184 746663698 = iter 184 6719973281 := by
  decide +kernel
/-- Cell 9 at j = 2531: u = 675 + 2531*1024 = 2592419, B = 1493233426, arrivals 75/167. -/
theorem cell9_arrivals :
    iter 75 1493233426 = 1 ∧ iter 167 13439100833 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1493233426 ↔ P 13439100833 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 166, value 2. -/
theorem cell9_meet : iter 166 1493233426 = iter 166 13439100833 := by
  decide +kernel
/-- Cell 10 at j = 2531: u = 163 + 2531*2048 = 5183651, B = 2985783058, arrivals 157/206. -/
theorem cell10_arrivals :
    iter 157 2985783058 = 1 ∧ iter 206 26872047521 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2985783058 ↔ P 26872047521 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2985783058 ≠ iter k 26872047521 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2531: u = 1187 + 2531*4096 = 10368163, B = 5972061970, arrivals 126/126. -/
theorem cell11_arrivals :
    iter 126 5972061970 = 1 ∧ iter 126 53748557729 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5972061970 ↔ P 53748557729 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 70, value 759260. -/
theorem cell11_meet : iter 70 5972061970 = iter 70 53748557729 := by
  decide +kernel
/-- Cell 12 at j = 2531: u = 7331 + 2531*8192 = 20741283, B = 11946979090, arrivals 243/143. -/
theorem cell12_arrivals :
    iter 243 11946979090 = 1 ∧ iter 143 107522811809 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11946979090 ↔ P 107522811809 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 242, value 2. -/
theorem cell12_meet : iter 242 11946979090 = iter 242 107522811809 := by
  decide +kernel
/-- Cell 13 at j = 2531: u = 3235 + 2531*16384 = 41471139, B = 23887376146, arrivals 236/160. -/
theorem cell13_arrivals :
    iter 236 23887376146 = 1 ∧ iter 160 214986385313 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23887376146 ↔ P 214986385313 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 235, value 2. -/
theorem cell13_meet : iter 235 23887376146 = iter 235 214986385313 := by
  decide +kernel
/-- Cell 14 at j = 2531: u = 11427 + 2531*32768 = 82947235, B = 47777607442, arrivals 153/191. -/
theorem cell14_arrivals :
    iter 153 47777607442 = 1 ∧ iter 191 429998466977 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 47777607442 ↔ P 429998466977 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 190, value 2. -/
theorem cell14_meet : iter 190 47777607442 = iter 190 429998466977 := by
  decide +kernel
/-- Cell 16 at j = 2531: u = 27811 + 2531*131072 = 331771043, B = 191100120850, arrivals 174/174. -/
theorem cell16_arrivals :
    iter 174 191100120850 = 1 ∧ iter 174 1719901087649 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 191100120850 ↔ P 1719901087649 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 29, value 567502004. -/
theorem cell16_meet : iter 29 191100120850 = iter 29 1719901087649 := by
  decide +kernel
/-- Cell 17 at j = 2531: u = 224419 + 2531*262144 = 663710883, B = 382297468690, arrivals 305/194. -/
theorem cell17_arrivals :
    iter 305 382297468690 = 1 ∧ iter 194 3440677218209 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 382297468690 ↔ P 3440677218209 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 382297468690 ≠ iter k 3440677218209 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2531: u = 93347 + 2531*524288 = 1327066275, B = 764390174482, arrivals 157/165. -/
theorem cell18_arrivals :
    iter 157 764390174482 = 1 ∧ iter 165 6879511570337 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 764390174482 ↔ P 6879511570337 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 164, value 2. -/
theorem cell18_meet : iter 164 764390174482 = iter 164 6879511570337 := by
  decide +kernel
/-- Cell 28 at j = 2531: u = 409824419 + 2531*452984832 = 1146914434211, B = 660622714105618, arrivals 254/322. -/
theorem cell28_arrivals :
    iter 254 660622714105618 = 1 ∧ iter 322 5945604426950561 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 660622714105618 ↔ P 5945604426950561 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 321, value 2. -/
theorem cell28_meet : iter 321 660622714105618 = iter 321 5945604426950561 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 2531: [5, 7, 10, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 93304594 ≠ iter k 839741345 ∧
    iter k 373231378 ≠ iter k 3359082401 ∧
    iter k 2985783058 ≠ iter k 26872047521 ∧
    iter k 382297468690 ≠ iter k 3440677218209 :=
  ⟨cell5_never_meet k, cell7_never_meet k, cell10_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ2531
