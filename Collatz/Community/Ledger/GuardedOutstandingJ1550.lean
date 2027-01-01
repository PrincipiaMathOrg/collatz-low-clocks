set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1550.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1550, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1550 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1550.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1550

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










/-- Cell 0 at j = 1550: u = 0 + 1550*2 = 3100, B = 1785682, arrivals 170/67. -/
theorem cell0_arrivals :
    iter 170 1785682 = 1 ∧ iter 67 16071137 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1785682 ↔ P 16071137 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1785682 ≠ iter k 16071137 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1550: u = 1 + 1550*4 = 6201, B = 3571858, arrivals 114/68. -/
theorem cell1_arrivals :
    iter 114 3571858 = 1 ∧ iter 68 32146721 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3571858 ↔ P 32146721 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 113, value 2. -/
theorem cell1_meet : iter 113 3571858 = iter 113 32146721 := by
  decide +kernel
/-- Cell 2 at j = 1550: u = 7 + 1550*8 = 12407, B = 7146514, arrivals 126/115. -/
theorem cell2_arrivals :
    iter 126 7146514 = 1 ∧ iter 115 64318625 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7146514 ↔ P 64318625 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 7146514 ≠ iter k 64318625 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1550: u = 11 + 1550*16 = 24811, B = 14291218, arrivals 173/165. -/
theorem cell3_arrivals :
    iter 173 14291218 = 1 ∧ iter 165 128620961 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14291218 ↔ P 128620961 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 172, value 2. -/
theorem cell3_meet : iter 172 14291218 = iter 172 128620961 := by
  decide +kernel
/-- Cell 4 at j = 1550: u = 19 + 1550*32 = 49619, B = 28580626, arrivals 155/101. -/
theorem cell4_arrivals :
    iter 155 28580626 = 1 ∧ iter 101 257225633 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28580626 ↔ P 257225633 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 154, value 2. -/
theorem cell4_meet : iter 154 28580626 = iter 154 257225633 := by
  decide +kernel
/-- Cell 5 at j = 1550: u = 3 + 1550*64 = 99203, B = 57141010, arrivals 175/175. -/
theorem cell5_arrivals :
    iter 175 57141010 = 1 ∧ iter 175 514269089 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 57141010 ↔ P 514269089 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 33, value 7731470. -/
theorem cell5_meet : iter 33 57141010 = iter 33 514269089 := by
  decide +kernel
/-- Cell 6 at j = 1550: u = 99 + 1550*128 = 198499, B = 114335506, arrivals 103/168. -/
theorem cell6_arrivals :
    iter 103 114335506 = 1 ∧ iter 168 1029019553 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 114335506 ↔ P 1029019553 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 114335506 ≠ iter k 1029019553 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1550: u = 35 + 1550*256 = 396835, B = 228577042, arrivals 131/120. -/
theorem cell7_arrivals :
    iter 131 228577042 = 1 ∧ iter 120 2057193377 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 228577042 ↔ P 2057193377 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 228577042 ≠ iter k 2057193377 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 1550: u = 419 + 1550*512 = 794019, B = 457355026, arrivals 121/121. -/
theorem cell8_arrivals :
    iter 121 457355026 = 1 ∧ iter 121 4116195233 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 457355026 ↔ P 4116195233 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 51510539. -/
theorem cell8_meet : iter 19 457355026 = iter 19 4116195233 := by
  decide +kernel
/-- Cell 9 at j = 1550: u = 675 + 1550*1024 = 1587875, B = 914616082, arrivals 217/122. -/
theorem cell9_arrivals :
    iter 217 914616082 = 1 ∧ iter 122 8231544737 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 914616082 ↔ P 8231544737 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 914616082 ≠ iter k 8231544737 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1550: u = 163 + 1550*2048 = 3174563, B = 1828548370, arrivals 180/180. -/
theorem cell10_arrivals :
    iter 180 1828548370 = 1 ∧ iter 180 16456935329 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1828548370 ↔ P 16456935329 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 84, value 3449. -/
theorem cell10_meet : iter 84 1828548370 = iter 84 16456935329 := by
  decide +kernel
/-- Cell 11 at j = 1550: u = 1187 + 1550*4096 = 6349987, B = 3657592594, arrivals 143/143. -/
theorem cell11_arrivals :
    iter 143 3657592594 = 1 ∧ iter 143 32918333345 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3657592594 ↔ P 32918333345 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 100, value 55928. -/
theorem cell11_meet : iter 100 3657592594 = iter 100 32918333345 := by
  decide +kernel
/-- Cell 12 at j = 1550: u = 7331 + 1550*8192 = 12704931, B = 7318040338, arrivals 136/239. -/
theorem cell12_arrivals :
    iter 136 7318040338 = 1 ∧ iter 239 65862363041 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7318040338 ↔ P 65862363041 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 7318040338 ≠ iter k 65862363041 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1550: u = 3235 + 1550*16384 = 25398435, B = 14629498642, arrivals 194/194. -/
theorem cell13_arrivals :
    iter 194 14629498642 = 1 ∧ iter 194 131665487777 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14629498642 ↔ P 131665487777 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 55, value 83602127. -/
theorem cell13_meet : iter 55 14629498642 = iter 55 131665487777 := by
  decide +kernel
/-- Cell 14 at j = 1550: u = 11427 + 1550*32768 = 50801827, B = 29261852434, arrivals 81/127. -/
theorem cell14_arrivals :
    iter 81 29261852434 = 1 ∧ iter 127 263356671905 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29261852434 ↔ P 263356671905 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 126, value 2. -/
theorem cell14_meet : iter 126 29261852434 = iter 126 263356671905 := by
  decide +kernel
/-- Cell 16 at j = 1550: u = 27811 + 1550*131072 = 203189411, B = 117037100818, arrivals 186/167. -/
theorem cell16_arrivals :
    iter 186 117037100818 = 1 ∧ iter 167 1053333907361 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 117037100818 ↔ P 1053333907361 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 117037100818 ≠ iter k 1053333907361 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1550: u = 224419 + 1550*262144 = 406547619, B = 234171428626, arrivals 141/187. -/
theorem cell17_arrivals :
    iter 141 234171428626 = 1 ∧ iter 187 2107542857633 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 234171428626 ↔ P 2107542857633 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 186, value 2. -/
theorem cell17_meet : iter 186 234171428626 = iter 186 2107542857633 := by
  decide +kernel
/-- Cell 18 at j = 1550: u = 93347 + 1550*524288 = 812739747, B = 468138094354, arrivals 188/188. -/
theorem cell18_arrivals :
    iter 188 468138094354 = 1 ∧ iter 188 4213242849185 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 468138094354 ↔ P 4213242849185 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 97, value 8729. -/
theorem cell18_meet : iter 97 468138094354 = iter 97 4213242849185 := by
  decide +kernel
/-- Cell 28 at j = 1550: u = 409824419 + 1550*452984832 = 702536314019, B = 404660916875026, arrivals 250/250. -/
theorem cell28_arrivals :
    iter 250 404660916875026 = 1 ∧ iter 250 3641948251875233 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 404660916875026 ↔ P 3641948251875233 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 156, value 72758. -/
theorem cell28_meet : iter 156 404660916875026 = iter 156 3641948251875233 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 1550: [0, 2, 6, 7, 9, 12, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1785682 ≠ iter k 16071137 ∧
    iter k 7146514 ≠ iter k 64318625 ∧
    iter k 114335506 ≠ iter k 1029019553 ∧
    iter k 228577042 ≠ iter k 2057193377 ∧
    iter k 914616082 ≠ iter k 8231544737 ∧
    iter k 7318040338 ≠ iter k 65862363041 ∧
    iter k 117037100818 ≠ iter k 1053333907361 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell6_never_meet k, cell7_never_meet k, cell9_never_meet k, cell12_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ1550
