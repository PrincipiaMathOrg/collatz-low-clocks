set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 4037.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 4037, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 4037 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 4037.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ4037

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










/-- Cell 0 at j = 4037: u = 0 + 4037*2 = 8074, B = 4650706, arrivals 146/108. -/
theorem cell0_arrivals :
    iter 146 4650706 = 1 ∧ iter 108 41856353 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4650706 ↔ P 41856353 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 145, value 2. -/
theorem cell0_meet : iter 145 4650706 = iter 145 41856353 := by
  decide +kernel
/-- Cell 1 at j = 4037: u = 1 + 4037*4 = 16149, B = 9301906, arrivals 136/212. -/
theorem cell1_arrivals :
    iter 136 9301906 = 1 ∧ iter 212 83717153 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9301906 ↔ P 83717153 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 211, value 2. -/
theorem cell1_meet : iter 211 9301906 = iter 211 83717153 := by
  decide +kernel
/-- Cell 2 at j = 4037: u = 7 + 4037*8 = 32303, B = 18606610, arrivals 72/110. -/
theorem cell2_arrivals :
    iter 72 18606610 = 1 ∧ iter 110 167459489 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18606610 ↔ P 167459489 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 109, value 2. -/
theorem cell2_meet : iter 109 18606610 = iter 109 167459489 := by
  decide +kernel
/-- Cell 3 at j = 4037: u = 11 + 4037*16 = 64603, B = 37211410, arrivals 111/111. -/
theorem cell3_arrivals :
    iter 111 37211410 = 1 ∧ iter 111 334902689 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37211410 ↔ P 334902689 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 27, value 11934560. -/
theorem cell3_meet : iter 27 37211410 = iter 27 334902689 := by
  decide +kernel
/-- Cell 4 at j = 4037: u = 19 + 4037*32 = 129203, B = 74421010, arrivals 77/77. -/
theorem cell4_arrivals :
    iter 77 74421010 = 1 ∧ iter 77 669789089 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 74421010 ↔ P 669789089 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 55, value 15752. -/
theorem cell4_meet : iter 55 74421010 = iter 55 669789089 := by
  decide +kernel
/-- Cell 5 at j = 4037: u = 3 + 4037*64 = 258371, B = 148821778, arrivals 132/140. -/
theorem cell5_arrivals :
    iter 132 148821778 = 1 ∧ iter 140 1339396001 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 148821778 ↔ P 1339396001 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 139, value 2. -/
theorem cell5_meet : iter 139 148821778 = iter 139 1339396001 := by
  decide +kernel
/-- Cell 6 at j = 4037: u = 99 + 4037*128 = 516835, B = 297697042, arrivals 217/114. -/
theorem cell6_arrivals :
    iter 217 297697042 = 1 ∧ iter 114 2679273377 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 297697042 ↔ P 2679273377 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 297697042 ≠ iter k 2679273377 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 4037: u = 35 + 4037*256 = 1033507, B = 595300114, arrivals 142/229. -/
theorem cell7_arrivals :
    iter 142 595300114 = 1 ∧ iter 229 5357701025 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 595300114 ↔ P 5357701025 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 595300114 ≠ iter k 5357701025 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 4037: u = 419 + 4037*512 = 2067363, B = 1190801170, arrivals 127/116. -/
theorem cell8_arrivals :
    iter 127 1190801170 = 1 ∧ iter 116 10717210529 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1190801170 ↔ P 10717210529 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 1190801170 ≠ iter k 10717210529 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 4037: u = 675 + 4037*1024 = 4134563, B = 2381508370, arrivals 117/117. -/
theorem cell9_arrivals :
    iter 117 2381508370 = 1 ∧ iter 117 21433575329 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2381508370 ↔ P 21433575329 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 82, value 17963. -/
theorem cell9_meet : iter 82 2381508370 = iter 82 21433575329 := by
  decide +kernel
/-- Cell 10 at j = 4037: u = 163 + 4037*2048 = 8267939, B = 4762332946, arrivals 118/221. -/
theorem cell10_arrivals :
    iter 118 4762332946 = 1 ∧ iter 221 42860996513 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4762332946 ↔ P 42860996513 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4762332946 ≠ iter k 42860996513 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 4037: u = 1187 + 4037*4096 = 16536739, B = 9525161746, arrivals 268/157. -/
theorem cell11_arrivals :
    iter 268 9525161746 = 1 ∧ iter 157 85726455713 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9525161746 ↔ P 85726455713 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 9525161746 ≠ iter k 85726455713 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 4037: u = 7331 + 4037*8192 = 33078435, B = 19053178642, arrivals 120/315. -/
theorem cell12_arrivals :
    iter 120 19053178642 = 1 ∧ iter 315 171478607777 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19053178642 ↔ P 171478607777 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 19053178642 ≠ iter k 171478607777 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 4037: u = 3235 + 4037*16384 = 66145443, B = 38099775250, arrivals 205/86. -/
theorem cell13_arrivals :
    iter 205 38099775250 = 1 ∧ iter 86 342897977249 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38099775250 ↔ P 342897977249 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 38099775250 ≠ iter k 342897977249 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 4037: u = 11427 + 4037*32768 = 132295843, B = 76202405650, arrivals 225/206. -/
theorem cell14_arrivals :
    iter 225 76202405650 = 1 ∧ iter 206 685821650849 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 76202405650 ↔ P 685821650849 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 76202405650 ≠ iter k 685821650849 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 4037: u = 27811 + 4037*131072 = 529165475, B = 304799313682, arrivals 124/124. -/
theorem cell16_arrivals :
    iter 124 304799313682 = 1 ∧ iter 124 2743193823137 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 304799313682 ↔ P 2743193823137 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 61, value 3023984. -/
theorem cell16_meet : iter 61 304799313682 = iter 61 2743193823137 := by
  decide +kernel
/-- Cell 17 at j = 4037: u = 224419 + 4037*262144 = 1058499747, B = 609695854354, arrivals 87/209. -/
theorem cell17_arrivals :
    iter 87 609695854354 = 1 ∧ iter 209 5487262689185 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 609695854354 ↔ P 5487262689185 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 208, value 2. -/
theorem cell17_meet : iter 208 609695854354 = iter 208 5487262689185 := by
  decide +kernel
/-- Cell 18 at j = 4037: u = 93347 + 4037*524288 = 2116644003, B = 1219186945810, arrivals 275/275. -/
theorem cell18_arrivals :
    iter 275 1219186945810 = 1 ∧ iter 275 10972682512289 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1219186945810 ↔ P 10972682512289 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 52, value 688118372. -/
theorem cell18_meet : iter 52 1219186945810 = iter 52 10972682512289 := by
  decide +kernel
/-- Cell 28 at j = 4037: u = 409824419 + 4037*452984832 = 1829109591203, B = 1053567124533010, arrivals 234/272. -/
theorem cell28_arrivals :
    iter 234 1053567124533010 = 1 ∧ iter 272 9482104120797089 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1053567124533010 ↔ P 9482104120797089 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 271, value 2. -/
theorem cell28_meet : iter 271 1053567124533010 = iter 271 9482104120797089 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 4037: [6, 7, 8, 10, 11, 12, 13, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 297697042 ≠ iter k 2679273377 ∧
    iter k 595300114 ≠ iter k 5357701025 ∧
    iter k 1190801170 ≠ iter k 10717210529 ∧
    iter k 4762332946 ≠ iter k 42860996513 ∧
    iter k 9525161746 ≠ iter k 85726455713 ∧
    iter k 19053178642 ≠ iter k 171478607777 ∧
    iter k 38099775250 ≠ iter k 342897977249 ∧
    iter k 76202405650 ≠ iter k 685821650849 :=
  ⟨cell6_never_meet k, cell7_never_meet k, cell8_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ4037
