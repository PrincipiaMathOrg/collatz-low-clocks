set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 50.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 50, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 50 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 50.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ50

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










/-- Cell 0 at j = 50: u = 0 + 50*2 = 100, B = 57682, arrivals 103/119. -/
theorem cell0_arrivals :
    iter 103 57682 = 1 ∧ iter 119 519137 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 57682 ↔ P 519137 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 118, value 2. -/
theorem cell0_meet : iter 118 57682 = iter 118 519137 := by
  decide +kernel
/-- Cell 1 at j = 50: u = 1 + 50*4 = 201, B = 115858, arrivals 36/147. -/
theorem cell1_arrivals :
    iter 36 115858 = 1 ∧ iter 147 1042721 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 115858 ↔ P 1042721 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 115858 ≠ iter k 1042721 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 50: u = 7 + 50*8 = 407, B = 234514, arrivals 110/72. -/
theorem cell2_arrivals :
    iter 110 234514 = 1 ∧ iter 72 2110625 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 234514 ↔ P 2110625 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 109, value 2. -/
theorem cell2_meet : iter 109 234514 = iter 109 2110625 := by
  decide +kernel
/-- Cell 3 at j = 50: u = 11 + 50*16 = 811, B = 467218, arrivals 65/119. -/
theorem cell3_arrivals :
    iter 65 467218 = 1 ∧ iter 119 4204961 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 467218 ↔ P 4204961 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 118, value 2. -/
theorem cell3_meet : iter 118 467218 = iter 118 4204961 := by
  decide +kernel
/-- Cell 4 at j = 50: u = 19 + 50*32 = 1619, B = 932626, arrivals 74/93. -/
theorem cell4_arrivals :
    iter 74 932626 = 1 ∧ iter 93 8393633 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 932626 ↔ P 8393633 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 932626 ≠ iter k 8393633 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 50: u = 3 + 50*64 = 3203, B = 1845010, arrivals 59/59. -/
theorem cell5_arrivals :
    iter 59 1845010 = 1 ∧ iter 59 16605089 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1845010 ↔ P 16605089 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 28, value 98624. -/
theorem cell5_meet : iter 28 1845010 = iter 28 16605089 := by
  decide +kernel
/-- Cell 6 at j = 50: u = 99 + 50*128 = 6499, B = 3743506, arrivals 106/106. -/
theorem cell6_arrivals :
    iter 106 3743506 = 1 ∧ iter 106 33691553 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3743506 ↔ P 33691553 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 38, value 427376. -/
theorem cell6_meet : iter 38 3743506 = iter 38 33691553 := by
  decide +kernel
/-- Cell 7 at j = 50: u = 35 + 50*256 = 12835, B = 7393042, arrivals 126/126. -/
theorem cell7_arrivals :
    iter 126 7393042 = 1 ∧ iter 126 66537377 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7393042 ↔ P 66537377 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 49, value 3710. -/
theorem cell7_meet : iter 49 7393042 = iter 49 66537377 := by
  decide +kernel
/-- Cell 8 at j = 50: u = 419 + 50*512 = 26019, B = 14987026, arrivals 92/92. -/
theorem cell8_arrivals :
    iter 92 14987026 = 1 ∧ iter 92 134883233 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14987026 ↔ P 134883233 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 2531918. -/
theorem cell8_meet : iter 20 14987026 = iter 20 134883233 := by
  decide +kernel
/-- Cell 9 at j = 50: u = 675 + 50*1024 = 51875, B = 29880082, arrivals 71/71. -/
theorem cell9_arrivals :
    iter 71 29880082 = 1 ∧ iter 71 268920737 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29880082 ↔ P 268920737 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 32, value 299477. -/
theorem cell9_meet : iter 32 29880082 = iter 32 268920737 := by
  decide +kernel
/-- Cell 10 at j = 50: u = 163 + 50*2048 = 102563, B = 59076370, arrivals 110/156. -/
theorem cell10_arrivals :
    iter 110 59076370 = 1 ∧ iter 156 531687329 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 59076370 ↔ P 531687329 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 155, value 2. -/
theorem cell10_meet : iter 155 59076370 = iter 155 531687329 := by
  decide +kernel
/-- Cell 11 at j = 50: u = 1187 + 50*4096 = 205987, B = 118648594, arrivals 157/138. -/
theorem cell11_arrivals :
    iter 157 118648594 = 1 ∧ iter 138 1067837345 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 118648594 ↔ P 1067837345 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 118648594 ≠ iter k 1067837345 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 50: u = 7331 + 50*8192 = 416931, B = 240152338, arrivals 139/158. -/
theorem cell12_arrivals :
    iter 139 240152338 = 1 ∧ iter 158 2161371041 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 240152338 ↔ P 2161371041 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 240152338 ≠ iter k 2161371041 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 50: u = 3235 + 50*16384 = 822435, B = 473722642, arrivals 167/205. -/
theorem cell13_arrivals :
    iter 167 473722642 = 1 ∧ iter 205 4263503777 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 473722642 ↔ P 4263503777 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 204, value 2. -/
theorem cell13_meet : iter 204 473722642 = iter 204 4263503777 := by
  decide +kernel
/-- Cell 14 at j = 50: u = 11427 + 50*32768 = 1649827, B = 950300434, arrivals 187/122. -/
theorem cell14_arrivals :
    iter 187 950300434 = 1 ∧ iter 122 8552703905 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 950300434 ↔ P 8552703905 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 950300434 ≠ iter k 8552703905 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 50: u = 27811 + 50*131072 = 6581411, B = 3790892818, arrivals 143/162. -/
theorem cell16_arrivals :
    iter 143 3790892818 = 1 ∧ iter 162 34118035361 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3790892818 ↔ P 34118035361 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 3790892818 ≠ iter k 34118035361 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 50: u = 224419 + 50*262144 = 13331619, B = 7679012626, arrivals 117/182. -/
theorem cell17_arrivals :
    iter 117 7679012626 = 1 ∧ iter 182 69111113633 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7679012626 ↔ P 69111113633 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 7679012626 ≠ iter k 69111113633 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 50: u = 93347 + 50*524288 = 26307747, B = 15153262354, arrivals 107/248. -/
theorem cell18_arrivals :
    iter 107 15153262354 = 1 ∧ iter 248 136379361185 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15153262354 ↔ P 136379361185 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 15153262354 ≠ iter k 136379361185 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 50: u = 409824419 + 50*452984832 = 23059066019, B = 13282022027026, arrivals 158/158. -/
theorem cell28_arrivals :
    iter 158 13282022027026 = 1 ∧ iter 158 119538198243233 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13282022027026 ↔ P 119538198243233 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 78, value 534287144. -/
theorem cell28_meet : iter 78 13282022027026 = iter 78 119538198243233 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 50: [1, 4, 11, 12, 14, 16, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 115858 ≠ iter k 1042721 ∧
    iter k 932626 ≠ iter k 8393633 ∧
    iter k 118648594 ≠ iter k 1067837345 ∧
    iter k 240152338 ≠ iter k 2161371041 ∧
    iter k 950300434 ≠ iter k 8552703905 ∧
    iter k 3790892818 ≠ iter k 34118035361 ∧
    iter k 7679012626 ≠ iter k 69111113633 ∧
    iter k 15153262354 ≠ iter k 136379361185 :=
  ⟨cell1_never_meet k, cell4_never_meet k, cell11_never_meet k, cell12_never_meet k, cell14_never_meet k, cell16_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ50
