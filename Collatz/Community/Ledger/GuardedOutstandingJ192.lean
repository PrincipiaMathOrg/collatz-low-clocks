set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 192.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 192, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 192 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 192.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ192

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










/-- Cell 0 at j = 192: u = 0 + 192*2 = 384, B = 221266, arrivals 186/186. -/
theorem cell0_arrivals :
    iter 186 221266 = 1 ∧ iter 186 1991393 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 221266 ↔ P 1991393 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 101, value 1235. -/
theorem cell0_meet : iter 101 221266 = iter 101 1991393 := by
  decide +kernel
/-- Cell 1 at j = 192: u = 1 + 192*4 = 769, B = 443026, arrivals 149/149. -/
theorem cell1_arrivals :
    iter 149 443026 = 1 ∧ iter 149 3987233 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 443026 ↔ P 3987233 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 33, value 6662. -/
theorem cell1_meet : iter 33 443026 = iter 33 3987233 := by
  decide +kernel
/-- Cell 2 at j = 192: u = 7 + 192*8 = 1543, B = 888850, arrivals 169/96. -/
theorem cell2_arrivals :
    iter 169 888850 = 1 ∧ iter 96 7999649 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 888850 ↔ P 7999649 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 888850 ≠ iter k 7999649 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 192: u = 11 + 192*16 = 3083, B = 1775890, arrivals 81/59. -/
theorem cell3_arrivals :
    iter 81 1775890 = 1 ∧ iter 59 15983009 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1775890 ↔ P 15983009 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 80, value 2. -/
theorem cell3_meet : iter 80 1775890 = iter 80 15983009 := by
  decide +kernel
/-- Cell 4 at j = 192: u = 19 + 192*32 = 6163, B = 3549970, arrivals 144/182. -/
theorem cell4_arrivals :
    iter 144 3549970 = 1 ∧ iter 182 31949729 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3549970 ↔ P 31949729 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 181, value 2. -/
theorem cell4_meet : iter 181 3549970 = iter 181 31949729 := by
  decide +kernel
/-- Cell 5 at j = 192: u = 3 + 192*64 = 12291, B = 7079698, arrivals 126/126. -/
theorem cell5_arrivals :
    iter 126 7079698 = 1 ∧ iter 126 63717281 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7079698 ↔ P 63717281 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 19, value 797366. -/
theorem cell5_meet : iter 19 7079698 = iter 19 63717281 := by
  decide +kernel
/-- Cell 6 at j = 192: u = 99 + 192*128 = 24675, B = 14212882, arrivals 146/89. -/
theorem cell6_arrivals :
    iter 146 14212882 = 1 ∧ iter 89 127915937 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14212882 ↔ P 127915937 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 14212882 ≠ iter k 127915937 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 192: u = 35 + 192*256 = 49187, B = 28331794, arrivals 90/90. -/
theorem cell7_arrivals :
    iter 90 28331794 = 1 ∧ iter 90 254986145 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28331794 ↔ P 254986145 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 2836379. -/
theorem cell7_meet : iter 16 28331794 = iter 16 254986145 := by
  decide +kernel
/-- Cell 8 at j = 192: u = 419 + 192*512 = 98723, B = 56864530, arrivals 102/102. -/
theorem cell8_arrivals :
    iter 102 56864530 = 1 ∧ iter 102 511780769 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 56864530 ↔ P 511780769 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 4269656. -/
theorem cell8_meet : iter 18 56864530 = iter 18 511780769 := by
  decide +kernel
/-- Cell 9 at j = 192: u = 675 + 192*1024 = 197283, B = 113635090, arrivals 111/176. -/
theorem cell9_arrivals :
    iter 111 113635090 = 1 ∧ iter 176 1022715809 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 113635090 ↔ P 1022715809 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 113635090 ≠ iter k 1022715809 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 192: u = 163 + 192*2048 = 393379, B = 226586386, arrivals 74/188. -/
theorem cell10_arrivals :
    iter 74 226586386 = 1 ∧ iter 188 2039277473 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 226586386 ↔ P 2039277473 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 187, value 2. -/
theorem cell10_meet : iter 187 226586386 = iter 187 2039277473 := by
  decide +kernel
/-- Cell 11 at j = 192: u = 1187 + 192*4096 = 787619, B = 453668626, arrivals 173/124. -/
theorem cell11_arrivals :
    iter 173 453668626 = 1 ∧ iter 124 4083017633 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 453668626 ↔ P 4083017633 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 453668626 ≠ iter k 4083017633 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 192: u = 7331 + 192*8192 = 1580195, B = 910192402, arrivals 106/160. -/
theorem cell12_arrivals :
    iter 106 910192402 = 1 ∧ iter 160 8191731617 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 910192402 ↔ P 8191731617 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 159, value 2. -/
theorem cell12_meet : iter 159 910192402 = iter 159 8191731617 := by
  decide +kernel
/-- Cell 13 at j = 192: u = 3235 + 192*16384 = 3148963, B = 1813802770, arrivals 180/123. -/
theorem cell13_arrivals :
    iter 180 1813802770 = 1 ∧ iter 123 16324224929 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1813802770 ↔ P 16324224929 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 1813802770 ≠ iter k 16324224929 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 192: u = 11427 + 192*32768 = 6302883, B = 3630460690, arrivals 97/162. -/
theorem cell14_arrivals :
    iter 97 3630460690 = 1 ∧ iter 162 32674146209 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3630460690 ↔ P 32674146209 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 3630460690 ≠ iter k 32674146209 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 192: u = 27811 + 192*131072 = 25193635, B = 14511533842, arrivals 110/202. -/
theorem cell16_arrivals :
    iter 110 14511533842 = 1 ∧ iter 202 130603804577 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14511533842 ↔ P 130603804577 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 201, value 2. -/
theorem cell16_meet : iter 201 14511533842 = iter 201 130603804577 := by
  decide +kernel
/-- Cell 17 at j = 192: u = 224419 + 192*262144 = 50556067, B = 29120294674, arrivals 111/184. -/
theorem cell17_arrivals :
    iter 111 29120294674 = 1 ∧ iter 184 262082652065 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29120294674 ↔ P 262082652065 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 29120294674 ≠ iter k 262082652065 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 192: u = 93347 + 192*524288 = 100756643, B = 58035826450, arrivals 185/185. -/
theorem cell18_arrivals :
    iter 185 58035826450 = 1 ∧ iter 185 522322438049 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 58035826450 ↔ P 522322438049 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 89, value 3422. -/
theorem cell18_meet : iter 89 58035826450 = iter 89 522322438049 := by
  decide +kernel
/-- Cell 28 at j = 192: u = 409824419 + 192*452984832 = 87382912163, B = 50332557405970, arrivals 274/274. -/
theorem cell28_arrivals :
    iter 274 50332557405970 = 1 ∧ iter 274 452993016653729 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 50332557405970 ↔ P 452993016653729 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 155, value 54299. -/
theorem cell28_meet : iter 155 50332557405970 = iter 155 452993016653729 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 192: [2, 6, 9, 11, 13, 14, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 888850 ≠ iter k 7999649 ∧
    iter k 14212882 ≠ iter k 127915937 ∧
    iter k 113635090 ≠ iter k 1022715809 ∧
    iter k 453668626 ≠ iter k 4083017633 ∧
    iter k 1813802770 ≠ iter k 16324224929 ∧
    iter k 3630460690 ≠ iter k 32674146209 ∧
    iter k 29120294674 ≠ iter k 262082652065 :=
  ⟨cell2_never_meet k, cell6_never_meet k, cell9_never_meet k, cell11_never_meet k, cell13_never_meet k, cell14_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ192
