set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 534.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 534, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 534 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 534.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ534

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










/-- Cell 0 at j = 534: u = 0 + 534*2 = 1068, B = 615250, arrivals 59/243. -/
theorem cell0_arrivals :
    iter 59 615250 = 1 ∧ iter 243 5537249 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 615250 ↔ P 5537249 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 242, value 2. -/
theorem cell0_meet : iter 242 615250 = iter 242 5537249 := by
  decide +kernel
/-- Cell 1 at j = 534: u = 1 + 534*4 = 2137, B = 1230994, arrivals 152/152. -/
theorem cell1_arrivals :
    iter 152 1230994 = 1 ∧ iter 152 11078945 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1230994 ↔ P 11078945 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 16, value 123239. -/
theorem cell1_meet : iter 16 1230994 = iter 16 11078945 := by
  decide +kernel
/-- Cell 2 at j = 534: u = 7 + 534*8 = 4279, B = 2464786, arrivals 107/96. -/
theorem cell2_arrivals :
    iter 107 2464786 = 1 ∧ iter 96 22183073 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2464786 ↔ P 22183073 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 2464786 ≠ iter k 22183073 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 534: u = 11 + 534*16 = 8555, B = 4927762, arrivals 59/200. -/
theorem cell3_arrivals :
    iter 59 4927762 = 1 ∧ iter 200 44349857 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4927762 ↔ P 44349857 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 4927762 ≠ iter k 44349857 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 534: u = 19 + 534*32 = 17107, B = 9853714, arrivals 71/109. -/
theorem cell4_arrivals :
    iter 71 9853714 = 1 ∧ iter 109 88683425 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9853714 ↔ P 88683425 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 108, value 2. -/
theorem cell4_meet : iter 108 9853714 = iter 108 88683425 := by
  decide +kernel
/-- Cell 5 at j = 534: u = 3 + 534*64 = 34179, B = 19687186, arrivals 156/91. -/
theorem cell5_arrivals :
    iter 156 19687186 = 1 ∧ iter 91 177184673 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19687186 ↔ P 177184673 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 19687186 ≠ iter k 177184673 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 534: u = 99 + 534*128 = 68451, B = 39427858, arrivals 130/176. -/
theorem cell6_arrivals :
    iter 130 39427858 = 1 ∧ iter 176 354850721 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39427858 ↔ P 354850721 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 175, value 2. -/
theorem cell6_meet : iter 175 39427858 = iter 175 354850721 := by
  decide +kernel
/-- Cell 7 at j = 534: u = 35 + 534*256 = 136739, B = 78761746, arrivals 115/115. -/
theorem cell7_arrivals :
    iter 115 78761746 = 1 ∧ iter 115 708855713 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 78761746 ↔ P 708855713 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 87, value 1505. -/
theorem cell7_meet : iter 87 78761746 = iter 87 708855713 := by
  decide +kernel
/-- Cell 8 at j = 534: u = 419 + 534*512 = 273827, B = 157724434, arrivals 243/113. -/
theorem cell8_arrivals :
    iter 243 157724434 = 1 ∧ iter 113 1419519905 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 157724434 ↔ P 1419519905 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 242, value 2. -/
theorem cell8_meet : iter 242 157724434 = iter 242 1419519905 := by
  decide +kernel
/-- Cell 9 at j = 534: u = 675 + 534*1024 = 547491, B = 315354898, arrivals 141/309. -/
theorem cell9_arrivals :
    iter 141 315354898 = 1 ∧ iter 309 2838194081 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 315354898 ↔ P 2838194081 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 308, value 2. -/
theorem cell9_meet : iter 308 315354898 = iter 308 2838194081 := by
  decide +kernel
/-- Cell 10 at j = 534: u = 163 + 534*2048 = 1093795, B = 630026002, arrivals 142/69. -/
theorem cell10_arrivals :
    iter 142 630026002 = 1 ∧ iter 69 5670234017 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 630026002 ↔ P 5670234017 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 630026002 ≠ iter k 5670234017 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 534: u = 1187 + 534*4096 = 2188451, B = 1260547858, arrivals 105/162. -/
theorem cell11_arrivals :
    iter 105 1260547858 = 1 ∧ iter 162 11344930721 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1260547858 ↔ P 11344930721 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 1260547858 ≠ iter k 11344930721 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 534: u = 7331 + 534*8192 = 4381859, B = 2523950866, arrivals 120/136. -/
theorem cell12_arrivals :
    iter 120 2523950866 = 1 ∧ iter 136 22715557793 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2523950866 ↔ P 22715557793 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 135, value 2. -/
theorem cell12_meet : iter 135 2523950866 = iter 135 22715557793 := by
  decide +kernel
/-- Cell 13 at j = 534: u = 3235 + 534*16384 = 8752291, B = 5041319698, arrivals 121/121. -/
theorem cell13_arrivals :
    iter 121 5041319698 = 1 ∧ iter 121 45371877281 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5041319698 ↔ P 45371877281 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 40, value 47961281. -/
theorem cell13_meet : iter 40 5041319698 = iter 40 45371877281 := by
  decide +kernel
/-- Cell 14 at j = 534: u = 11427 + 534*32768 = 17509539, B = 10085494546, arrivals 230/211. -/
theorem cell14_arrivals :
    iter 230 10085494546 = 1 ∧ iter 211 90769450913 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10085494546 ↔ P 90769450913 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 10085494546 ≠ iter k 90769450913 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 534: u = 27811 + 534*131072 = 70020259, B = 40331669266, arrivals 124/124. -/
theorem cell16_arrivals :
    iter 124 40331669266 = 1 ∧ iter 124 362985023393 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 40331669266 ↔ P 362985023393 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 96, value 1505. -/
theorem cell16_meet : iter 96 40331669266 = iter 96 362985023393 := by
  decide +kernel
/-- Cell 17 at j = 534: u = 224419 + 534*262144 = 140209315, B = 80760565522, arrivals 149/252. -/
theorem cell17_arrivals :
    iter 149 80760565522 = 1 ∧ iter 252 726845089697 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 80760565522 ↔ P 726845089697 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 80760565522 ≠ iter k 726845089697 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 534: u = 93347 + 534*524288 = 280063139, B = 161316368146, arrivals 126/161. -/
theorem cell18_arrivals :
    iter 126 161316368146 = 1 ∧ iter 161 1451847313313 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 161316368146 ↔ P 1451847313313 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 161316368146 ≠ iter k 1451847313313 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 534: u = 409824419 + 534*452984832 = 242303724707, B = 139566945431314, arrivals 247/185. -/
theorem cell28_arrivals :
    iter 247 139566945431314 = 1 ∧ iter 185 1256102508881825 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 139566945431314 ↔ P 1256102508881825 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 246, value 2. -/
theorem cell28_meet : iter 246 139566945431314 = iter 246 1256102508881825 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 534: [2, 3, 5, 10, 11, 14, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2464786 ≠ iter k 22183073 ∧
    iter k 4927762 ≠ iter k 44349857 ∧
    iter k 19687186 ≠ iter k 177184673 ∧
    iter k 630026002 ≠ iter k 5670234017 ∧
    iter k 1260547858 ≠ iter k 11344930721 ∧
    iter k 10085494546 ≠ iter k 90769450913 ∧
    iter k 80760565522 ≠ iter k 726845089697 ∧
    iter k 161316368146 ≠ iter k 1451847313313 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell5_never_meet k, cell10_never_meet k, cell11_never_meet k, cell14_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ534
