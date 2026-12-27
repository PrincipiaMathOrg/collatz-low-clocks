set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1400.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1400, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1400 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1400.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1400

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










/-- Cell 0 at j = 1400: u = 0 + 1400*2 = 2800, B = 1612882, arrivals 127/89. -/
theorem cell0_arrivals :
    iter 127 1612882 = 1 ∧ iter 89 14515937 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1612882 ↔ P 14515937 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 126, value 2. -/
theorem cell0_meet : iter 126 1612882 = iter 126 14515937 := by
  decide +kernel
/-- Cell 1 at j = 1400: u = 1 + 1400*4 = 5601, B = 3226258, arrivals 90/90. -/
theorem cell1_arrivals :
    iter 90 3226258 = 1 ∧ iter 90 29036321 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3226258 ↔ P 29036321 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 25, value 459884. -/
theorem cell1_meet : iter 25 3226258 = iter 25 29036321 := by
  decide +kernel
/-- Cell 2 at j = 1400: u = 7 + 1400*8 = 11207, B = 6455314, arrivals 118/129. -/
theorem cell2_arrivals :
    iter 118 6455314 = 1 ∧ iter 129 58097825 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6455314 ↔ P 58097825 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 6455314 ≠ iter k 58097825 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1400: u = 11 + 1400*16 = 22411, B = 12908818, arrivals 195/119. -/
theorem cell3_arrivals :
    iter 195 12908818 = 1 ∧ iter 119 116179361 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12908818 ↔ P 116179361 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 194, value 2. -/
theorem cell3_meet : iter 194 12908818 = iter 194 116179361 := by
  decide +kernel
/-- Cell 4 at j = 1400: u = 19 + 1400*32 = 44819, B = 25815826, arrivals 85/120. -/
theorem cell4_arrivals :
    iter 85 25815826 = 1 ∧ iter 120 232342433 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25815826 ↔ P 232342433 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 25815826 ≠ iter k 232342433 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1400: u = 3 + 1400*64 = 89603, B = 51611410, arrivals 178/132. -/
theorem cell5_arrivals :
    iter 178 51611410 = 1 ∧ iter 132 464502689 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 51611410 ↔ P 464502689 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 177, value 2. -/
theorem cell5_meet : iter 177 51611410 = iter 177 464502689 := by
  decide +kernel
/-- Cell 6 at j = 1400: u = 99 + 1400*128 = 179299, B = 103276306, arrivals 122/160. -/
theorem cell6_arrivals :
    iter 122 103276306 = 1 ∧ iter 160 929486753 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 103276306 ↔ P 929486753 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 159, value 2. -/
theorem cell6_meet : iter 159 103276306 = iter 159 929486753 := by
  decide +kernel
/-- Cell 7 at j = 1400: u = 35 + 1400*256 = 358435, B = 206458642, arrivals 96/96. -/
theorem cell7_arrivals :
    iter 96 206458642 = 1 ∧ iter 96 1858127777 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 206458642 ↔ P 1858127777 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 20669177. -/
theorem cell7_meet : iter 16 206458642 = iter 16 1858127777 := by
  decide +kernel
/-- Cell 8 at j = 1400: u = 419 + 1400*512 = 717219, B = 413118226, arrivals 124/124. -/
theorem cell8_arrivals :
    iter 124 413118226 = 1 ∧ iter 124 3718064033 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 413118226 ↔ P 3718064033 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 31018853. -/
theorem cell8_meet : iter 18 413118226 = iter 18 3718064033 := by
  decide +kernel
/-- Cell 9 at j = 1400: u = 675 + 1400*1024 = 1434275, B = 826142482, arrivals 98/125. -/
theorem cell9_arrivals :
    iter 98 826142482 = 1 ∧ iter 125 7435282337 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 826142482 ↔ P 7435282337 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 826142482 ≠ iter k 7435282337 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1400: u = 163 + 1400*2048 = 2867363, B = 1651601170, arrivals 99/126. -/
theorem cell10_arrivals :
    iter 99 1651601170 = 1 ∧ iter 126 14864410529 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1651601170 ↔ P 14864410529 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1651601170 ≠ iter k 14864410529 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1400: u = 1187 + 1400*4096 = 5735587, B = 3303698194, arrivals 111/230. -/
theorem cell11_arrivals :
    iter 111 3303698194 = 1 ∧ iter 230 29733283745 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3303698194 ↔ P 29733283745 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 3303698194 ≠ iter k 29733283745 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1400: u = 7331 + 1400*8192 = 11476131, B = 6610251538, arrivals 166/112. -/
theorem cell12_arrivals :
    iter 166 6610251538 = 1 ∧ iter 112 59492263841 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6610251538 ↔ P 59492263841 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 165, value 2. -/
theorem cell12_meet : iter 165 6610251538 = iter 165 59492263841 := by
  decide +kernel
/-- Cell 13 at j = 1400: u = 3235 + 1400*16384 = 22940835, B = 13213921042, arrivals 232/232. -/
theorem cell13_arrivals :
    iter 232 13213921042 = 1 ∧ iter 232 118925289377 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13213921042 ↔ P 118925289377 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 94, value 478934. -/
theorem cell13_meet : iter 94 13213921042 = iter 94 118925289377 := by
  decide +kernel
/-- Cell 14 at j = 1400: u = 11427 + 1400*32768 = 45886627, B = 26430697234, arrivals 130/130. -/
theorem cell14_arrivals :
    iter 130 26430697234 = 1 ∧ iter 130 237876275105 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26430697234 ↔ P 237876275105 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 56, value 932357. -/
theorem cell14_meet : iter 56 26430697234 = iter 56 237876275105 := by
  decide +kernel
/-- Cell 16 at j = 1400: u = 27811 + 1400*131072 = 183528611, B = 105712480018, arrivals 254/235. -/
theorem cell16_arrivals :
    iter 254 105712480018 = 1 ∧ iter 235 951412320161 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 105712480018 ↔ P 951412320161 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 105712480018 ≠ iter k 951412320161 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1400: u = 224419 + 1400*262144 = 367226019, B = 211522187026, arrivals 133/255. -/
theorem cell17_arrivals :
    iter 133 211522187026 = 1 ∧ iter 255 1903699683233 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 211522187026 ↔ P 1903699683233 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 254, value 2. -/
theorem cell17_meet : iter 254 211522187026 = iter 254 1903699683233 := by
  decide +kernel
/-- Cell 18 at j = 1400: u = 93347 + 1400*524288 = 734096547, B = 422839611154, arrivals 153/153. -/
theorem cell18_arrivals :
    iter 153 422839611154 = 1 ∧ iter 153 3805556500385 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 422839611154 ↔ P 3805556500385 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 68, value 2654705. -/
theorem cell18_meet : iter 68 422839611154 = iter 68 3805556500385 := by
  decide +kernel
/-- Cell 28 at j = 1400: u = 409824419 + 1400*452984832 = 634588589219, B = 365523027390226, arrivals 139/253. -/
theorem cell28_arrivals :
    iter 139 365523027390226 = 1 ∧ iter 253 3289707246512033 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 365523027390226 ↔ P 3289707246512033 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 252, value 2. -/
theorem cell28_meet : iter 252 365523027390226 = iter 252 3289707246512033 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 1400: [2, 4, 9, 10, 11, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 6455314 ≠ iter k 58097825 ∧
    iter k 25815826 ≠ iter k 232342433 ∧
    iter k 826142482 ≠ iter k 7435282337 ∧
    iter k 1651601170 ≠ iter k 14864410529 ∧
    iter k 3303698194 ≠ iter k 29733283745 ∧
    iter k 105712480018 ≠ iter k 951412320161 :=
  ⟨cell2_never_meet k, cell4_never_meet k, cell9_never_meet k, cell10_never_meet k, cell11_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ1400
