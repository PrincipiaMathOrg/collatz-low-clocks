set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2117.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2117, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2117 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2117.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2117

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










/-- Cell 0 at j = 2117: u = 0 + 2117*2 = 4234, B = 2438866, arrivals 96/96. -/
theorem cell0_arrivals :
    iter 96 2438866 = 1 ∧ iter 96 21949793 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2438866 ↔ P 21949793 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 20, value 137342. -/
theorem cell0_meet : iter 20 2438866 = iter 20 21949793 := by
  decide +kernel
/-- Cell 1 at j = 2117: u = 1 + 2117*4 = 8469, B = 4878226, arrivals 97/135. -/
theorem cell1_arrivals :
    iter 97 4878226 = 1 ∧ iter 135 43904033 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4878226 ↔ P 43904033 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 134, value 2. -/
theorem cell1_meet : iter 134 4878226 = iter 134 43904033 := by
  decide +kernel
/-- Cell 2 at j = 2117: u = 7 + 2117*8 = 16943, B = 9759250, arrivals 117/98. -/
theorem cell2_arrivals :
    iter 117 9759250 = 1 ∧ iter 98 87833249 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9759250 ↔ P 87833249 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 9759250 ≠ iter k 87833249 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2117: u = 11 + 2117*16 = 33883, B = 19516690, arrivals 118/118. -/
theorem cell3_arrivals :
    iter 118 19516690 = 1 ∧ iter 118 175650209 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19516690 ↔ P 175650209 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 71, value 33500. -/
theorem cell3_meet : iter 71 19516690 = iter 71 175650209 := by
  decide +kernel
/-- Cell 4 at j = 2117: u = 19 + 2117*32 = 67763, B = 39031570, arrivals 184/119. -/
theorem cell4_arrivals :
    iter 184 39031570 = 1 ∧ iter 119 351284129 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39031570 ↔ P 351284129 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 39031570 ≠ iter k 351284129 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2117: u = 3 + 2117*64 = 135491, B = 78042898, arrivals 120/158. -/
theorem cell5_arrivals :
    iter 120 78042898 = 1 ∧ iter 158 702386081 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 78042898 ↔ P 702386081 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 157, value 2. -/
theorem cell5_meet : iter 157 78042898 = iter 157 702386081 := by
  decide +kernel
/-- Cell 6 at j = 2117: u = 99 + 2117*128 = 271075, B = 156139282, arrivals 121/159. -/
theorem cell6_arrivals :
    iter 121 156139282 = 1 ∧ iter 159 1405253537 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 156139282 ↔ P 1405253537 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 158, value 2. -/
theorem cell6_meet : iter 158 156139282 = iter 158 1405253537 := by
  decide +kernel
/-- Cell 7 at j = 2117: u = 35 + 2117*256 = 541987, B = 312184594, arrivals 87/87. -/
theorem cell7_arrivals :
    iter 87 312184594 = 1 ∧ iter 87 2809661345 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 312184594 ↔ P 2809661345 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 53, value 2378693. -/
theorem cell7_meet : iter 53 312184594 = iter 53 2809661345 := by
  decide +kernel
/-- Cell 8 at j = 2117: u = 419 + 2117*512 = 1084323, B = 624570130, arrivals 123/104. -/
theorem cell8_arrivals :
    iter 123 624570130 = 1 ∧ iter 104 5621131169 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 624570130 ↔ P 5621131169 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 624570130 ≠ iter k 5621131169 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2117: u = 675 + 2117*1024 = 2168483, B = 1249046290, arrivals 105/181. -/
theorem cell9_arrivals :
    iter 105 1249046290 = 1 ∧ iter 181 11241416609 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1249046290 ↔ P 11241416609 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 180, value 2. -/
theorem cell9_meet : iter 180 1249046290 = iter 180 11241416609 := by
  decide +kernel
/-- Cell 10 at j = 2117: u = 163 + 2117*2048 = 4335779, B = 2497408786, arrivals 90/171. -/
theorem cell10_arrivals :
    iter 90 2497408786 = 1 ∧ iter 171 22476679073 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2497408786 ↔ P 22476679073 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2497408786 ≠ iter k 22476679073 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2117: u = 1187 + 2117*4096 = 8672419, B = 4995313426, arrivals 172/202. -/
theorem cell11_arrivals :
    iter 172 4995313426 = 1 ∧ iter 202 44957820833 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4995313426 ↔ P 44957820833 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 201, value 2. -/
theorem cell11_meet : iter 201 4995313426 = iter 201 44957820833 := by
  decide +kernel
/-- Cell 12 at j = 2117: u = 7331 + 2117*8192 = 17349795, B = 9993482002, arrivals 173/249. -/
theorem cell12_arrivals :
    iter 173 9993482002 = 1 ∧ iter 249 89941338017 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9993482002 ↔ P 89941338017 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 248, value 2. -/
theorem cell12_meet : iter 248 9993482002 = iter 248 89941338017 := by
  decide +kernel
/-- Cell 13 at j = 2117: u = 3235 + 2117*16384 = 34688163, B = 19980381970, arrivals 239/166. -/
theorem cell13_arrivals :
    iter 239 19980381970 = 1 ∧ iter 166 179823437729 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19980381970 ↔ P 179823437729 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 19980381970 ≠ iter k 179823437729 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2117: u = 11427 + 2117*32768 = 69381283, B = 39963619090, arrivals 194/110. -/
theorem cell14_arrivals :
    iter 194 39963619090 = 1 ∧ iter 110 359672571809 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39963619090 ↔ P 359672571809 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 193, value 2. -/
theorem cell14_meet : iter 193 39963619090 = iter 193 359672571809 := by
  decide +kernel
/-- Cell 16 at j = 2117: u = 27811 + 2117*131072 = 277507235, B = 159844167442, arrivals 131/207. -/
theorem cell16_arrivals :
    iter 131 159844167442 = 1 ∧ iter 207 1438597506977 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 159844167442 ↔ P 1438597506977 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 206, value 2. -/
theorem cell16_meet : iter 206 159844167442 = iter 206 1438597506977 := by
  decide +kernel
/-- Cell 17 at j = 2117: u = 224419 + 2117*262144 = 555183267, B = 319785561874, arrivals 170/170. -/
theorem cell17_arrivals :
    iter 170 319785561874 = 1 ∧ iter 170 2878070056865 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 319785561874 ↔ P 2878070056865 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 164, value 20. -/
theorem cell17_meet : iter 164 319785561874 = iter 164 2878070056865 := by
  decide +kernel
/-- Cell 18 at j = 2117: u = 93347 + 2117*524288 = 1110011043, B = 639366360850, arrivals 114/133. -/
theorem cell18_arrivals :
    iter 114 639366360850 = 1 ∧ iter 133 5754297247649 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 639366360850 ↔ P 5754297247649 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 639366360850 ≠ iter k 5754297247649 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2117: u = 409824419 + 2117*452984832 = 959378713763, B = 552602139127570, arrivals 184/222. -/
theorem cell28_arrivals :
    iter 184 552602139127570 = 1 ∧ iter 222 4973419252148129 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 552602139127570 ↔ P 4973419252148129 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 221, value 2. -/
theorem cell28_meet : iter 221 552602139127570 = iter 221 4973419252148129 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 2117: [2, 4, 8, 10, 13, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 9759250 ≠ iter k 87833249 ∧
    iter k 39031570 ≠ iter k 351284129 ∧
    iter k 624570130 ≠ iter k 5621131169 ∧
    iter k 2497408786 ≠ iter k 22476679073 ∧
    iter k 19980381970 ≠ iter k 179823437729 ∧
    iter k 639366360850 ≠ iter k 5754297247649 :=
  ⟨cell2_never_meet k, cell4_never_meet k, cell8_never_meet k, cell10_never_meet k, cell13_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2117
