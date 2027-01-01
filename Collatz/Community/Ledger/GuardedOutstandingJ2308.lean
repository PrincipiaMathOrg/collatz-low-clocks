set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2308.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2308, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2308 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2308.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2308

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










/-- Cell 0 at j = 2308: u = 0 + 2308*2 = 4616, B = 2658898, arrivals 85/207. -/
theorem cell0_arrivals :
    iter 85 2658898 = 1 ∧ iter 207 23930081 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2658898 ↔ P 23930081 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 206, value 2. -/
theorem cell0_meet : iter 206 2658898 = iter 206 23930081 := by
  decide +kernel
/-- Cell 1 at j = 2308: u = 1 + 2308*4 = 9233, B = 5318290, arrivals 81/86. -/
theorem cell1_arrivals :
    iter 81 5318290 = 1 ∧ iter 86 47864609 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5318290 ↔ P 47864609 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 5318290 ≠ iter k 47864609 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2308: u = 7 + 2308*8 = 18471, B = 10639378, arrivals 144/152. -/
theorem cell2_arrivals :
    iter 144 10639378 = 1 ∧ iter 152 95754401 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10639378 ↔ P 95754401 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 151, value 2. -/
theorem cell2_meet : iter 151 10639378 = iter 151 95754401 := by
  decide +kernel
/-- Cell 3 at j = 2308: u = 11 + 2308*16 = 36939, B = 21276946, arrivals 191/118. -/
theorem cell3_arrivals :
    iter 191 21276946 = 1 ∧ iter 118 191492513 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21276946 ↔ P 191492513 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 21276946 ≠ iter k 191492513 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2308: u = 19 + 2308*32 = 73875, B = 42552082, arrivals 89/89. -/
theorem cell4_arrivals :
    iter 89 42552082 = 1 ∧ iter 89 382968737 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 42552082 ↔ P 382968737 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 22, value 1797194. -/
theorem cell4_meet : iter 22 42552082 = iter 22 382968737 := by
  decide +kernel
/-- Cell 5 at j = 2308: u = 3 + 2308*64 = 147715, B = 85083922, arrivals 174/174. -/
theorem cell5_arrivals :
    iter 174 85083922 = 1 ∧ iter 174 765755297 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 85083922 ↔ P 765755297 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 99, value 290. -/
theorem cell5_meet : iter 99 85083922 = iter 99 765755297 := by
  decide +kernel
/-- Cell 6 at j = 2308: u = 99 + 2308*128 = 295523, B = 170221330, arrivals 213/110. -/
theorem cell6_arrivals :
    iter 213 170221330 = 1 ∧ iter 110 1531991969 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 170221330 ↔ P 1531991969 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 170221330 ≠ iter k 1531991969 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2308: u = 35 + 2308*256 = 590883, B = 340348690, arrivals 157/157. -/
theorem cell7_arrivals :
    iter 157 340348690 = 1 ∧ iter 157 3063138209 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 340348690 ↔ P 3063138209 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 34073300. -/
theorem cell7_meet : iter 16 340348690 = iter 16 3063138209 := by
  decide +kernel
/-- Cell 8 at j = 2308: u = 419 + 2308*512 = 1182115, B = 680898322, arrivals 215/112. -/
theorem cell8_arrivals :
    iter 215 680898322 = 1 ∧ iter 112 6128084897 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 680898322 ↔ P 6128084897 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 680898322 ≠ iter k 6128084897 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2308: u = 675 + 2308*1024 = 2364067, B = 1361702674, arrivals 105/94. -/
theorem cell9_arrivals :
    iter 105 1361702674 = 1 ∧ iter 94 12255324065 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1361702674 ↔ P 12255324065 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1361702674 ≠ iter k 12255324065 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2308: u = 163 + 2308*2048 = 4726947, B = 2722721554, arrivals 106/236. -/
theorem cell10_arrivals :
    iter 106 2722721554 = 1 ∧ iter 236 24504493985 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2722721554 ↔ P 24504493985 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 235, value 2. -/
theorem cell10_meet : iter 235 2722721554 = iter 235 24504493985 := by
  decide +kernel
/-- Cell 11 at j = 2308: u = 1187 + 2308*4096 = 9454755, B = 5445938962, arrivals 107/107. -/
theorem cell11_arrivals :
    iter 107 5445938962 = 1 ∧ iter 107 49013450657 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5445938962 ↔ P 49013450657 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 27, value 194070917. -/
theorem cell11_meet : iter 27 5445938962 = iter 27 49013450657 := by
  decide +kernel
/-- Cell 12 at j = 2308: u = 7331 + 2308*8192 = 18914467, B = 10894733074, arrivals 173/127. -/
theorem cell12_arrivals :
    iter 173 10894733074 = 1 ∧ iter 127 98052597665 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10894733074 ↔ P 98052597665 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 172, value 2. -/
theorem cell12_meet : iter 172 10894733074 = iter 172 98052597665 := by
  decide +kernel
/-- Cell 13 at j = 2308: u = 3235 + 2308*16384 = 37817507, B = 21782884114, arrivals 174/174. -/
theorem cell13_arrivals :
    iter 174 21782884114 = 1 ∧ iter 174 196045957025 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21782884114 ↔ P 196045957025 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 34, value 163740782. -/
theorem cell13_meet : iter 34 21782884114 = iter 34 196045957025 := by
  decide +kernel
/-- Cell 14 at j = 2308: u = 11427 + 2308*32768 = 75639971, B = 43568623378, arrivals 175/99. -/
theorem cell14_arrivals :
    iter 175 43568623378 = 1 ∧ iter 99 392117610401 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 43568623378 ↔ P 392117610401 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 174, value 2. -/
theorem cell14_meet : iter 174 43568623378 = iter 174 392117610401 := by
  decide +kernel
/-- Cell 16 at j = 2308: u = 27811 + 2308*131072 = 302541987, B = 174264184594, arrivals 180/166. -/
theorem cell16_arrivals :
    iter 180 174264184594 = 1 ∧ iter 166 1568377661345 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 174264184594 ↔ P 1568377661345 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 179, value 2. -/
theorem cell16_meet : iter 179 174264184594 = iter 179 1568377661345 := by
  decide +kernel
/-- Cell 17 at j = 2308: u = 224419 + 2308*262144 = 605252771, B = 348625596178, arrivals 113/197. -/
theorem cell17_arrivals :
    iter 113 348625596178 = 1 ∧ iter 197 3137630365601 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 348625596178 ↔ P 3137630365601 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 196, value 2. -/
theorem cell17_meet : iter 196 348625596178 = iter 196 3137630365601 := by
  decide +kernel
/-- Cell 18 at j = 2308: u = 93347 + 2308*524288 = 1210150051, B = 697046429458, arrivals 182/182. -/
theorem cell18_arrivals :
    iter 182 697046429458 = 1 ∧ iter 182 6273417865121 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 697046429458 ↔ P 6273417865121 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 39, value 163739405. -/
theorem cell18_meet : iter 39 697046429458 = iter 39 6273417865121 := by
  decide +kernel
/-- Cell 28 at j = 2308: u = 409824419 + 2308*452984832 = 1045898816675, B = 602437718404882, arrivals 230/295. -/
theorem cell28_arrivals :
    iter 230 602437718404882 = 1 ∧ iter 295 5421939465643937 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 602437718404882 ↔ P 5421939465643937 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 602437718404882 ≠ iter k 5421939465643937 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 6 opposite-parity cells at j = 2308: [1, 3, 6, 8, 9, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 5318290 ≠ iter k 47864609 ∧
    iter k 21276946 ≠ iter k 191492513 ∧
    iter k 170221330 ≠ iter k 1531991969 ∧
    iter k 680898322 ≠ iter k 6128084897 ∧
    iter k 1361702674 ≠ iter k 12255324065 ∧
    iter k 602437718404882 ≠ iter k 5421939465643937 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell6_never_meet k, cell8_never_meet k, cell9_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2308
