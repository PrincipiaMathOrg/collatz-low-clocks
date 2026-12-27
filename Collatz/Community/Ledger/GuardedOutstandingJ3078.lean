set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3078.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3078, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3078 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3078.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3078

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










/-- Cell 0 at j = 3078: u = 0 + 3078*2 = 6156, B = 3545938, arrivals 60/87. -/
theorem cell0_arrivals :
    iter 60 3545938 = 1 ∧ iter 87 31913441 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3545938 ↔ P 31913441 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3545938 ≠ iter k 31913441 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3078: u = 1 + 3078*4 = 12313, B = 7092370, arrivals 88/83. -/
theorem cell1_arrivals :
    iter 88 7092370 = 1 ∧ iter 83 63831329 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7092370 ↔ P 63831329 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 7092370 ≠ iter k 63831329 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3078: u = 7 + 3078*8 = 24631, B = 14187538, arrivals 62/168. -/
theorem cell2_arrivals :
    iter 62 14187538 = 1 ∧ iter 168 127687841 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14187538 ↔ P 127687841 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 167, value 2. -/
theorem cell2_meet : iter 167 14187538 = iter 167 127687841 := by
  decide +kernel
/-- Cell 3 at j = 3078: u = 11 + 3078*16 = 49259, B = 28373266, arrivals 101/90. -/
theorem cell3_arrivals :
    iter 101 28373266 = 1 ∧ iter 90 255359393 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28373266 ↔ P 255359393 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 28373266 ≠ iter k 255359393 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3078: u = 19 + 3078*32 = 98515, B = 56744722, arrivals 148/110. -/
theorem cell4_arrivals :
    iter 148 56744722 = 1 ∧ iter 110 510702497 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 56744722 ↔ P 510702497 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 147, value 2. -/
theorem cell4_meet : iter 147 56744722 = iter 147 510702497 := by
  decide +kernel
/-- Cell 5 at j = 3078: u = 3 + 3078*64 = 196995, B = 113469202, arrivals 65/103. -/
theorem cell5_arrivals :
    iter 65 113469202 = 1 ∧ iter 103 1021222817 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 113469202 ↔ P 1021222817 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 102, value 2. -/
theorem cell5_meet : iter 102 113469202 = iter 102 1021222817 := by
  decide +kernel
/-- Cell 6 at j = 3078: u = 99 + 3078*128 = 394083, B = 226991890, arrivals 172/177. -/
theorem cell6_arrivals :
    iter 172 226991890 = 1 ∧ iter 177 2042927009 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 226991890 ↔ P 2042927009 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 226991890 ≠ iter k 2042927009 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3078: u = 35 + 3078*256 = 788003, B = 453889810, arrivals 89/89. -/
theorem cell7_arrivals :
    iter 89 453889810 = 1 ∧ iter 89 4085008289 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 453889810 ↔ P 4085008289 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 52, value 85394. -/
theorem cell7_meet : iter 52 453889810 = iter 52 4085008289 := by
  decide +kernel
/-- Cell 8 at j = 3078: u = 419 + 3078*512 = 1576355, B = 907980562, arrivals 190/106. -/
theorem cell8_arrivals :
    iter 190 907980562 = 1 ∧ iter 106 8171825057 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 907980562 ↔ P 8171825057 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 189, value 2. -/
theorem cell8_meet : iter 189 907980562 = iter 189 8171825057 := by
  decide +kernel
/-- Cell 9 at j = 3078: u = 675 + 3078*1024 = 3152547, B = 1815867154, arrivals 172/283. -/
theorem cell9_arrivals :
    iter 172 1815867154 = 1 ∧ iter 283 16342804385 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1815867154 ↔ P 16342804385 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1815867154 ≠ iter k 16342804385 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3078: u = 163 + 3078*2048 = 6303907, B = 3631050514, arrivals 92/200. -/
theorem cell10_arrivals :
    iter 92 3631050514 = 1 ∧ iter 200 32679454625 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3631050514 ↔ P 32679454625 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 199, value 2. -/
theorem cell10_meet : iter 199 3631050514 = iter 199 32679454625 := by
  decide +kernel
/-- Cell 11 at j = 3078: u = 1187 + 3078*4096 = 12608675, B = 7262596882, arrivals 128/193. -/
theorem cell11_arrivals :
    iter 128 7262596882 = 1 ∧ iter 193 65363371937 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7262596882 ↔ P 65363371937 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 7262596882 ≠ iter k 65363371937 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3078: u = 7331 + 3078*8192 = 25222307, B = 14528048914, arrivals 164/194. -/
theorem cell12_arrivals :
    iter 164 14528048914 = 1 ∧ iter 194 130752440225 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14528048914 ↔ P 130752440225 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 193, value 2. -/
theorem cell12_meet : iter 193 14528048914 = iter 193 130752440225 := by
  decide +kernel
/-- Cell 13 at j = 3078: u = 3235 + 3078*16384 = 50433187, B = 29049515794, arrivals 100/203. -/
theorem cell13_arrivals :
    iter 100 29049515794 = 1 ∧ iter 203 261445642145 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29049515794 ↔ P 261445642145 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 29049515794 ≠ iter k 261445642145 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3078: u = 11427 + 3078*32768 = 100871331, B = 58101886738, arrivals 120/131. -/
theorem cell14_arrivals :
    iter 120 58101886738 = 1 ∧ iter 131 522916980641 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 58101886738 ↔ P 522916980641 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 58101886738 ≠ iter k 522916980641 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3078: u = 27811 + 3078*131072 = 403467427, B = 232397238034, arrivals 114/114. -/
theorem cell16_arrivals :
    iter 114 232397238034 = 1 ∧ iter 114 2091575142305 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 232397238034 ↔ P 2091575142305 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 39, value 163773533. -/
theorem cell16_meet : iter 39 232397238034 = iter 39 2091575142305 := by
  decide +kernel
/-- Cell 17 at j = 3078: u = 224419 + 3078*262144 = 807103651, B = 464891703058, arrivals 226/299. -/
theorem cell17_arrivals :
    iter 226 464891703058 = 1 ∧ iter 299 4184025327521 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 464891703058 ↔ P 4184025327521 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 464891703058 ≠ iter k 4184025327521 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3078: u = 93347 + 3078*524288 = 1613851811, B = 929578643218, arrivals 208/200. -/
theorem cell18_arrivals :
    iter 208 929578643218 = 1 ∧ iter 200 8366207788961 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 929578643218 ↔ P 8366207788961 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 207, value 2. -/
theorem cell18_meet : iter 207 929578643218 = iter 207 8366207788961 := by
  decide +kernel
/-- Cell 28 at j = 3078: u = 409824419 + 3078*452984832 = 1394697137315, B = 803345551093522, arrivals 205/213. -/
theorem cell28_arrivals :
    iter 205 803345551093522 = 1 ∧ iter 213 7230109959841697 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 803345551093522 ↔ P 7230109959841697 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 212, value 2. -/
theorem cell28_meet : iter 212 803345551093522 = iter 212 7230109959841697 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 3078: [0, 1, 3, 6, 9, 11, 13, 14, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3545938 ≠ iter k 31913441 ∧
    iter k 7092370 ≠ iter k 63831329 ∧
    iter k 28373266 ≠ iter k 255359393 ∧
    iter k 226991890 ≠ iter k 2042927009 ∧
    iter k 1815867154 ≠ iter k 16342804385 ∧
    iter k 7262596882 ≠ iter k 65363371937 ∧
    iter k 29049515794 ≠ iter k 261445642145 ∧
    iter k 58101886738 ≠ iter k 522916980641 ∧
    iter k 464891703058 ≠ iter k 4184025327521 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell3_never_meet k, cell6_never_meet k, cell9_never_meet k, cell11_never_meet k, cell13_never_meet k, cell14_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ3078
