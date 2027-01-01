set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2496.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2496, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2496 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2496.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2496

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










/-- Cell 0 at j = 2496: u = 0 + 2496*2 = 4992, B = 2875474, arrivals 139/82. -/
theorem cell0_arrivals :
    iter 139 2875474 = 1 ∧ iter 82 25879265 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2875474 ↔ P 25879265 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2875474 ≠ iter k 25879265 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2496: u = 1 + 2496*4 = 9985, B = 5751442, arrivals 75/121. -/
theorem cell1_arrivals :
    iter 75 5751442 = 1 ∧ iter 121 51762977 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5751442 ↔ P 51762977 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 120, value 2. -/
theorem cell1_meet : iter 120 5751442 = iter 120 51762977 := by
  decide +kernel
/-- Cell 2 at j = 2496: u = 7 + 2496*8 = 19975, B = 11505682, arrivals 141/114. -/
theorem cell2_arrivals :
    iter 141 11505682 = 1 ∧ iter 114 103551137 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11505682 ↔ P 103551137 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 11505682 ≠ iter k 103551137 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2496: u = 11 + 2496*16 = 39947, B = 23009554, arrivals 161/161. -/
theorem cell3_arrivals :
    iter 161 23009554 = 1 ∧ iter 161 207085985 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23009554 ↔ P 207085985 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 65, value 31205. -/
theorem cell3_meet : iter 65 23009554 = iter 65 207085985 := by
  decide +kernel
/-- Cell 4 at j = 2496: u = 19 + 2496*32 = 79891, B = 46017298, arrivals 138/86. -/
theorem cell4_arrivals :
    iter 138 46017298 = 1 ∧ iter 86 414155681 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 46017298 ↔ P 414155681 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 137, value 2. -/
theorem cell4_meet : iter 137 46017298 = iter 137 414155681 := by
  decide +kernel
/-- Cell 5 at j = 2496: u = 3 + 2496*64 = 159747, B = 92014354, arrivals 117/117. -/
theorem cell5_arrivals :
    iter 117 92014354 = 1 ∧ iter 117 828129185 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 92014354 ↔ P 828129185 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 19, value 10363304. -/
theorem cell5_meet : iter 19 92014354 = iter 19 828129185 := by
  decide +kernel
/-- Cell 6 at j = 2496: u = 99 + 2496*128 = 319587, B = 184082194, arrivals 210/183. -/
theorem cell6_arrivals :
    iter 210 184082194 = 1 ∧ iter 183 1656739745 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 184082194 ↔ P 1656739745 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 184082194 ≠ iter k 1656739745 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2496: u = 35 + 2496*256 = 639011, B = 368070418, arrivals 146/146. -/
theorem cell7_arrivals :
    iter 146 368070418 = 1 ∧ iter 146 3312633761 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 368070418 ↔ P 3312633761 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 36848603. -/
theorem cell7_meet : iter 16 368070418 = iter 16 3312633761 := by
  decide +kernel
/-- Cell 8 at j = 2496: u = 419 + 2496*512 = 1278371, B = 736341778, arrivals 93/93. -/
theorem cell8_arrivals :
    iter 93 736341778 = 1 ∧ iter 93 6627076001 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 736341778 ↔ P 6627076001 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 55287992. -/
theorem cell8_meet : iter 18 736341778 = iter 18 6627076001 := by
  decide +kernel
/-- Cell 9 at j = 2496: u = 675 + 2496*1024 = 2556579, B = 1472589586, arrivals 167/175. -/
theorem cell9_arrivals :
    iter 167 1472589586 = 1 ∧ iter 175 13253306273 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1472589586 ↔ P 13253306273 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 174, value 2. -/
theorem cell9_meet : iter 174 1472589586 = iter 174 13253306273 := by
  decide +kernel
/-- Cell 10 at j = 2496: u = 163 + 2496*2048 = 5111971, B = 2944495378, arrivals 149/168. -/
theorem cell10_arrivals :
    iter 149 2944495378 = 1 ∧ iter 168 26500458401 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2944495378 ↔ P 26500458401 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2944495378 ≠ iter k 26500458401 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2496: u = 1187 + 2496*4096 = 10224803, B = 5889486610, arrivals 169/96. -/
theorem cell11_arrivals :
    iter 169 5889486610 = 1 ∧ iter 96 53005379489 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5889486610 ↔ P 53005379489 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 5889486610 ≠ iter k 53005379489 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2496: u = 7331 + 2496*8192 = 20454563, B = 11781828370, arrivals 124/208. -/
theorem cell12_arrivals :
    iter 124 11781828370 = 1 ∧ iter 208 106036455329 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11781828370 ↔ P 106036455329 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 207, value 2. -/
theorem cell12_meet : iter 207 11781828370 = iter 207 106036455329 := by
  decide +kernel
/-- Cell 13 at j = 2496: u = 3235 + 2496*16384 = 40897699, B = 23557074706, arrivals 179/217. -/
theorem cell13_arrivals :
    iter 179 23557074706 = 1 ∧ iter 217 212013672353 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23557074706 ↔ P 212013672353 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 216, value 2. -/
theorem cell13_meet : iter 216 23557074706 = iter 216 212013672353 := by
  decide +kernel
/-- Cell 14 at j = 2496: u = 11427 + 2496*32768 = 81800355, B = 47117004562, arrivals 218/199. -/
theorem cell14_arrivals :
    iter 218 47117004562 = 1 ∧ iter 199 424053041057 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 47117004562 ↔ P 424053041057 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 47117004562 ≠ iter k 424053041057 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2496: u = 27811 + 2496*131072 = 327183523, B = 188457709330, arrivals 212/212. -/
theorem cell16_arrivals :
    iter 212 188457709330 = 1 ∧ iter 212 1696119383969 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 188457709330 ↔ P 1696119383969 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 60, value 3739466. -/
theorem cell16_meet : iter 60 188457709330 = iter 60 1696119383969 := by
  decide +kernel
/-- Cell 17 at j = 2496: u = 224419 + 2496*262144 = 654535843, B = 377012645650, arrivals 175/213. -/
theorem cell17_arrivals :
    iter 175 377012645650 = 1 ∧ iter 213 3393113810849 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 377012645650 ↔ P 3393113810849 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 212, value 2. -/
theorem cell17_meet : iter 212 377012645650 = iter 212 3393113810849 := by
  decide +kernel
/-- Cell 18 at j = 2496: u = 93347 + 2496*524288 = 1308716195, B = 753820528402, arrivals 184/184. -/
theorem cell18_arrivals :
    iter 184 753820528402 = 1 ∧ iter 184 6784384755617 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 753820528402 ↔ P 6784384755617 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 47, value 168083768. -/
theorem cell18_meet : iter 47 753820528402 = iter 47 6784384755617 := by
  decide +kernel
/-- Cell 28 at j = 2496: u = 409824419 + 2496*452984832 = 1131059965091, B = 651490539892498, arrivals 257/257. -/
theorem cell28_arrivals :
    iter 257 651490539892498 = 1 ∧ iter 257 5863414859032481 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 651490539892498 ↔ P 5863414859032481 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 128, value 59165903. -/
theorem cell28_meet : iter 128 651490539892498 = iter 128 5863414859032481 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 2496: [0, 2, 6, 10, 11, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2875474 ≠ iter k 25879265 ∧
    iter k 11505682 ≠ iter k 103551137 ∧
    iter k 184082194 ≠ iter k 1656739745 ∧
    iter k 2944495378 ≠ iter k 26500458401 ∧
    iter k 5889486610 ≠ iter k 53005379489 ∧
    iter k 47117004562 ≠ iter k 424053041057 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell6_never_meet k, cell10_never_meet k, cell11_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ2496
