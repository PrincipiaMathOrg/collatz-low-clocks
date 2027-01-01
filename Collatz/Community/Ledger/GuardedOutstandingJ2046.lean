set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2046.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2046, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2046 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2046.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2046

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










/-- Cell 0 at j = 2046: u = 0 + 2046*2 = 4092, B = 2357074, arrivals 237/88. -/
theorem cell0_arrivals :
    iter 237 2357074 = 1 ∧ iter 88 21213665 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2357074 ↔ P 21213665 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2357074 ≠ iter k 21213665 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2046: u = 1 + 2046*4 = 8185, B = 4714642, arrivals 238/116. -/
theorem cell1_arrivals :
    iter 238 4714642 = 1 ∧ iter 116 42431777 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4714642 ↔ P 42431777 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 237, value 2. -/
theorem cell1_meet : iter 237 4714642 = iter 237 42431777 := by
  decide +kernel
/-- Cell 2 at j = 2046: u = 7 + 2046*8 = 16375, B = 9432082, arrivals 109/155. -/
theorem cell2_arrivals :
    iter 109 9432082 = 1 ∧ iter 155 84888737 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9432082 ↔ P 84888737 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 154, value 2. -/
theorem cell2_meet : iter 154 9432082 = iter 154 84888737 := by
  decide +kernel
/-- Cell 3 at j = 2046: u = 11 + 2046*16 = 32747, B = 18862354, arrivals 102/175. -/
theorem cell3_arrivals :
    iter 102 18862354 = 1 ∧ iter 175 169761185 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18862354 ↔ P 169761185 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 18862354 ≠ iter k 169761185 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2046: u = 19 + 2046*32 = 65491, B = 37722898, arrivals 149/119. -/
theorem cell4_arrivals :
    iter 149 37722898 = 1 ∧ iter 119 339506081 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37722898 ↔ P 339506081 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 148, value 2. -/
theorem cell4_meet : iter 148 37722898 = iter 148 339506081 := by
  decide +kernel
/-- Cell 5 at j = 2046: u = 3 + 2046*64 = 130947, B = 75425554, arrivals 93/93. -/
theorem cell5_arrivals :
    iter 93 75425554 = 1 ∧ iter 93 678829985 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 75425554 ↔ P 678829985 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 29, value 2015894. -/
theorem cell5_meet : iter 29 75425554 = iter 29 678829985 := by
  decide +kernel
/-- Cell 6 at j = 2046: u = 99 + 2046*128 = 261987, B = 150904594, arrivals 121/151. -/
theorem cell6_arrivals :
    iter 121 150904594 = 1 ∧ iter 151 1358141345 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 150904594 ↔ P 1358141345 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 150, value 2. -/
theorem cell6_meet : iter 150 150904594 = iter 150 1358141345 := by
  decide +kernel
/-- Cell 7 at j = 2046: u = 35 + 2046*256 = 523811, B = 301715218, arrivals 122/122. -/
theorem cell7_arrivals :
    iter 122 301715218 = 1 ∧ iter 122 2715436961 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 301715218 ↔ P 2715436961 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 28, value 1791983. -/
theorem cell7_meet : iter 28 301715218 = iter 28 2715436961 := by
  decide +kernel
/-- Cell 8 at j = 2046: u = 419 + 2046*512 = 1047971, B = 603631378, arrivals 180/180. -/
theorem cell8_arrivals :
    iter 180 603631378 = 1 ∧ iter 180 5432682401 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 603631378 ↔ P 5432682401 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 67985210. -/
theorem cell8_meet : iter 19 603631378 = iter 19 5432682401 := by
  decide +kernel
/-- Cell 9 at j = 2046: u = 675 + 2046*1024 = 2095779, B = 1207168786, arrivals 97/200. -/
theorem cell9_arrivals :
    iter 97 1207168786 = 1 ∧ iter 200 10864519073 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1207168786 ↔ P 10864519073 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1207168786 ≠ iter k 10864519073 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2046: u = 163 + 2046*2048 = 4190371, B = 2413653778, arrivals 98/209. -/
theorem cell10_arrivals :
    iter 98 2413653778 = 1 ∧ iter 209 21722884001 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2413653778 ↔ P 21722884001 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2413653778 ≠ iter k 21722884001 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2046: u = 1187 + 2046*4096 = 8381603, B = 4827803410, arrivals 99/129. -/
theorem cell11_arrivals :
    iter 99 4827803410 = 1 ∧ iter 129 43450230689 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4827803410 ↔ P 43450230689 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 128, value 2. -/
theorem cell11_meet : iter 128 4827803410 = iter 128 43450230689 := by
  decide +kernel
/-- Cell 12 at j = 2046: u = 7331 + 2046*8192 = 16768163, B = 9658461970, arrivals 100/203. -/
theorem cell12_arrivals :
    iter 100 9658461970 = 1 ∧ iter 203 86926157729 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9658461970 ↔ P 86926157729 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 9658461970 ≠ iter k 86926157729 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2046: u = 3235 + 2046*16384 = 33524899, B = 19310341906, arrivals 101/204. -/
theorem cell13_arrivals :
    iter 101 19310341906 = 1 ∧ iter 204 173793077153 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19310341906 ↔ P 173793077153 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 19310341906 ≠ iter k 173793077153 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2046: u = 11427 + 2046*32768 = 67054755, B = 38623538962, arrivals 102/205. -/
theorem cell14_arrivals :
    iter 102 38623538962 = 1 ∧ iter 205 347611850657 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38623538962 ↔ P 347611850657 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 38623538962 ≠ iter k 347611850657 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2046: u = 27811 + 2046*131072 = 268201123, B = 154483846930, arrivals 207/245. -/
theorem cell16_arrivals :
    iter 207 154483846930 = 1 ∧ iter 245 1390354622369 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 154483846930 ↔ P 1390354622369 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 244, value 2. -/
theorem cell16_meet : iter 244 154483846930 = iter 244 1390354622369 := by
  decide +kernel
/-- Cell 17 at j = 2046: u = 224419 + 2046*262144 = 536571043, B = 309064920850, arrivals 105/330. -/
theorem cell17_arrivals :
    iter 105 309064920850 = 1 ∧ iter 330 2781584287649 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 309064920850 ↔ P 2781584287649 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 309064920850 ≠ iter k 2781584287649 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2046: u = 93347 + 2046*524288 = 1072786595, B = 617925078802, arrivals 209/217. -/
theorem cell18_arrivals :
    iter 209 617925078802 = 1 ∧ iter 217 5561325709217 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 617925078802 ↔ P 5561325709217 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 216, value 2. -/
theorem cell18_meet : iter 216 617925078802 = iter 216 5561325709217 := by
  decide +kernel
/-- Cell 28 at j = 2046: u = 409824419 + 2046*452984832 = 927216790691, B = 534076871438098, arrivals 168/271. -/
theorem cell28_arrivals :
    iter 168 534076871438098 = 1 ∧ iter 271 4806691842942881 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 534076871438098 ↔ P 4806691842942881 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 534076871438098 ≠ iter k 4806691842942881 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 9 opposite-parity cells at j = 2046: [0, 3, 9, 10, 12, 13, 14, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2357074 ≠ iter k 21213665 ∧
    iter k 18862354 ≠ iter k 169761185 ∧
    iter k 1207168786 ≠ iter k 10864519073 ∧
    iter k 2413653778 ≠ iter k 21722884001 ∧
    iter k 9658461970 ≠ iter k 86926157729 ∧
    iter k 19310341906 ≠ iter k 173793077153 ∧
    iter k 38623538962 ≠ iter k 347611850657 ∧
    iter k 309064920850 ≠ iter k 2781584287649 ∧
    iter k 534076871438098 ≠ iter k 4806691842942881 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell9_never_meet k, cell10_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2046
