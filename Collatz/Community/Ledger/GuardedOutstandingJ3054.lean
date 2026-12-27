set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3054.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3054, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3054 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3054.  For the 1 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3054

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










/-- Cell 0 at j = 3054: u = 0 + 3054*2 = 6108, B = 3518290, arrivals 101/125. -/
theorem cell0_arrivals :
    iter 101 3518290 = 1 ∧ iter 125 31664609 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3518290 ↔ P 31664609 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 124, value 2. -/
theorem cell0_meet : iter 124 3518290 = iter 124 31664609 := by
  decide +kernel
/-- Cell 1 at j = 3054: u = 1 + 3054*4 = 12217, B = 7037074, arrivals 88/50. -/
theorem cell1_arrivals :
    iter 88 7037074 = 1 ∧ iter 50 63333665 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7037074 ↔ P 63333665 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 87, value 2. -/
theorem cell1_meet : iter 87 7037074 = iter 87 63333665 := by
  decide +kernel
/-- Cell 2 at j = 3054: u = 7 + 3054*8 = 24439, B = 14076946, arrivals 73/103. -/
theorem cell2_arrivals :
    iter 73 14076946 = 1 ∧ iter 103 126692513 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14076946 ↔ P 126692513 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 102, value 2. -/
theorem cell2_meet : iter 102 14076946 = iter 102 126692513 := by
  decide +kernel
/-- Cell 3 at j = 3054: u = 11 + 3054*16 = 48875, B = 28152082, arrivals 104/128. -/
theorem cell3_arrivals :
    iter 104 28152082 = 1 ∧ iter 128 253368737 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28152082 ↔ P 253368737 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 127, value 2. -/
theorem cell3_meet : iter 127 28152082 = iter 127 253368737 := by
  decide +kernel
/-- Cell 4 at j = 3054: u = 19 + 3054*32 = 97747, B = 56302354, arrivals 137/175. -/
theorem cell4_arrivals :
    iter 137 56302354 = 1 ∧ iter 175 506721185 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 56302354 ↔ P 506721185 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 174, value 2. -/
theorem cell4_meet : iter 174 56302354 = iter 174 506721185 := by
  decide +kernel
/-- Cell 5 at j = 3054: u = 3 + 3054*64 = 195459, B = 112584466, arrivals 106/76. -/
theorem cell5_arrivals :
    iter 106 112584466 = 1 ∧ iter 76 1013260193 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 112584466 ↔ P 1013260193 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 105, value 2. -/
theorem cell5_meet : iter 105 112584466 = iter 105 1013260193 := by
  decide +kernel
/-- Cell 6 at j = 3054: u = 99 + 3054*128 = 391011, B = 225222418, arrivals 93/123. -/
theorem cell6_arrivals :
    iter 93 225222418 = 1 ∧ iter 123 2027001761 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 225222418 ↔ P 2027001761 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 122, value 2. -/
theorem cell6_meet : iter 122 225222418 = iter 122 2027001761 := by
  decide +kernel
/-- Cell 7 at j = 3054: u = 35 + 3054*256 = 781859, B = 450350866, arrivals 151/151. -/
theorem cell7_arrivals :
    iter 151 450350866 = 1 ∧ iter 151 4053157793 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 450350866 ↔ P 4053157793 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 68, value 2828. -/
theorem cell7_meet : iter 68 450350866 = iter 68 4053157793 := by
  decide +kernel
/-- Cell 8 at j = 3054: u = 419 + 3054*512 = 1564067, B = 900902674, arrivals 125/125. -/
theorem cell8_arrivals :
    iter 125 900902674 = 1 ∧ iter 125 8108124065 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 900902674 ↔ P 8108124065 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 101465993. -/
theorem cell8_meet : iter 19 900902674 = iter 19 8108124065 := by
  decide +kernel
/-- Cell 9 at j = 3054: u = 675 + 3054*1024 = 3127971, B = 1801711378, arrivals 126/126. -/
theorem cell9_arrivals :
    iter 126 1801711378 = 1 ∧ iter 126 16215402401 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1801711378 ↔ P 16215402401 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 27, value 21401867. -/
theorem cell9_meet : iter 27 1801711378 = iter 27 16215402401 := by
  decide +kernel
/-- Cell 10 at j = 3054: u = 163 + 3054*2048 = 6254755, B = 3602738962, arrivals 143/181. -/
theorem cell10_arrivals :
    iter 143 3602738962 = 1 ∧ iter 181 32424650657 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3602738962 ↔ P 32424650657 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 180, value 2. -/
theorem cell10_meet : iter 180 3602738962 = iter 180 32424650657 := by
  decide +kernel
/-- Cell 11 at j = 3054: u = 1187 + 3054*4096 = 12510371, B = 7205973778, arrivals 82/82. -/
theorem cell11_arrivals :
    iter 82 7205973778 = 1 ∧ iter 82 64853764001 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7205973778 ↔ P 64853764001 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 44, value 1428230. -/
theorem cell11_meet : iter 44 7205973778 = iter 44 64853764001 := by
  decide +kernel
/-- Cell 12 at j = 3054: u = 7331 + 3054*8192 = 25025699, B = 14414802706, arrivals 113/240. -/
theorem cell12_arrivals :
    iter 113 14414802706 = 1 ∧ iter 240 129733224353 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14414802706 ↔ P 129733224353 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 14414802706 ≠ iter k 129733224353 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3054: u = 3235 + 3054*16384 = 50039971, B = 28823023378, arrivals 138/214. -/
theorem cell13_arrivals :
    iter 138 28823023378 = 1 ∧ iter 214 259407210401 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28823023378 ↔ P 259407210401 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 213, value 2. -/
theorem cell13_meet : iter 213 28823023378 = iter 213 259407210401 := by
  decide +kernel
/-- Cell 14 at j = 3054: u = 11427 + 3054*32768 = 100084899, B = 57648901906, arrivals 147/147. -/
theorem cell14_arrivals :
    iter 147 57648901906 = 1 ∧ iter 147 518840117153 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 57648901906 ↔ P 518840117153 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 123, value 692. -/
theorem cell14_meet : iter 123 57648901906 = iter 123 518840117153 := by
  decide +kernel
/-- Cell 16 at j = 3054: u = 27811 + 3054*131072 = 400321699, B = 230585298706, arrivals 149/149. -/
theorem cell16_arrivals :
    iter 149 230585298706 = 1 ∧ iter 149 2075267688353 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 230585298706 ↔ P 2075267688353 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 41, value 121872476. -/
theorem cell16_meet : iter 41 230585298706 = iter 41 2075267688353 := by
  decide +kernel
/-- Cell 17 at j = 3054: u = 224419 + 3054*262144 = 800812195, B = 461267824402, arrivals 104/188. -/
theorem cell17_arrivals :
    iter 104 461267824402 = 1 ∧ iter 188 4151410419617 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 461267824402 ↔ P 4151410419617 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 187, value 2. -/
theorem cell17_meet : iter 187 461267824402 = iter 187 4151410419617 := by
  decide +kernel
/-- Cell 18 at j = 3054: u = 93347 + 3054*524288 = 1601268899, B = 922330885906, arrivals 162/292. -/
theorem cell18_arrivals :
    iter 162 922330885906 = 1 ∧ iter 292 8300977973153 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 922330885906 ↔ P 8300977973153 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 291, value 2. -/
theorem cell18_meet : iter 291 922330885906 = iter 291 8300977973153 := by
  decide +kernel
/-- Cell 28 at j = 3054: u = 409824419 + 3054*452984832 = 1383825501347, B = 797083488775954, arrivals 278/232. -/
theorem cell28_arrivals :
    iter 278 797083488775954 = 1 ∧ iter 232 7173751398983585 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 797083488775954 ↔ P 7173751398983585 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 277, value 2. -/
theorem cell28_meet : iter 277 797083488775954 = iter 277 7173751398983585 := by
  decide +kernel
/-- The 1 opposite-parity cells at j = 3054: [12]. -/
theorem never_meet_cells (k : Nat) :
    iter k 14414802706 ≠ iter k 129733224353 :=
  cell12_never_meet k

end GuardedOutstandingJ3054
