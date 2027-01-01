set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3116.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3116, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3116 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3116.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3116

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










/-- Cell 0 at j = 3116: u = 0 + 3116*2 = 6232, B = 3589714, arrivals 68/171. -/
theorem cell0_arrivals :
    iter 68 3589714 = 1 ∧ iter 171 32307425 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3589714 ↔ P 32307425 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3589714 ≠ iter k 32307425 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3116: u = 1 + 3116*4 = 12465, B = 7179922, arrivals 69/172. -/
theorem cell1_arrivals :
    iter 69 7179922 = 1 ∧ iter 172 64619297 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7179922 ↔ P 64619297 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 7179922 ≠ iter k 64619297 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3116: u = 7 + 3116*8 = 24935, B = 14362642, arrivals 127/219. -/
theorem cell2_arrivals :
    iter 127 14362642 = 1 ∧ iter 219 129263777 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14362642 ↔ P 129263777 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 218, value 2. -/
theorem cell2_meet : iter 218 14362642 = iter 218 129263777 := by
  decide +kernel
/-- Cell 3 at j = 3116: u = 11 + 3116*16 = 49867, B = 28723474, arrivals 128/174. -/
theorem cell3_arrivals :
    iter 128 28723474 = 1 ∧ iter 174 258511265 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28723474 ↔ P 258511265 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 173, value 2. -/
theorem cell3_meet : iter 173 28723474 = iter 173 258511265 := by
  decide +kernel
/-- Cell 4 at j = 3116: u = 19 + 3116*32 = 99731, B = 57445138, arrivals 91/137. -/
theorem cell4_arrivals :
    iter 91 57445138 = 1 ∧ iter 137 517006241 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 57445138 ↔ P 517006241 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 136, value 2. -/
theorem cell4_meet : iter 136 57445138 = iter 136 517006241 := by
  decide +kernel
/-- Cell 5 at j = 3116: u = 3 + 3116*64 = 199427, B = 114870034, arrivals 168/73. -/
theorem cell5_arrivals :
    iter 168 114870034 = 1 ∧ iter 73 1033830305 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 114870034 ↔ P 1033830305 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 114870034 ≠ iter k 1033830305 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3116: u = 99 + 3116*128 = 398947, B = 229793554, arrivals 177/177. -/
theorem cell6_arrivals :
    iter 177 229793554 = 1 ∧ iter 177 2068141985 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 229793554 ↔ P 2068141985 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 21, value 19410725. -/
theorem cell6_meet : iter 21 229793554 = iter 21 2068141985 := by
  decide +kernel
/-- Cell 7 at j = 3116: u = 35 + 3116*256 = 797731, B = 459493138, arrivals 178/178. -/
theorem cell7_arrivals :
    iter 178 459493138 = 1 ∧ iter 178 4135438241 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 459493138 ↔ P 4135438241 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 46001198. -/
theorem cell7_meet : iter 16 459493138 = iter 16 4135438241 := by
  decide +kernel
/-- Cell 8 at j = 3116: u = 419 + 3116*512 = 1595811, B = 919187218, arrivals 255/217. -/
theorem cell8_arrivals :
    iter 255 919187218 = 1 ∧ iter 217 8272684961 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 919187218 ↔ P 8272684961 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 254, value 2. -/
theorem cell8_meet : iter 254 919187218 = iter 254 8272684961 := by
  decide +kernel
/-- Cell 9 at j = 3116: u = 675 + 3116*1024 = 3191459, B = 1838280466, arrivals 96/180. -/
theorem cell9_arrivals :
    iter 96 1838280466 = 1 ∧ iter 180 16544524193 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1838280466 ↔ P 16544524193 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 179, value 2. -/
theorem cell9_meet : iter 179 1838280466 = iter 179 16544524193 := by
  decide +kernel
/-- Cell 10 at j = 3116: u = 163 + 3116*2048 = 6381731, B = 3675877138, arrivals 173/162. -/
theorem cell10_arrivals :
    iter 173 3675877138 = 1 ∧ iter 162 33082894241 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3675877138 ↔ P 33082894241 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3675877138 ≠ iter k 33082894241 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3116: u = 1187 + 3116*4096 = 12764323, B = 7352250130, arrivals 98/98. -/
theorem cell11_arrivals :
    iter 98 7352250130 = 1 ∧ iter 98 66170251169 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7352250130 ↔ P 66170251169 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 29, value 21833669. -/
theorem cell11_meet : iter 29 7352250130 = iter 29 66170251169 := by
  decide +kernel
/-- Cell 12 at j = 3116: u = 7331 + 3116*8192 = 25533603, B = 14707355410, arrivals 191/221. -/
theorem cell12_arrivals :
    iter 191 14707355410 = 1 ∧ iter 221 132366198689 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14707355410 ↔ P 132366198689 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 220, value 2. -/
theorem cell12_meet : iter 220 14707355410 = iter 220 132366198689 := by
  decide +kernel
/-- Cell 13 at j = 3116: u = 3235 + 3116*16384 = 51055779, B = 29408128786, arrivals 279/260. -/
theorem cell13_arrivals :
    iter 279 29408128786 = 1 ∧ iter 260 264673159073 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29408128786 ↔ P 264673159073 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 29408128786 ≠ iter k 264673159073 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3116: u = 11427 + 3116*32768 = 102116515, B = 58819112722, arrivals 185/166. -/
theorem cell14_arrivals :
    iter 185 58819112722 = 1 ∧ iter 166 529372014497 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 58819112722 ↔ P 529372014497 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 58819112722 ≠ iter k 529372014497 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3116: u = 27811 + 3116*131072 = 408448163, B = 235266141970, arrivals 233/168. -/
theorem cell16_arrivals :
    iter 233 235266141970 = 1 ∧ iter 168 2117395277729 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 235266141970 ↔ P 2117395277729 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 235266141970 ≠ iter k 2117395277729 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3116: u = 224419 + 3116*262144 = 817065123, B = 470629510930, arrivals 115/234. -/
theorem cell17_arrivals :
    iter 115 470629510930 = 1 ∧ iter 234 4235665598369 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 470629510930 ↔ P 4235665598369 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 470629510930 ≠ iter k 4235665598369 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3116: u = 93347 + 3116*524288 = 1633774755, B = 941054258962, arrivals 235/235. -/
theorem cell18_arrivals :
    iter 235 941054258962 = 1 ∧ iter 235 8469488330657 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 941054258962 ↔ P 8469488330657 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 73, value 14955131. -/
theorem cell18_meet : iter 73 941054258962 = iter 73 8469488330657 := by
  decide +kernel
/-- Cell 28 at j = 3116: u = 409824419 + 3116*452984832 = 1411910560931, B = 813260483096338, arrivals 232/202. -/
theorem cell28_arrivals :
    iter 232 813260483096338 = 1 ∧ iter 202 7319344347867041 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 813260483096338 ↔ P 7319344347867041 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 231, value 2. -/
theorem cell28_meet : iter 231 813260483096338 = iter 231 7319344347867041 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 3116: [0, 1, 5, 10, 13, 14, 16, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3589714 ≠ iter k 32307425 ∧
    iter k 7179922 ≠ iter k 64619297 ∧
    iter k 114870034 ≠ iter k 1033830305 ∧
    iter k 3675877138 ≠ iter k 33082894241 ∧
    iter k 29408128786 ≠ iter k 264673159073 ∧
    iter k 58819112722 ≠ iter k 529372014497 ∧
    iter k 235266141970 ≠ iter k 2117395277729 ∧
    iter k 470629510930 ≠ iter k 4235665598369 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell5_never_meet k, cell10_never_meet k, cell13_never_meet k, cell14_never_meet k, cell16_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ3116
