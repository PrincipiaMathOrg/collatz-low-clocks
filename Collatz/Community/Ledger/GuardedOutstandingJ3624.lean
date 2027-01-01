set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3624.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3624, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3624 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3624.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3624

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










/-- Cell 0 at j = 3624: u = 0 + 3624*2 = 7248, B = 4174930, arrivals 119/92. -/
theorem cell0_arrivals :
    iter 119 4174930 = 1 ∧ iter 92 37574369 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4174930 ↔ P 37574369 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4174930 ≠ iter k 37574369 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3624: u = 1 + 3624*4 = 14497, B = 8350354, arrivals 120/139. -/
theorem cell1_arrivals :
    iter 120 8350354 = 1 ∧ iter 139 75153185 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8350354 ↔ P 75153185 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 8350354 ≠ iter k 75153185 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3624: u = 7 + 3624*8 = 28999, B = 16703506, arrivals 113/159. -/
theorem cell2_arrivals :
    iter 113 16703506 = 1 ∧ iter 159 150331553 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16703506 ↔ P 150331553 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 158, value 2. -/
theorem cell2_meet : iter 158 16703506 = iter 158 150331553 := by
  decide +kernel
/-- Cell 3 at j = 3624: u = 11 + 3624*16 = 57995, B = 33405202, arrivals 198/95. -/
theorem cell3_arrivals :
    iter 198 33405202 = 1 ∧ iter 95 300646817 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33405202 ↔ P 300646817 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 33405202 ≠ iter k 300646817 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3624: u = 19 + 3624*32 = 115987, B = 66808594, arrivals 142/142. -/
theorem cell4_arrivals :
    iter 142 66808594 = 1 ∧ iter 142 601277345 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 66808594 ↔ P 601277345 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 26, value 4761569. -/
theorem cell4_meet : iter 26 66808594 = iter 26 601277345 := by
  decide +kernel
/-- Cell 5 at j = 3624: u = 3 + 3624*64 = 231939, B = 133596946, arrivals 97/200. -/
theorem cell5_arrivals :
    iter 97 133596946 = 1 ∧ iter 200 1202372513 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 133596946 ↔ P 1202372513 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 133596946 ≠ iter k 1202372513 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3624: u = 99 + 3624*128 = 463971, B = 267247378, arrivals 125/201. -/
theorem cell6_arrivals :
    iter 125 267247378 = 1 ∧ iter 201 2405226401 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 267247378 ↔ P 2405226401 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 200, value 2. -/
theorem cell6_meet : iter 200 267247378 = iter 200 2405226401 := by
  decide +kernel
/-- Cell 7 at j = 3624: u = 35 + 3624*256 = 927779, B = 534400786, arrivals 99/99. -/
theorem cell7_arrivals :
    iter 99 534400786 = 1 ∧ iter 99 4809607073 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 534400786 ↔ P 4809607073 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 53500421. -/
theorem cell7_meet : iter 16 534400786 = iter 16 4809607073 := by
  decide +kernel
/-- Cell 8 at j = 3624: u = 419 + 3624*512 = 1855907, B = 1069002514, arrivals 203/203. -/
theorem cell8_arrivals :
    iter 203 1069002514 = 1 ∧ iter 203 9621022625 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1069002514 ↔ P 9621022625 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 80265719. -/
theorem cell8_meet : iter 18 1069002514 = iter 18 9621022625 := by
  decide +kernel
/-- Cell 9 at j = 3624: u = 675 + 3624*1024 = 3711651, B = 2137911058, arrivals 223/131. -/
theorem cell9_arrivals :
    iter 223 2137911058 = 1 ∧ iter 131 19241199521 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2137911058 ↔ P 19241199521 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 222, value 2. -/
theorem cell9_meet : iter 222 2137911058 = iter 222 19241199521 := by
  decide +kernel
/-- Cell 10 at j = 3624: u = 163 + 3624*2048 = 7422115, B = 4275138322, arrivals 102/205. -/
theorem cell10_arrivals :
    iter 102 4275138322 = 1 ∧ iter 205 38476244897 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4275138322 ↔ P 38476244897 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4275138322 ≠ iter k 38476244897 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3624: u = 1187 + 3624*4096 = 14845091, B = 8550772498, arrivals 130/149. -/
theorem cell11_arrivals :
    iter 130 8550772498 = 1 ∧ iter 149 76956952481 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8550772498 ↔ P 76956952481 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 8550772498 ≠ iter k 76956952481 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3624: u = 7331 + 3624*8192 = 29695139, B = 17104400146, arrivals 207/207. -/
theorem cell12_arrivals :
    iter 207 17104400146 = 1 ∧ iter 207 153939601313 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17104400146 ↔ P 153939601313 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 130, value 389. -/
theorem cell12_meet : iter 130 17104400146 = iter 130 153939601313 := by
  decide +kernel
/-- Cell 13 at j = 3624: u = 3235 + 3624*16384 = 59378851, B = 34202218258, arrivals 105/219. -/
theorem cell13_arrivals :
    iter 105 34202218258 = 1 ∧ iter 219 307819964321 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34202218258 ↔ P 307819964321 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 218, value 2. -/
theorem cell13_meet : iter 218 34202218258 = iter 218 307819964321 := by
  decide +kernel
/-- Cell 14 at j = 3624: u = 11427 + 3624*32768 = 118762659, B = 68407291666, arrivals 106/133. -/
theorem cell14_arrivals :
    iter 106 68407291666 = 1 ∧ iter 133 615665624993 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 68407291666 ↔ P 615665624993 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 68407291666 ≠ iter k 615665624993 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3624: u = 27811 + 3624*131072 = 475032739, B = 273618857746, arrivals 154/276. -/
theorem cell16_arrivals :
    iter 154 273618857746 = 1 ∧ iter 276 2462569719713 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 273618857746 ↔ P 2462569719713 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 275, value 2. -/
theorem cell16_meet : iter 275 273618857746 = iter 275 2462569719713 := by
  decide +kernel
/-- Cell 17 at j = 3624: u = 224419 + 3624*262144 = 950234275, B = 547334942482, arrivals 269/212. -/
theorem cell17_arrivals :
    iter 269 547334942482 = 1 ∧ iter 212 4926014482337 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 547334942482 ↔ P 4926014482337 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 547334942482 ≠ iter k 4926014482337 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3624: u = 93347 + 3624*524288 = 1900113059, B = 1094465122066, arrivals 124/124. -/
theorem cell18_arrivals :
    iter 124 1094465122066 = 1 ∧ iter 124 9850186098593 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1094465122066 ↔ P 9850186098593 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 96, value 367301. -/
theorem cell18_meet : iter 96 1094465122066 = iter 96 9850186098593 := by
  decide +kernel
/-- Cell 28 at j = 3624: u = 409824419 + 3624*452984832 = 1642026855587, B = 945807468818194, arrivals 180/180. -/
theorem cell28_arrivals :
    iter 180 945807468818194 = 1 ∧ iter 180 8512267219363745 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 945807468818194 ↔ P 8512267219363745 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 38, value 444349027712. -/
theorem cell28_meet : iter 38 945807468818194 = iter 38 8512267219363745 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 3624: [0, 1, 3, 5, 10, 11, 14, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4174930 ≠ iter k 37574369 ∧
    iter k 8350354 ≠ iter k 75153185 ∧
    iter k 33405202 ≠ iter k 300646817 ∧
    iter k 133596946 ≠ iter k 1202372513 ∧
    iter k 4275138322 ≠ iter k 38476244897 ∧
    iter k 8550772498 ≠ iter k 76956952481 ∧
    iter k 68407291666 ≠ iter k 615665624993 ∧
    iter k 547334942482 ≠ iter k 4926014482337 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell3_never_meet k, cell5_never_meet k, cell10_never_meet k, cell11_never_meet k, cell14_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ3624
