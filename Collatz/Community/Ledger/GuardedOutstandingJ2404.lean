set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2404.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2404, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2404 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2404.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2404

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










/-- Cell 0 at j = 2404: u = 0 + 2404*2 = 4808, B = 2769490, arrivals 104/123. -/
theorem cell0_arrivals :
    iter 104 2769490 = 1 ∧ iter 123 24925409 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2769490 ↔ P 24925409 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2769490 ≠ iter k 24925409 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2404: u = 1 + 2404*4 = 9617, B = 5539474, arrivals 151/108. -/
theorem cell1_arrivals :
    iter 151 5539474 = 1 ∧ iter 108 49855265 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5539474 ↔ P 49855265 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 5539474 ≠ iter k 49855265 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2404: u = 7 + 2404*8 = 19239, B = 11081746, arrivals 152/60. -/
theorem cell2_arrivals :
    iter 152 11081746 = 1 ∧ iter 60 99735713 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11081746 ↔ P 99735713 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 151, value 2. -/
theorem cell2_meet : iter 151 11081746 = iter 151 99735713 := by
  decide +kernel
/-- Cell 3 at j = 2404: u = 11 + 2404*16 = 38475, B = 22161682, arrivals 218/110. -/
theorem cell3_arrivals :
    iter 218 22161682 = 1 ∧ iter 110 199455137 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22161682 ↔ P 199455137 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 217, value 2. -/
theorem cell3_meet : iter 217 22161682 = iter 217 199455137 := by
  decide +kernel
/-- Cell 4 at j = 2404: u = 19 + 2404*32 = 76947, B = 44321554, arrivals 111/62. -/
theorem cell4_arrivals :
    iter 111 44321554 = 1 ∧ iter 62 398893985 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 44321554 ↔ P 398893985 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 44321554 ≠ iter k 398893985 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2404: u = 3 + 2404*64 = 153859, B = 88622866, arrivals 147/98. -/
theorem cell5_arrivals :
    iter 147 88622866 = 1 ∧ iter 98 797605793 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 88622866 ↔ P 797605793 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 88622866 ≠ iter k 797605793 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2404: u = 99 + 2404*128 = 307811, B = 177299218, arrivals 156/156. -/
theorem cell6_arrivals :
    iter 156 177299218 = 1 ∧ iter 156 1595692961 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 177299218 ↔ P 1595692961 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 71, value 1253. -/
theorem cell6_meet : iter 71 177299218 = iter 71 1595692961 := by
  decide +kernel
/-- Cell 7 at j = 2404: u = 35 + 2404*256 = 615459, B = 354504466, arrivals 111/111. -/
theorem cell7_arrivals :
    iter 111 354504466 = 1 ∧ iter 111 3190540193 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 354504466 ↔ P 3190540193 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 35490476. -/
theorem cell7_meet : iter 16 354504466 = iter 16 3190540193 := by
  decide +kernel
/-- Cell 8 at j = 2404: u = 419 + 2404*512 = 1231267, B = 709209874, arrivals 66/223. -/
theorem cell8_arrivals :
    iter 66 709209874 = 1 ∧ iter 223 6382888865 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 709209874 ↔ P 6382888865 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 709209874 ≠ iter k 6382888865 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2404: u = 675 + 2404*1024 = 2462371, B = 1418325778, arrivals 186/205. -/
theorem cell9_arrivals :
    iter 186 1418325778 = 1 ∧ iter 205 12764932001 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1418325778 ↔ P 12764932001 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1418325778 ≠ iter k 12764932001 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2404: u = 163 + 2404*2048 = 4923555, B = 2835967762, arrivals 133/255. -/
theorem cell10_arrivals :
    iter 133 2835967762 = 1 ∧ iter 255 25523709857 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2835967762 ↔ P 25523709857 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 254, value 2. -/
theorem cell10_meet : iter 254 2835967762 = iter 254 25523709857 := by
  decide +kernel
/-- Cell 11 at j = 2404: u = 1187 + 2404*4096 = 9847971, B = 5672431378, arrivals 134/134. -/
theorem cell11_arrivals :
    iter 134 5672431378 = 1 ∧ iter 134 51051882401 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5672431378 ↔ P 51051882401 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 53, value 4802348. -/
theorem cell11_meet : iter 53 5672431378 = iter 53 51051882401 := by
  decide +kernel
/-- Cell 12 at j = 2404: u = 7331 + 2404*8192 = 19700899, B = 11347717906, arrivals 162/189. -/
theorem cell12_arrivals :
    iter 162 11347717906 = 1 ∧ iter 189 102129461153 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11347717906 ↔ P 102129461153 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 11347717906 ≠ iter k 102129461153 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2404: u = 3235 + 2404*16384 = 39390371, B = 22688853778, arrivals 120/120. -/
theorem cell13_arrivals :
    iter 120 22688853778 = 1 ∧ iter 120 204199684001 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22688853778 ↔ P 204199684001 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 92, value 1505. -/
theorem cell13_meet : iter 92 22688853778 = iter 92 204199684001 := by
  decide +kernel
/-- Cell 14 at j = 2404: u = 11427 + 2404*32768 = 78785699, B = 45380562706, arrivals 259/294. -/
theorem cell14_arrivals :
    iter 259 45380562706 = 1 ∧ iter 294 408425064353 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 45380562706 ↔ P 408425064353 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 45380562706 ≠ iter k 408425064353 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2404: u = 27811 + 2404*131072 = 315124899, B = 181511941906, arrivals 185/185. -/
theorem cell16_arrivals :
    iter 185 181511941906 = 1 ∧ iter 185 1633607477153 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 181511941906 ↔ P 1633607477153 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 110, value 2711. -/
theorem cell16_meet : iter 110 181511941906 = iter 110 1633607477153 := by
  decide +kernel
/-- Cell 17 at j = 2404: u = 224419 + 2404*262144 = 630418595, B = 363121110802, arrivals 124/140. -/
theorem cell17_arrivals :
    iter 124 363121110802 = 1 ∧ iter 140 3268089997217 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 363121110802 ↔ P 3268089997217 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 139, value 2. -/
theorem cell17_meet : iter 139 363121110802 = iter 139 3268089997217 := by
  decide +kernel
/-- Cell 18 at j = 2404: u = 93347 + 2404*524288 = 1260481699, B = 726037458706, arrivals 241/241. -/
theorem cell18_arrivals :
    iter 241 726037458706 = 1 ∧ iter 241 6534337128353 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 726037458706 ↔ P 6534337128353 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 43, value 287802335. -/
theorem cell18_meet : iter 43 726037458706 = iter 43 6534337128353 := by
  decide +kernel
/-- Cell 28 at j = 2404: u = 409824419 + 2404*452984832 = 1089385360547, B = 627485967675154, arrivals 238/214. -/
theorem cell28_arrivals :
    iter 238 627485967675154 = 1 ∧ iter 214 5647373709076385 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 627485967675154 ↔ P 5647373709076385 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 237, value 2. -/
theorem cell28_meet : iter 237 627485967675154 = iter 237 5647373709076385 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 2404: [0, 1, 4, 5, 8, 9, 12, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2769490 ≠ iter k 24925409 ∧
    iter k 5539474 ≠ iter k 49855265 ∧
    iter k 44321554 ≠ iter k 398893985 ∧
    iter k 88622866 ≠ iter k 797605793 ∧
    iter k 709209874 ≠ iter k 6382888865 ∧
    iter k 1418325778 ≠ iter k 12764932001 ∧
    iter k 11347717906 ≠ iter k 102129461153 ∧
    iter k 45380562706 ≠ iter k 408425064353 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell4_never_meet k, cell5_never_meet k, cell8_never_meet k, cell9_never_meet k, cell12_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ2404
