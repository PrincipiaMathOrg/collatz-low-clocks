set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3470.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3470, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3470 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3470.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3470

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










/-- Cell 0 at j = 3470: u = 0 + 3470*2 = 6940, B = 3997522, arrivals 141/79. -/
theorem cell0_arrivals :
    iter 141 3997522 = 1 ∧ iter 79 35977697 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3997522 ↔ P 35977697 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 140, value 2. -/
theorem cell0_meet : iter 140 3997522 = iter 140 35977697 := by
  decide +kernel
/-- Cell 1 at j = 3470: u = 1 + 3470*4 = 13881, B = 7995538, arrivals 169/96. -/
theorem cell1_arrivals :
    iter 169 7995538 = 1 ∧ iter 96 71959841 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7995538 ↔ P 71959841 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 7995538 ≠ iter k 71959841 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3470: u = 7 + 3470*8 = 27767, B = 15993874, arrivals 151/170. -/
theorem cell2_arrivals :
    iter 151 15993874 = 1 ∧ iter 170 143944865 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15993874 ↔ P 143944865 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 15993874 ≠ iter k 143944865 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3470: u = 11 + 3470*16 = 55531, B = 31985938, arrivals 152/133. -/
theorem cell3_arrivals :
    iter 152 31985938 = 1 ∧ iter 133 287873441 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31985938 ↔ P 287873441 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 31985938 ≠ iter k 287873441 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3470: u = 19 + 3470*32 = 111059, B = 63970066, arrivals 99/99. -/
theorem cell4_arrivals :
    iter 99 63970066 = 1 ∧ iter 99 575730593 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 63970066 ↔ P 575730593 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 28, value 1139816. -/
theorem cell4_meet : iter 28 63970066 = iter 28 575730593 := by
  decide +kernel
/-- Cell 5 at j = 3470: u = 3 + 3470*64 = 222083, B = 127919890, arrivals 173/173. -/
theorem cell5_arrivals :
    iter 173 127919890 = 1 ∧ iter 173 1151279009 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 127919890 ↔ P 1151279009 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 40, value 45074. -/
theorem cell5_meet : iter 40 127919890 = iter 40 1151279009 := by
  decide +kernel
/-- Cell 6 at j = 3470: u = 99 + 3470*128 = 444259, B = 255893266, arrivals 85/193. -/
theorem cell6_arrivals :
    iter 85 255893266 = 1 ∧ iter 193 2303039393 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 255893266 ↔ P 2303039393 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 192, value 2. -/
theorem cell6_meet : iter 192 255893266 = iter 192 2303039393 := by
  decide +kernel
/-- Cell 7 at j = 3470: u = 35 + 3470*256 = 888355, B = 511692562, arrivals 86/202. -/
theorem cell7_arrivals :
    iter 86 511692562 = 1 ∧ iter 202 4605233057 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 511692562 ↔ P 4605233057 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 201, value 2. -/
theorem cell7_meet : iter 201 511692562 = iter 201 4605233057 := by
  decide +kernel
/-- Cell 8 at j = 3470: u = 419 + 3470*512 = 1777059, B = 1023586066, arrivals 119/119. -/
theorem cell8_arrivals :
    iter 119 1023586066 = 1 ∧ iter 119 9212274593 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1023586066 ↔ P 9212274593 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 115283459. -/
theorem cell8_meet : iter 19 1023586066 = iter 19 9212274593 := by
  decide +kernel
/-- Cell 9 at j = 3470: u = 675 + 3470*1024 = 3553955, B = 2047078162, arrivals 177/177. -/
theorem cell9_arrivals :
    iter 177 2047078162 = 1 ∧ iter 177 18423703457 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2047078162 ↔ P 18423703457 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 38, value 8655626. -/
theorem cell9_meet : iter 38 2047078162 = iter 38 18423703457 := by
  decide +kernel
/-- Cell 10 at j = 3470: u = 163 + 3470*2048 = 7106723, B = 4093472530, arrivals 105/159. -/
theorem cell10_arrivals :
    iter 105 4093472530 = 1 ∧ iter 159 36841252769 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4093472530 ↔ P 36841252769 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 158, value 2. -/
theorem cell10_meet : iter 158 4093472530 = iter 158 36841252769 := by
  decide +kernel
/-- Cell 11 at j = 3470: u = 1187 + 3470*4096 = 14214307, B = 8187440914, arrivals 95/179. -/
theorem cell11_arrivals :
    iter 95 8187440914 = 1 ∧ iter 179 73686968225 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8187440914 ↔ P 73686968225 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 178, value 2. -/
theorem cell11_meet : iter 178 8187440914 = iter 178 73686968225 := by
  decide +kernel
/-- Cell 12 at j = 3470: u = 7331 + 3470*8192 = 28433571, B = 16377736978, arrivals 161/180. -/
theorem cell12_arrivals :
    iter 161 16377736978 = 1 ∧ iter 180 147399632801 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16377736978 ↔ P 147399632801 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 16377736978 ≠ iter k 147399632801 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3470: u = 3235 + 3470*16384 = 56855715, B = 32748891922, arrivals 162/200. -/
theorem cell13_arrivals :
    iter 162 32748891922 = 1 ∧ iter 200 294740027297 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32748891922 ↔ P 294740027297 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 199, value 2. -/
theorem cell13_meet : iter 199 32748891922 = iter 199 294740027297 := by
  decide +kernel
/-- Cell 14 at j = 3470: u = 11427 + 3470*32768 = 113716387, B = 65500638994, arrivals 109/125. -/
theorem cell14_arrivals :
    iter 109 65500638994 = 1 ∧ iter 125 589505750945 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 65500638994 ↔ P 589505750945 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 124, value 2. -/
theorem cell14_meet : iter 124 65500638994 = iter 124 589505750945 := by
  decide +kernel
/-- Cell 16 at j = 3470: u = 27811 + 3470*131072 = 454847651, B = 261992247058, arrivals 268/195. -/
theorem cell16_arrivals :
    iter 268 261992247058 = 1 ∧ iter 195 2357930223521 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 261992247058 ↔ P 2357930223521 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 261992247058 ≠ iter k 2357930223521 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3470: u = 224419 + 3470*262144 = 909864099, B = 524081721106, arrivals 131/212. -/
theorem cell17_arrivals :
    iter 131 524081721106 = 1 ∧ iter 212 4716735489953 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 524081721106 ↔ P 4716735489953 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 524081721106 ≠ iter k 4716735489953 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3470: u = 93347 + 3470*524288 = 1819372707, B = 1047958679314, arrivals 186/159. -/
theorem cell18_arrivals :
    iter 186 1047958679314 = 1 ∧ iter 159 9431628113825 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1047958679314 ↔ P 9431628113825 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1047958679314 ≠ iter k 9431628113825 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3470: u = 409824419 + 3470*452984832 = 1572267191459, B = 905625902280466, arrivals 191/218. -/
theorem cell28_arrivals :
    iter 191 905625902280466 = 1 ∧ iter 218 8150633120524193 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 905625902280466 ↔ P 8150633120524193 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 905625902280466 ≠ iter k 8150633120524193 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 3470: [1, 2, 3, 12, 16, 17, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 7995538 ≠ iter k 71959841 ∧
    iter k 15993874 ≠ iter k 143944865 ∧
    iter k 31985938 ≠ iter k 287873441 ∧
    iter k 16377736978 ≠ iter k 147399632801 ∧
    iter k 261992247058 ≠ iter k 2357930223521 ∧
    iter k 524081721106 ≠ iter k 4716735489953 ∧
    iter k 1047958679314 ≠ iter k 9431628113825 ∧
    iter k 905625902280466 ≠ iter k 8150633120524193 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell12_never_meet k, cell16_never_meet k, cell17_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3470
