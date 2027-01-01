set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 738.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 738, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 738 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 738.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ738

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










/-- Cell 0 at j = 738: u = 0 + 738*2 = 1476, B = 850258, arrivals 161/123. -/
theorem cell0_arrivals :
    iter 161 850258 = 1 ∧ iter 123 7652321 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 850258 ↔ P 7652321 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 160, value 2. -/
theorem cell0_meet : iter 160 850258 = iter 160 7652321 := by
  decide +kernel
/-- Cell 1 at j = 738: u = 1 + 738*4 = 2953, B = 1701010, arrivals 86/59. -/
theorem cell1_arrivals :
    iter 86 1701010 = 1 ∧ iter 59 15309089 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1701010 ↔ P 15309089 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 1701010 ≠ iter k 15309089 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 738: u = 7 + 738*8 = 5911, B = 3404818, arrivals 90/90. -/
theorem cell2_arrivals :
    iter 90 3404818 = 1 ∧ iter 90 30643361 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3404818 ↔ P 30643361 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 51, value 11531. -/
theorem cell2_meet : iter 51 3404818 = iter 51 30643361 := by
  decide +kernel
/-- Cell 3 at j = 738: u = 11 + 738*16 = 11819, B = 6807826, arrivals 107/118. -/
theorem cell3_arrivals :
    iter 107 6807826 = 1 ∧ iter 118 61270433 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6807826 ↔ P 61270433 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 6807826 ≠ iter k 61270433 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 738: u = 19 + 738*32 = 23635, B = 13613842, arrivals 127/62. -/
theorem cell4_arrivals :
    iter 127 13613842 = 1 ∧ iter 62 122524577 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13613842 ↔ P 122524577 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 13613842 ≠ iter k 122524577 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 738: u = 3 + 738*64 = 47235, B = 27207442, arrivals 66/66. -/
theorem cell5_arrivals :
    iter 66 27207442 = 1 ∧ iter 66 244866977 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27207442 ↔ P 244866977 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 51, value 3413. -/
theorem cell5_meet : iter 51 27207442 = iter 51 244866977 := by
  decide +kernel
/-- Cell 6 at j = 738: u = 99 + 738*128 = 94563, B = 54468370, arrivals 129/159. -/
theorem cell6_arrivals :
    iter 129 54468370 = 1 ∧ iter 159 490215329 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 54468370 ↔ P 490215329 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 158, value 2. -/
theorem cell6_meet : iter 158 54468370 = iter 158 490215329 := by
  decide +kernel
/-- Cell 7 at j = 738: u = 35 + 738*256 = 188963, B = 108842770, arrivals 214/92. -/
theorem cell7_arrivals :
    iter 214 108842770 = 1 ∧ iter 92 979584929 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 108842770 ↔ P 979584929 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 213, value 2. -/
theorem cell7_meet : iter 213 108842770 = iter 213 979584929 := by
  decide +kernel
/-- Cell 8 at j = 738: u = 419 + 738*512 = 378275, B = 217886482, arrivals 96/93. -/
theorem cell8_arrivals :
    iter 96 217886482 = 1 ∧ iter 93 1960978337 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 217886482 ↔ P 1960978337 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 217886482 ≠ iter k 1960978337 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 738: u = 675 + 738*1024 = 756387, B = 435678994, arrivals 170/124. -/
theorem cell9_arrivals :
    iter 170 435678994 = 1 ∧ iter 124 3921110945 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 435678994 ↔ P 3921110945 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 169, value 2. -/
theorem cell9_meet : iter 169 435678994 = iter 169 3921110945 := by
  decide +kernel
/-- Cell 10 at j = 738: u = 163 + 738*2048 = 1511587, B = 870674194, arrivals 133/133. -/
theorem cell10_arrivals :
    iter 133 870674194 = 1 ∧ iter 133 7836067745 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 870674194 ↔ P 7836067745 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 87, value 16625. -/
theorem cell10_meet : iter 87 870674194 = iter 87 7836067745 := by
  decide +kernel
/-- Cell 11 at j = 738: u = 1187 + 738*4096 = 3024035, B = 1741844242, arrivals 218/180. -/
theorem cell11_arrivals :
    iter 218 1741844242 = 1 ∧ iter 180 15676598177 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1741844242 ↔ P 15676598177 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 217, value 2. -/
theorem cell11_meet : iter 217 1741844242 = iter 217 15676598177 := by
  decide +kernel
/-- Cell 12 at j = 738: u = 7331 + 738*8192 = 6053027, B = 3486543634, arrivals 146/127. -/
theorem cell12_arrivals :
    iter 146 3486543634 = 1 ∧ iter 127 31378892705 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3486543634 ↔ P 31378892705 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 3486543634 ≠ iter k 31378892705 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 738: u = 3235 + 738*16384 = 12094627, B = 6966505234, arrivals 239/136. -/
theorem cell13_arrivals :
    iter 239 6966505234 = 1 ∧ iter 136 62698547105 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6966505234 ↔ P 62698547105 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 6966505234 ≠ iter k 62698547105 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 738: u = 11427 + 738*32768 = 24194211, B = 13935865618, arrivals 99/175. -/
theorem cell14_arrivals :
    iter 99 13935865618 = 1 ∧ iter 175 125422790561 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13935865618 ↔ P 125422790561 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 174, value 2. -/
theorem cell14_meet : iter 174 13935865618 = iter 174 125422790561 := by
  decide +kernel
/-- Cell 16 at j = 738: u = 27811 + 738*131072 = 96758947, B = 55733153554, arrivals 185/185. -/
theorem cell16_arrivals :
    iter 185 55733153554 = 1 ∧ iter 185 501598381985 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 55733153554 ↔ P 501598381985 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 31, value 124131305. -/
theorem cell16_meet : iter 31 55733153554 = iter 31 501598381985 := by
  decide +kernel
/-- Cell 17 at j = 738: u = 224419 + 738*262144 = 193686691, B = 111563534098, arrivals 132/262. -/
theorem cell17_arrivals :
    iter 132 111563534098 = 1 ∧ iter 262 1004071806881 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 111563534098 ↔ P 1004071806881 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 261, value 2. -/
theorem cell17_meet : iter 261 111563534098 = iter 261 1004071806881 := by
  decide +kernel
/-- Cell 18 at j = 738: u = 93347 + 738*524288 = 387017891, B = 222922305298, arrivals 244/160. -/
theorem cell18_arrivals :
    iter 244 222922305298 = 1 ∧ iter 160 2006300747681 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 222922305298 ↔ P 2006300747681 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 243, value 2. -/
theorem cell18_meet : iter 243 222922305298 = iter 243 2006300747681 := by
  decide +kernel
/-- Cell 28 at j = 738: u = 409824419 + 738*452984832 = 334712630435, B = 192794475130642, arrivals 157/276. -/
theorem cell28_arrivals :
    iter 157 192794475130642 = 1 ∧ iter 276 1735150276175777 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 192794475130642 ↔ P 1735150276175777 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 192794475130642 ≠ iter k 1735150276175777 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 738: [1, 3, 4, 8, 12, 13, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1701010 ≠ iter k 15309089 ∧
    iter k 6807826 ≠ iter k 61270433 ∧
    iter k 13613842 ≠ iter k 122524577 ∧
    iter k 217886482 ≠ iter k 1960978337 ∧
    iter k 3486543634 ≠ iter k 31378892705 ∧
    iter k 6966505234 ≠ iter k 62698547105 ∧
    iter k 192794475130642 ≠ iter k 1735150276175777 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell4_never_meet k, cell8_never_meet k, cell12_never_meet k, cell13_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ738
