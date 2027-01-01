set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1747.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1747, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1747 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1747.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1747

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










/-- Cell 0 at j = 1747: u = 0 + 1747*2 = 3494, B = 2012626, arrivals 140/167. -/
theorem cell0_arrivals :
    iter 140 2012626 = 1 ∧ iter 167 18113633 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2012626 ↔ P 18113633 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2012626 ≠ iter k 18113633 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1747: u = 1 + 1747*4 = 6989, B = 4025746, arrivals 65/65. -/
theorem cell1_arrivals :
    iter 65 4025746 = 1 ∧ iter 65 36231713 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4025746 ↔ P 36231713 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 43, value 533. -/
theorem cell1_meet : iter 43 4025746 = iter 43 36231713 := by
  decide +kernel
/-- Cell 2 at j = 1747: u = 7 + 1747*8 = 13983, B = 8054290, arrivals 131/142. -/
theorem cell2_arrivals :
    iter 131 8054290 = 1 ∧ iter 142 72488609 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8054290 ↔ P 72488609 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 8054290 ≠ iter k 72488609 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1747: u = 11 + 1747*16 = 27963, B = 16106770, arrivals 143/178. -/
theorem cell3_arrivals :
    iter 143 16106770 = 1 ∧ iter 178 144960929 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16106770 ↔ P 144960929 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 16106770 ≠ iter k 144960929 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1747: u = 19 + 1747*32 = 55923, B = 32211730, arrivals 144/144. -/
theorem cell4_arrivals :
    iter 144 32211730 = 1 ∧ iter 144 289905569 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32211730 ↔ P 289905569 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 51, value 36362. -/
theorem cell4_meet : iter 51 32211730 = iter 51 289905569 := by
  decide +kernel
/-- Cell 5 at j = 1747: u = 3 + 1747*64 = 111811, B = 64403218, arrivals 118/118. -/
theorem cell5_arrivals :
    iter 118 64403218 = 1 ∧ iter 118 579628961 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 64403218 ↔ P 579628961 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 42, value 12407354. -/
theorem cell5_meet : iter 42 64403218 = iter 42 579628961 := by
  decide +kernel
/-- Cell 6 at j = 1747: u = 99 + 1747*128 = 223715, B = 128859922, arrivals 154/84. -/
theorem cell6_arrivals :
    iter 154 128859922 = 1 ∧ iter 84 1159739297 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 128859922 ↔ P 1159739297 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 153, value 2. -/
theorem cell6_meet : iter 153 128859922 = iter 153 1159739297 := by
  decide +kernel
/-- Cell 7 at j = 1747: u = 35 + 1747*256 = 447267, B = 257625874, arrivals 128/128. -/
theorem cell7_arrivals :
    iter 128 257625874 = 1 ∧ iter 128 2318632865 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 257625874 ↔ P 2318632865 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 19, value 87046913. -/
theorem cell7_meet : iter 19 257625874 = iter 19 2318632865 := by
  decide +kernel
/-- Cell 8 at j = 1747: u = 419 + 1747*512 = 894883, B = 515452690, arrivals 86/175. -/
theorem cell8_arrivals :
    iter 86 515452690 = 1 ∧ iter 175 4639074209 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 515452690 ↔ P 4639074209 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 515452690 ≠ iter k 4639074209 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1747: u = 675 + 1747*1024 = 1789603, B = 1030811410, arrivals 149/149. -/
theorem cell9_arrivals :
    iter 149 1030811410 = 1 ∧ iter 149 9277302689 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1030811410 ↔ P 9277302689 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 56, value 109088. -/
theorem cell9_meet : iter 56 1030811410 = iter 56 9277302689 := by
  decide +kernel
/-- Cell 10 at j = 1747: u = 163 + 1747*2048 = 3578019, B = 2060939026, arrivals 123/177. -/
theorem cell10_arrivals :
    iter 123 2060939026 = 1 ∧ iter 177 18548451233 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2060939026 ↔ P 18548451233 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 176, value 2. -/
theorem cell10_meet : iter 176 2060939026 = iter 176 18548451233 := by
  decide +kernel
/-- Cell 11 at j = 1747: u = 1187 + 1747*4096 = 7156899, B = 4122373906, arrivals 105/105. -/
theorem cell11_arrivals :
    iter 105 4122373906 = 1 ∧ iter 105 37101365153 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4122373906 ↔ P 37101365153 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 82, value 1154. -/
theorem cell11_meet : iter 82 4122373906 = iter 82 37101365153 := by
  decide +kernel
/-- Cell 12 at j = 1747: u = 7331 + 1747*8192 = 14318755, B = 8247602962, arrivals 160/179. -/
theorem cell12_arrivals :
    iter 160 8247602962 = 1 ∧ iter 179 74228426657 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8247602962 ↔ P 74228426657 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 8247602962 ≠ iter k 74228426657 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1747: u = 3235 + 1747*16384 = 28626083, B = 16488623890, arrivals 126/245. -/
theorem cell13_arrivals :
    iter 126 16488623890 = 1 ∧ iter 245 148397615009 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16488623890 ↔ P 148397615009 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 16488623890 ≠ iter k 148397615009 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1747: u = 11427 + 1747*32768 = 57257123, B = 32980102930, arrivals 181/227. -/
theorem cell14_arrivals :
    iter 181 32980102930 = 1 ∧ iter 227 296820926369 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32980102930 ↔ P 296820926369 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 226, value 2. -/
theorem cell14_meet : iter 226 32980102930 = iter 226 296820926369 := by
  decide +kernel
/-- Cell 16 at j = 1747: u = 27811 + 1747*131072 = 229010595, B = 131910102802, arrivals 110/110. -/
theorem cell16_arrivals :
    iter 110 131910102802 = 1 ∧ iter 110 1187190925217 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 131910102802 ↔ P 1187190925217 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 30, value 587591840. -/
theorem cell16_meet : iter 30 131910102802 = iter 30 1187190925217 := by
  decide +kernel
/-- Cell 17 at j = 1747: u = 224419 + 1747*262144 = 458189987, B = 263917432594, arrivals 244/184. -/
theorem cell17_arrivals :
    iter 244 263917432594 = 1 ∧ iter 184 2375256893345 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 263917432594 ↔ P 2375256893345 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 243, value 2. -/
theorem cell17_meet : iter 243 263917432594 = iter 243 2375256893345 := by
  decide +kernel
/-- Cell 18 at j = 1747: u = 93347 + 1747*524288 = 916024483, B = 527630102290, arrivals 204/166. -/
theorem cell18_arrivals :
    iter 204 527630102290 = 1 ∧ iter 166 4748670920609 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 527630102290 ↔ P 4748670920609 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 203, value 2. -/
theorem cell18_meet : iter 203 527630102290 = iter 203 4748670920609 := by
  decide +kernel
/-- Cell 28 at j = 1747: u = 409824419 + 1747*452984832 = 791774325923, B = 456062011731730, arrivals 190/247. -/
theorem cell28_arrivals :
    iter 190 456062011731730 = 1 ∧ iter 247 4104558105585569 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 456062011731730 ↔ P 4104558105585569 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 456062011731730 ≠ iter k 4104558105585569 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 1747: [0, 2, 3, 8, 12, 13, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2012626 ≠ iter k 18113633 ∧
    iter k 8054290 ≠ iter k 72488609 ∧
    iter k 16106770 ≠ iter k 144960929 ∧
    iter k 515452690 ≠ iter k 4639074209 ∧
    iter k 8247602962 ≠ iter k 74228426657 ∧
    iter k 16488623890 ≠ iter k 148397615009 ∧
    iter k 456062011731730 ≠ iter k 4104558105585569 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell3_never_meet k, cell8_never_meet k, cell12_never_meet k, cell13_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1747
