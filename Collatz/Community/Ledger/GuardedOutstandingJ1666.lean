set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1666.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1666, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1666 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1666.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1666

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










/-- Cell 0 at j = 1666: u = 0 + 1666*2 = 3332, B = 1919314, arrivals 140/67. -/
theorem cell0_arrivals :
    iter 140 1919314 = 1 ∧ iter 67 17273825 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1919314 ↔ P 17273825 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1919314 ≠ iter k 17273825 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1666: u = 1 + 1666*4 = 6665, B = 3839122, arrivals 141/84. -/
theorem cell1_arrivals :
    iter 141 3839122 = 1 ∧ iter 84 34552097 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3839122 ↔ P 34552097 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 3839122 ≠ iter k 34552097 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1666: u = 7 + 1666*8 = 13335, B = 7681042, arrivals 96/96. -/
theorem cell2_arrivals :
    iter 96 7681042 = 1 ∧ iter 96 69129377 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7681042 ↔ P 69129377 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 72, value 2198. -/
theorem cell2_meet : iter 72 7681042 = iter 72 69129377 := by
  decide +kernel
/-- Cell 3 at j = 1666: u = 11 + 1666*16 = 26667, B = 15360274, arrivals 135/135. -/
theorem cell3_arrivals :
    iter 135 15360274 = 1 ∧ iter 135 138242465 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15360274 ↔ P 138242465 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 27, value 1642133. -/
theorem cell3_meet : iter 27 15360274 = iter 27 138242465 := by
  decide +kernel
/-- Cell 4 at j = 1666: u = 19 + 1666*32 = 53331, B = 30718738, arrivals 71/163. -/
theorem cell4_arrivals :
    iter 71 30718738 = 1 ∧ iter 163 276468641 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30718738 ↔ P 276468641 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 162, value 2. -/
theorem cell4_meet : iter 162 30718738 = iter 162 276468641 := by
  decide +kernel
/-- Cell 5 at j = 1666: u = 3 + 1666*64 = 106627, B = 61417234, arrivals 183/164. -/
theorem cell5_arrivals :
    iter 183 61417234 = 1 ∧ iter 164 552755105 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 61417234 ↔ P 552755105 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 61417234 ≠ iter k 552755105 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1666: u = 99 + 1666*128 = 213347, B = 122887954, arrivals 92/141. -/
theorem cell6_arrivals :
    iter 92 122887954 = 1 ∧ iter 141 1105991585 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 122887954 ↔ P 1105991585 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 122887954 ≠ iter k 1105991585 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1666: u = 35 + 1666*256 = 426531, B = 245681938, arrivals 158/142. -/
theorem cell7_arrivals :
    iter 158 245681938 = 1 ∧ iter 142 2211137441 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 245681938 ↔ P 2211137441 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 157, value 2. -/
theorem cell7_meet : iter 157 245681938 = iter 157 2211137441 := by
  decide +kernel
/-- Cell 8 at j = 1666: u = 419 + 1666*512 = 853411, B = 491564818, arrivals 159/102. -/
theorem cell8_arrivals :
    iter 159 491564818 = 1 ∧ iter 102 4424083361 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 491564818 ↔ P 4424083361 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 491564818 ≠ iter k 4424083361 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1666: u = 675 + 1666*1024 = 1706659, B = 983035666, arrivals 149/141. -/
theorem cell9_arrivals :
    iter 149 983035666 = 1 ∧ iter 141 8847320993 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 983035666 ↔ P 8847320993 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 148, value 2. -/
theorem cell9_meet : iter 148 983035666 = iter 148 8847320993 := by
  decide +kernel
/-- Cell 10 at j = 1666: u = 163 + 1666*2048 = 3412131, B = 1965387538, arrivals 145/142. -/
theorem cell10_arrivals :
    iter 145 1965387538 = 1 ∧ iter 142 17688487841 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1965387538 ↔ P 17688487841 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1965387538 ≠ iter k 17688487841 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1666: u = 1187 + 1666*4096 = 6825123, B = 3931270930, arrivals 143/189. -/
theorem cell11_arrivals :
    iter 143 3931270930 = 1 ∧ iter 189 35381438369 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3931270930 ↔ P 35381438369 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 188, value 2. -/
theorem cell11_meet : iter 188 3931270930 = iter 188 35381438369 := by
  decide +kernel
/-- Cell 12 at j = 1666: u = 7331 + 1666*8192 = 13655203, B = 7865397010, arrivals 147/147. -/
theorem cell12_arrivals :
    iter 147 7865397010 = 1 ∧ iter 147 70788573089 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7865397010 ↔ P 70788573089 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 72, value 2249930. -/
theorem cell12_meet : iter 72 7865397010 = iter 72 70788573089 := by
  decide +kernel
/-- Cell 13 at j = 1666: u = 3235 + 1666*16384 = 27298979, B = 15724211986, arrivals 164/191. -/
theorem cell13_arrivals :
    iter 164 15724211986 = 1 ∧ iter 191 141517907873 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15724211986 ↔ P 141517907873 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 15724211986 ≠ iter k 141517907873 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1666: u = 11427 + 1666*32768 = 54602915, B = 31451279122, arrivals 249/165. -/
theorem cell14_arrivals :
    iter 249 31451279122 = 1 ∧ iter 165 283061512097 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31451279122 ↔ P 283061512097 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 248, value 2. -/
theorem cell14_meet : iter 248 31451279122 = iter 248 283061512097 := by
  decide +kernel
/-- Cell 16 at j = 1666: u = 27811 + 1666*131072 = 218393763, B = 125794807570, arrivals 129/129. -/
theorem cell16_arrivals :
    iter 129 125794807570 = 1 ∧ iter 129 1132153268129 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 125794807570 ↔ P 1132153268129 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 30, value 186783779. -/
theorem cell16_meet : iter 30 125794807570 = iter 30 1132153268129 := by
  decide +kernel
/-- Cell 17 at j = 1666: u = 224419 + 1666*262144 = 436956323, B = 251686842130, arrivals 152/241. -/
theorem cell17_arrivals :
    iter 152 251686842130 = 1 ∧ iter 241 2265181579169 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 251686842130 ↔ P 2265181579169 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 251686842130 ≠ iter k 2265181579169 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1666: u = 93347 + 1666*524288 = 873557155, B = 503168921362, arrivals 269/215. -/
theorem cell18_arrivals :
    iter 269 503168921362 = 1 ∧ iter 215 4528520292257 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 503168921362 ↔ P 4528520292257 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 268, value 2. -/
theorem cell18_meet : iter 268 503168921362 = iter 268 4528520292257 := by
  decide +kernel
/-- Cell 28 at j = 1666: u = 409824419 + 1666*452984832 = 755082554531, B = 434927551409938, arrivals 228/228. -/
theorem cell28_arrivals :
    iter 228 434927551409938 = 1 ∧ iter 228 3914347962689441 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 434927551409938 ↔ P 3914347962689441 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 50, value 36366875957. -/
theorem cell28_meet : iter 50 434927551409938 = iter 50 3914347962689441 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 1666: [0, 1, 5, 6, 8, 10, 13, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1919314 ≠ iter k 17273825 ∧
    iter k 3839122 ≠ iter k 34552097 ∧
    iter k 61417234 ≠ iter k 552755105 ∧
    iter k 122887954 ≠ iter k 1105991585 ∧
    iter k 491564818 ≠ iter k 4424083361 ∧
    iter k 1965387538 ≠ iter k 17688487841 ∧
    iter k 15724211986 ≠ iter k 141517907873 ∧
    iter k 251686842130 ≠ iter k 2265181579169 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell5_never_meet k, cell6_never_meet k, cell8_never_meet k, cell10_never_meet k, cell13_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ1666
