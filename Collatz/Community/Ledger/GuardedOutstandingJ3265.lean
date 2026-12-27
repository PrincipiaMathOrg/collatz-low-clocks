set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3265.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3265, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3265 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3265.  For the 3 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3265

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










/-- Cell 0 at j = 3265: u = 0 + 3265*2 = 6530, B = 3761362, arrivals 122/160. -/
theorem cell0_arrivals :
    iter 122 3761362 = 1 ∧ iter 160 33852257 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3761362 ↔ P 33852257 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 159, value 2. -/
theorem cell0_meet : iter 159 3761362 = iter 159 33852257 := by
  decide +kernel
/-- Cell 1 at j = 3265: u = 1 + 3265*4 = 13061, B = 7523218, arrivals 58/134. -/
theorem cell1_arrivals :
    iter 58 7523218 = 1 ∧ iter 134 67708961 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7523218 ↔ P 67708961 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 133, value 2. -/
theorem cell1_meet : iter 133 7523218 = iter 133 67708961 := by
  decide +kernel
/-- Cell 2 at j = 3265: u = 7 + 3265*8 = 26127, B = 15049234, arrivals 200/181. -/
theorem cell2_arrivals :
    iter 200 15049234 = 1 ∧ iter 181 135443105 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15049234 ↔ P 135443105 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 15049234 ≠ iter k 135443105 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3265: u = 11 + 3265*16 = 52251, B = 30096658, arrivals 182/136. -/
theorem cell3_arrivals :
    iter 182 30096658 = 1 ∧ iter 136 270869921 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30096658 ↔ P 270869921 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 181, value 2. -/
theorem cell3_meet : iter 181 30096658 = iter 181 270869921 := by
  decide +kernel
/-- Cell 4 at j = 3265: u = 19 + 3265*32 = 104499, B = 60191506, arrivals 110/110. -/
theorem cell4_arrivals :
    iter 110 60191506 = 1 ∧ iter 110 541723553 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 60191506 ↔ P 541723553 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 24, value 5719943. -/
theorem cell4_meet : iter 24 60191506 = iter 24 541723553 := by
  decide +kernel
/-- Cell 5 at j = 3265: u = 3 + 3265*64 = 208963, B = 120362770, arrivals 165/65. -/
theorem cell5_arrivals :
    iter 165 120362770 = 1 ∧ iter 65 1083264929 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 120362770 ↔ P 1083264929 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 164, value 2. -/
theorem cell5_meet : iter 164 120362770 = iter 164 1083264929 := by
  decide +kernel
/-- Cell 6 at j = 3265: u = 99 + 3265*128 = 418019, B = 240779026, arrivals 128/120. -/
theorem cell6_arrivals :
    iter 128 240779026 = 1 ∧ iter 120 2167011233 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 240779026 ↔ P 2167011233 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 127, value 2. -/
theorem cell6_meet : iter 127 240779026 = iter 127 2167011233 := by
  decide +kernel
/-- Cell 7 at j = 3265: u = 35 + 3265*256 = 835875, B = 481464082, arrivals 129/129. -/
theorem cell7_arrivals :
    iter 129 481464082 = 1 ∧ iter 129 4333176737 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 481464082 ↔ P 4333176737 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 72301160. -/
theorem cell7_meet : iter 17 481464082 = iter 17 4333176737 := by
  decide +kernel
/-- Cell 8 at j = 3265: u = 419 + 3265*512 = 1672099, B = 963129106, arrivals 130/130. -/
theorem cell8_arrivals :
    iter 130 963129106 = 1 ∧ iter 130 8668161953 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 963129106 ↔ P 8668161953 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 34, value 7239791. -/
theorem cell8_meet : iter 34 963129106 = iter 34 8668161953 := by
  decide +kernel
/-- Cell 9 at j = 3265: u = 675 + 3265*1024 = 3344035, B = 1926164242, arrivals 188/188. -/
theorem cell9_arrivals :
    iter 188 1926164242 = 1 ∧ iter 188 17335478177 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1926164242 ↔ P 17335478177 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 55, value 3669104. -/
theorem cell9_meet : iter 55 1926164242 = iter 55 17335478177 := by
  decide +kernel
/-- Cell 10 at j = 3265: u = 163 + 3265*2048 = 6686883, B = 3851644690, arrivals 86/170. -/
theorem cell10_arrivals :
    iter 86 3851644690 = 1 ∧ iter 170 34664802209 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3851644690 ↔ P 34664802209 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 169, value 2. -/
theorem cell10_meet : iter 169 3851644690 = iter 169 34664802209 := by
  decide +kernel
/-- Cell 11 at j = 3265: u = 1187 + 3265*4096 = 13374627, B = 7703785234, arrivals 190/190. -/
theorem cell11_arrivals :
    iter 190 7703785234 = 1 ∧ iter 190 69334067105 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7703785234 ↔ P 69334067105 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 29, value 68632823. -/
theorem cell11_meet : iter 29 7703785234 = iter 29 69334067105 := by
  decide +kernel
/-- Cell 12 at j = 3265: u = 7331 + 3265*8192 = 26754211, B = 15410425618, arrivals 210/191. -/
theorem cell12_arrivals :
    iter 210 15410425618 = 1 ∧ iter 191 138693830561 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15410425618 ↔ P 138693830561 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 15410425618 ≠ iter k 138693830561 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3265: u = 3235 + 3265*16384 = 53496995, B = 30814269202, arrivals 135/276. -/
theorem cell13_arrivals :
    iter 135 30814269202 = 1 ∧ iter 276 277328422817 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30814269202 ↔ P 277328422817 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 30814269202 ≠ iter k 277328422817 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3265: u = 11427 + 3265*32768 = 106998947, B = 61631393554, arrivals 136/136. -/
theorem cell14_arrivals :
    iter 136 61631393554 = 1 ∧ iter 136 554682541985 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 61631393554 ↔ P 554682541985 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 37, value 57909989. -/
theorem cell14_meet : iter 37 61631393554 = iter 37 554682541985 := by
  decide +kernel
/-- Cell 16 at j = 3265: u = 27811 + 3265*131072 = 427977891, B = 246515265298, arrivals 195/111. -/
theorem cell16_arrivals :
    iter 195 246515265298 = 1 ∧ iter 111 2218637387681 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 246515265298 ↔ P 2218637387681 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 194, value 2. -/
theorem cell16_meet : iter 194 246515265298 = iter 194 2218637387681 := by
  decide +kernel
/-- Cell 17 at j = 3265: u = 224419 + 3265*262144 = 856124579, B = 493127757586, arrivals 196/196. -/
theorem cell17_arrivals :
    iter 196 493127757586 = 1 ∧ iter 196 4438149818273 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 493127757586 ↔ P 4438149818273 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 80, value 183674. -/
theorem cell17_meet : iter 80 493127757586 = iter 80 4438149818273 := by
  decide +kernel
/-- Cell 18 at j = 3265: u = 93347 + 3265*524288 = 1711893667, B = 986050752274, arrivals 197/197. -/
theorem cell18_arrivals :
    iter 197 986050752274 = 1 ∧ iter 197 8874456770465 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 986050752274 ↔ P 8874456770465 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 68, value 2063567. -/
theorem cell18_meet : iter 68 986050752274 = iter 68 8874456770465 := by
  decide +kernel
/-- Cell 28 at j = 3265: u = 409824419 + 3265*452984832 = 1479405300899, B = 852137453317906, arrivals 240/164. -/
theorem cell28_arrivals :
    iter 240 852137453317906 = 1 ∧ iter 164 7669237079861153 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 852137453317906 ↔ P 7669237079861153 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 239, value 2. -/
theorem cell28_meet : iter 239 852137453317906 = iter 239 7669237079861153 := by
  decide +kernel
/-- The 3 opposite-parity cells at j = 3265: [2, 12, 13]. -/
theorem never_meet_cells (k : Nat) :
    iter k 15049234 ≠ iter k 135443105 ∧
    iter k 15410425618 ≠ iter k 138693830561 ∧
    iter k 30814269202 ≠ iter k 277328422817 :=
  ⟨cell2_never_meet k, cell12_never_meet k, cell13_never_meet k⟩

end GuardedOutstandingJ3265
