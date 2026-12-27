set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3346.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3346, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3346 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3346.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3346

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










/-- Cell 0 at j = 3346: u = 0 + 3346*2 = 6692, B = 3854674, arrivals 179/84. -/
theorem cell0_arrivals :
    iter 179 3854674 = 1 ∧ iter 84 34692065 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3854674 ↔ P 34692065 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3854674 ≠ iter k 34692065 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3346: u = 1 + 3346*4 = 13385, B = 7709842, arrivals 104/104. -/
theorem cell1_arrivals :
    iter 104 7709842 = 1 ∧ iter 104 69388577 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7709842 ↔ P 69388577 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 82, value 524. -/
theorem cell1_meet : iter 82 7709842 = iter 82 69388577 := by
  decide +kernel
/-- Cell 2 at j = 3346: u = 7 + 3346*8 = 26775, B = 15422482, arrivals 86/124. -/
theorem cell2_arrivals :
    iter 86 15422482 = 1 ∧ iter 124 138802337 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15422482 ↔ P 138802337 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 123, value 2. -/
theorem cell2_meet : iter 123 15422482 = iter 123 138802337 := by
  decide +kernel
/-- Cell 3 at j = 3346: u = 11 + 3346*16 = 53547, B = 30843154, arrivals 106/190. -/
theorem cell3_arrivals :
    iter 106 30843154 = 1 ∧ iter 190 277588385 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30843154 ↔ P 277588385 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 189, value 2. -/
theorem cell3_meet : iter 189 30843154 = iter 189 277588385 := by
  decide +kernel
/-- Cell 4 at j = 3346: u = 19 + 3346*32 = 107091, B = 61684498, arrivals 88/126. -/
theorem cell4_arrivals :
    iter 88 61684498 = 1 ∧ iter 126 555160481 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 61684498 ↔ P 555160481 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 125, value 2. -/
theorem cell4_meet : iter 125 61684498 = iter 125 555160481 := by
  decide +kernel
/-- Cell 5 at j = 3346: u = 3 + 3346*64 = 214147, B = 123348754, arrivals 184/146. -/
theorem cell5_arrivals :
    iter 184 123348754 = 1 ∧ iter 146 1110138785 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 123348754 ↔ P 1110138785 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 183, value 2. -/
theorem cell5_meet : iter 183 123348754 = iter 183 1110138785 := by
  decide +kernel
/-- Cell 6 at j = 3346: u = 99 + 3346*128 = 428387, B = 246750994, arrivals 166/174. -/
theorem cell6_arrivals :
    iter 166 246750994 = 1 ∧ iter 174 2220758945 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 246750994 ↔ P 2220758945 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 173, value 2. -/
theorem cell6_meet : iter 173 246750994 = iter 173 2220758945 := by
  decide +kernel
/-- Cell 7 at j = 3346: u = 35 + 3346*256 = 856611, B = 493408018, arrivals 186/91. -/
theorem cell7_arrivals :
    iter 186 493408018 = 1 ∧ iter 91 4440672161 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 493408018 ↔ P 4440672161 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 493408018 ≠ iter k 4440672161 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 3346: u = 419 + 3346*512 = 1713571, B = 987016978, arrivals 168/168. -/
theorem cell8_arrivals :
    iter 168 987016978 = 1 ∧ iter 168 8883152801 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 987016978 ↔ P 8883152801 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 166747187. -/
theorem cell8_meet : iter 20 987016978 = iter 20 8883152801 := by
  decide +kernel
/-- Cell 9 at j = 3346: u = 675 + 3346*1024 = 3426979, B = 1973939986, arrivals 112/169. -/
theorem cell9_arrivals :
    iter 112 1973939986 = 1 ∧ iter 169 17765459873 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1973939986 ↔ P 17765459873 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1973939986 ≠ iter k 17765459873 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3346: u = 163 + 3346*2048 = 6852771, B = 3947196178, arrivals 151/162. -/
theorem cell10_arrivals :
    iter 151 3947196178 = 1 ∧ iter 162 35524765601 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3947196178 ↔ P 35524765601 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3947196178 ≠ iter k 35524765601 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3346: u = 1187 + 3346*4096 = 13706403, B = 7894888210, arrivals 179/217. -/
theorem cell11_arrivals :
    iter 179 7894888210 = 1 ∧ iter 217 71053993889 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7894888210 ↔ P 71053993889 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 216, value 2. -/
theorem cell11_meet : iter 216 7894888210 = iter 216 71053993889 := by
  decide +kernel
/-- Cell 12 at j = 3346: u = 7331 + 3346*8192 = 27417763, B = 15792631570, arrivals 134/180. -/
theorem cell12_arrivals :
    iter 134 15792631570 = 1 ∧ iter 180 142133684129 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15792631570 ↔ P 142133684129 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 179, value 2. -/
theorem cell12_meet : iter 179 15792631570 = iter 179 142133684129 := by
  decide +kernel
/-- Cell 13 at j = 3346: u = 3235 + 3346*16384 = 54824099, B = 31578681106, arrivals 135/135. -/
theorem cell13_arrivals :
    iter 135 31578681106 = 1 ∧ iter 135 284208129953 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31578681106 ↔ P 284208129953 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 37, value 89015726. -/
theorem cell13_meet : iter 37 31578681106 = iter 37 284208129953 := by
  decide +kernel
/-- Cell 14 at j = 3346: u = 11427 + 3346*32768 = 109653155, B = 63160217362, arrivals 239/182. -/
theorem cell14_arrivals :
    iter 239 63160217362 = 1 ∧ iter 182 568441956257 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 63160217362 ↔ P 568441956257 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 63160217362 ≠ iter k 568441956257 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3346: u = 27811 + 3346*131072 = 438594723, B = 252630560530, arrivals 233/138. -/
theorem cell16_arrivals :
    iter 233 252630560530 = 1 ∧ iter 138 2273675044769 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 252630560530 ↔ P 2273675044769 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 252630560530 ≠ iter k 2273675044769 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3346: u = 224419 + 3346*262144 = 877358243, B = 505358348050, arrivals 185/158. -/
theorem cell17_arrivals :
    iter 185 505358348050 = 1 ∧ iter 158 4548225132449 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 505358348050 ↔ P 4548225132449 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 505358348050 ≠ iter k 4548225132449 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3346: u = 93347 + 3346*524288 = 1754360995, B = 1010511933202, arrivals 124/308. -/
theorem cell18_arrivals :
    iter 124 1010511933202 = 1 ∧ iter 308 9094607398817 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1010511933202 ↔ P 9094607398817 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 307, value 2. -/
theorem cell18_meet : iter 307 1010511933202 = iter 307 9094607398817 := by
  decide +kernel
/-- Cell 28 at j = 3346: u = 409824419 + 3346*452984832 = 1516097072291, B = 873271913639698, arrivals 191/191. -/
theorem cell28_arrivals :
    iter 191 873271913639698 = 1 ∧ iter 191 7859447222757281 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 873271913639698 ↔ P 7859447222757281 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 66, value 270747785. -/
theorem cell28_meet : iter 66 873271913639698 = iter 66 7859447222757281 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 3346: [0, 7, 9, 10, 14, 16, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3854674 ≠ iter k 34692065 ∧
    iter k 493408018 ≠ iter k 4440672161 ∧
    iter k 1973939986 ≠ iter k 17765459873 ∧
    iter k 3947196178 ≠ iter k 35524765601 ∧
    iter k 63160217362 ≠ iter k 568441956257 ∧
    iter k 252630560530 ≠ iter k 2273675044769 ∧
    iter k 505358348050 ≠ iter k 4548225132449 :=
  ⟨cell0_never_meet k, cell7_never_meet k, cell9_never_meet k, cell10_never_meet k, cell14_never_meet k, cell16_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ3346
