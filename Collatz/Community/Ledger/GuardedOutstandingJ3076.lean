set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3076.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3076, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3076 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3076.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3076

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










/-- Cell 0 at j = 3076: u = 0 + 3076*2 = 6152, B = 3543634, arrivals 144/209. -/
theorem cell0_arrivals :
    iter 144 3543634 = 1 ∧ iter 209 31892705 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3543634 ↔ P 31892705 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3543634 ≠ iter k 31892705 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3076: u = 1 + 3076*4 = 12305, B = 7087762, arrivals 83/229. -/
theorem cell1_arrivals :
    iter 83 7087762 = 1 ∧ iter 229 63789857 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7087762 ↔ P 63789857 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 228, value 2. -/
theorem cell1_meet : iter 228 7087762 = iter 228 63789857 := by
  decide +kernel
/-- Cell 2 at j = 3076: u = 7 + 3076*8 = 24615, B = 14178322, arrivals 173/146. -/
theorem cell2_arrivals :
    iter 173 14178322 = 1 ∧ iter 146 127604897 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14178322 ↔ P 127604897 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 14178322 ≠ iter k 127604897 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3076: u = 11 + 3076*16 = 49227, B = 28354834, arrivals 109/85. -/
theorem cell3_arrivals :
    iter 109 28354834 = 1 ∧ iter 85 255193505 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28354834 ↔ P 255193505 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 108, value 2. -/
theorem cell3_meet : iter 108 28354834 = iter 108 255193505 := by
  decide +kernel
/-- Cell 4 at j = 3076: u = 19 + 3076*32 = 98451, B = 56707858, arrivals 170/170. -/
theorem cell4_arrivals :
    iter 170 56707858 = 1 ∧ iter 170 510370721 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 56707858 ↔ P 510370721 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 21, value 1596710. -/
theorem cell4_meet : iter 21 56707858 = iter 21 510370721 := by
  decide +kernel
/-- Cell 5 at j = 3076: u = 3 + 3076*64 = 196867, B = 113395474, arrivals 195/92. -/
theorem cell5_arrivals :
    iter 195 113395474 = 1 ∧ iter 92 1020559265 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 113395474 ↔ P 1020559265 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 113395474 ≠ iter k 1020559265 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3076: u = 99 + 3076*128 = 393827, B = 226844434, arrivals 158/177. -/
theorem cell6_arrivals :
    iter 158 226844434 = 1 ∧ iter 177 2041599905 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 226844434 ↔ P 2041599905 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 226844434 ≠ iter k 2041599905 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3076: u = 35 + 3076*256 = 787491, B = 453594898, arrivals 121/121. -/
theorem cell7_arrivals :
    iter 121 453594898 = 1 ∧ iter 121 4082354081 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 453594898 ↔ P 4082354081 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 45410708. -/
theorem cell7_meet : iter 16 453594898 = iter 16 4082354081 := by
  decide +kernel
/-- Cell 8 at j = 3076: u = 419 + 3076*512 = 1575331, B = 907390738, arrivals 217/95. -/
theorem cell8_arrivals :
    iter 217 907390738 = 1 ∧ iter 95 8166516641 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 907390738 ↔ P 8166516641 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 216, value 2. -/
theorem cell8_meet : iter 216 907390738 = iter 216 8166516641 := by
  decide +kernel
/-- Cell 9 at j = 3076: u = 675 + 3076*1024 = 3150499, B = 1814687506, arrivals 175/199. -/
theorem cell9_arrivals :
    iter 175 1814687506 = 1 ∧ iter 199 16332187553 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1814687506 ↔ P 16332187553 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 198, value 2. -/
theorem cell9_meet : iter 198 1814687506 = iter 198 16332187553 := by
  decide +kernel
/-- Cell 10 at j = 3076: u = 163 + 3076*2048 = 6299811, B = 3628691218, arrivals 154/154. -/
theorem cell10_arrivals :
    iter 154 3628691218 = 1 ∧ iter 154 32658220961 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3628691218 ↔ P 32658220961 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 94, value 182. -/
theorem cell10_meet : iter 94 3628691218 = iter 94 32658220961 := by
  decide +kernel
/-- Cell 11 at j = 3076: u = 1187 + 3076*4096 = 12600483, B = 7257878290, arrivals 155/239. -/
theorem cell11_arrivals :
    iter 155 7257878290 = 1 ∧ iter 239 65320904609 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7257878290 ↔ P 65320904609 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 238, value 2. -/
theorem cell11_meet : iter 238 7257878290 = iter 238 65320904609 := by
  decide +kernel
/-- Cell 12 at j = 3076: u = 7331 + 3076*8192 = 25205923, B = 14518611730, arrivals 194/194. -/
theorem cell12_arrivals :
    iter 194 14518611730 = 1 ∧ iter 194 130667505569 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14518611730 ↔ P 130667505569 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 91, value 155918. -/
theorem cell12_meet : iter 91 14518611730 = iter 91 130667505569 := by
  decide +kernel
/-- Cell 13 at j = 3076: u = 3235 + 3076*16384 = 50400419, B = 29030641426, arrivals 222/211. -/
theorem cell13_arrivals :
    iter 222 29030641426 = 1 ∧ iter 211 261275772833 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29030641426 ↔ P 261275772833 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 29030641426 ≠ iter k 261275772833 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3076: u = 11427 + 3076*32768 = 100805795, B = 58064138002, arrivals 177/212. -/
theorem cell14_arrivals :
    iter 177 58064138002 = 1 ∧ iter 212 522577242017 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 58064138002 ↔ P 522577242017 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 58064138002 ≠ iter k 522577242017 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3076: u = 27811 + 3076*131072 = 403205283, B = 232246243090, arrivals 206/187. -/
theorem cell16_arrivals :
    iter 206 232246243090 = 1 ∧ iter 187 2090216187809 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 232246243090 ↔ P 2090216187809 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 232246243090 ≠ iter k 2090216187809 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3076: u = 224419 + 3076*262144 = 806579363, B = 464589713170, arrivals 188/207. -/
theorem cell17_arrivals :
    iter 188 464589713170 = 1 ∧ iter 207 4181307418529 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 464589713170 ↔ P 4181307418529 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 464589713170 ≠ iter k 4181307418529 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3076: u = 93347 + 3076*524288 = 1612803235, B = 928974663442, arrivals 227/227. -/
theorem cell18_arrivals :
    iter 227 928974663442 = 1 ∧ iter 227 8360771970977 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 928974663442 ↔ P 8360771970977 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 101, value 789149. -/
theorem cell18_meet : iter 101 928974663442 = iter 101 8360771970977 := by
  decide +kernel
/-- Cell 28 at j = 3076: u = 409824419 + 3076*452984832 = 1393791167651, B = 802823712567058, arrivals 324/297. -/
theorem cell28_arrivals :
    iter 324 802823712567058 = 1 ∧ iter 297 7225413413103521 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 802823712567058 ↔ P 7225413413103521 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 802823712567058 ≠ iter k 7225413413103521 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 9 opposite-parity cells at j = 3076: [0, 2, 5, 6, 13, 14, 16, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3543634 ≠ iter k 31892705 ∧
    iter k 14178322 ≠ iter k 127604897 ∧
    iter k 113395474 ≠ iter k 1020559265 ∧
    iter k 226844434 ≠ iter k 2041599905 ∧
    iter k 29030641426 ≠ iter k 261275772833 ∧
    iter k 58064138002 ≠ iter k 522577242017 ∧
    iter k 232246243090 ≠ iter k 2090216187809 ∧
    iter k 464589713170 ≠ iter k 4181307418529 ∧
    iter k 802823712567058 ≠ iter k 7225413413103521 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell5_never_meet k, cell6_never_meet k, cell13_never_meet k, cell14_never_meet k, cell16_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3076
