set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2976.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2976, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2976 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2976.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2976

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










/-- Cell 0 at j = 2976: u = 0 + 2976*2 = 5952, B = 3428434, arrivals 144/152. -/
theorem cell0_arrivals :
    iter 144 3428434 = 1 ∧ iter 152 30855905 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3428434 ↔ P 30855905 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 151, value 2. -/
theorem cell0_meet : iter 151 3428434 = iter 151 30855905 := by
  decide +kernel
/-- Cell 1 at j = 2976: u = 1 + 2976*4 = 11905, B = 6857362, arrivals 126/145. -/
theorem cell1_arrivals :
    iter 126 6857362 = 1 ∧ iter 145 61716257 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6857362 ↔ P 61716257 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 6857362 ≠ iter k 61716257 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2976: u = 7 + 2976*8 = 23815, B = 13717522, arrivals 57/173. -/
theorem cell2_arrivals :
    iter 57 13717522 = 1 ∧ iter 173 123457697 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13717522 ↔ P 123457697 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 172, value 2. -/
theorem cell2_meet : iter 172 13717522 = iter 172 123457697 := by
  decide +kernel
/-- Cell 3 at j = 2976: u = 11 + 2976*16 = 47627, B = 27433234, arrivals 109/147. -/
theorem cell3_arrivals :
    iter 109 27433234 = 1 ∧ iter 147 246899105 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27433234 ↔ P 246899105 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 146, value 2. -/
theorem cell3_meet : iter 146 27433234 = iter 146 246899105 := by
  decide +kernel
/-- Cell 4 at j = 2976: u = 19 + 2976*32 = 95251, B = 54864658, arrivals 64/232. -/
theorem cell4_arrivals :
    iter 64 54864658 = 1 ∧ iter 232 493781921 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 54864658 ↔ P 493781921 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 231, value 2. -/
theorem cell4_meet : iter 231 54864658 = iter 231 493781921 := by
  decide +kernel
/-- Cell 5 at j = 2976: u = 3 + 2976*64 = 190467, B = 109709074, arrivals 130/157. -/
theorem cell5_arrivals :
    iter 130 109709074 = 1 ∧ iter 157 987381665 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 109709074 ↔ P 987381665 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 109709074 ≠ iter k 987381665 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2976: u = 99 + 2976*128 = 381027, B = 219471634, arrivals 234/158. -/
theorem cell6_arrivals :
    iter 234 219471634 = 1 ∧ iter 158 1975244705 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 219471634 ↔ P 1975244705 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 233, value 2. -/
theorem cell6_meet : iter 233 219471634 = iter 233 1975244705 := by
  decide +kernel
/-- Cell 7 at j = 2976: u = 35 + 2976*256 = 761891, B = 438849298, arrivals 151/151. -/
theorem cell7_arrivals :
    iter 151 438849298 = 1 ∧ iter 151 3949643681 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 438849298 ↔ P 3949643681 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 43934483. -/
theorem cell7_meet : iter 16 438849298 = iter 16 3949643681 := by
  decide +kernel
/-- Cell 8 at j = 2976: u = 419 + 2976*512 = 1524131, B = 877899538, arrivals 236/236. -/
theorem cell8_arrivals :
    iter 236 877899538 = 1 ∧ iter 236 7901095841 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 877899538 ↔ P 7901095841 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 65916812. -/
theorem cell8_meet : iter 18 877899538 = iter 18 7901095841 := by
  decide +kernel
/-- Cell 9 at j = 2976: u = 675 + 2976*1024 = 3048099, B = 1755705106, arrivals 96/153. -/
theorem cell9_arrivals :
    iter 96 1755705106 = 1 ∧ iter 153 15801345953 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1755705106 ↔ P 15801345953 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1755705106 ≠ iter k 15801345953 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2976: u = 163 + 2976*2048 = 6095011, B = 3510726418, arrivals 65/238. -/
theorem cell10_arrivals :
    iter 65 3510726418 = 1 ∧ iter 238 31596537761 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3510726418 ↔ P 31596537761 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3510726418 ≠ iter k 31596537761 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2976: u = 1187 + 2976*4096 = 12190883, B = 7021948690, arrivals 155/98. -/
theorem cell11_arrivals :
    iter 155 7021948690 = 1 ∧ iter 98 63197538209 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7021948690 ↔ P 63197538209 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 7021948690 ≠ iter k 63197538209 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2976: u = 7331 + 2976*8192 = 24386723, B = 14046752530, arrivals 194/221. -/
theorem cell12_arrivals :
    iter 194 14046752530 = 1 ∧ iter 221 126420772769 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14046752530 ↔ P 126420772769 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 14046752530 ≠ iter k 126420772769 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2976: u = 3235 + 2976*16384 = 48762019, B = 28086923026, arrivals 157/252. -/
theorem cell13_arrivals :
    iter 157 28086923026 = 1 ∧ iter 252 252782307233 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28086923026 ↔ P 252782307233 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 28086923026 ≠ iter k 252782307233 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2976: u = 11427 + 2976*32768 = 97528995, B = 56176701202, arrivals 185/185. -/
theorem cell14_arrivals :
    iter 185 56176701202 = 1 ∧ iter 185 505590310817 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 56176701202 ↔ P 505590310817 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 37, value 52784660. -/
theorem cell14_meet : iter 37 56176701202 = iter 37 505590310817 := by
  decide +kernel
/-- Cell 16 at j = 2976: u = 27811 + 2976*131072 = 390098083, B = 224696495890, arrivals 206/168. -/
theorem cell16_arrivals :
    iter 206 224696495890 = 1 ∧ iter 168 2022268463009 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 224696495890 ↔ P 2022268463009 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 205, value 2. -/
theorem cell16_meet : iter 205 224696495890 = iter 205 2022268463009 := by
  decide +kernel
/-- Cell 17 at j = 2976: u = 224419 + 2976*262144 = 780364963, B = 449490218770, arrivals 134/245. -/
theorem cell17_arrivals :
    iter 134 449490218770 = 1 ∧ iter 245 4045411968929 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 449490218770 ↔ P 4045411968929 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 449490218770 ≠ iter k 4045411968929 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2976: u = 93347 + 2976*524288 = 1560374435, B = 898775674642, arrivals 170/173. -/
theorem cell18_arrivals :
    iter 170 898775674642 = 1 ∧ iter 173 8088981071777 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 898775674642 ↔ P 8088981071777 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 898775674642 ≠ iter k 8088981071777 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2976: u = 409824419 + 2976*452984832 = 1348492684451, B = 776731786243858, arrivals 194/262. -/
theorem cell28_arrivals :
    iter 194 776731786243858 = 1 ∧ iter 262 6990586076194721 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 776731786243858 ↔ P 6990586076194721 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 261, value 2. -/
theorem cell28_meet : iter 261 776731786243858 = iter 261 6990586076194721 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 2976: [1, 5, 9, 10, 11, 12, 13, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 6857362 ≠ iter k 61716257 ∧
    iter k 109709074 ≠ iter k 987381665 ∧
    iter k 1755705106 ≠ iter k 15801345953 ∧
    iter k 3510726418 ≠ iter k 31596537761 ∧
    iter k 7021948690 ≠ iter k 63197538209 ∧
    iter k 14046752530 ≠ iter k 126420772769 ∧
    iter k 28086923026 ≠ iter k 252782307233 ∧
    iter k 449490218770 ≠ iter k 4045411968929 ∧
    iter k 898775674642 ≠ iter k 8088981071777 :=
  ⟨cell1_never_meet k, cell5_never_meet k, cell9_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2976
