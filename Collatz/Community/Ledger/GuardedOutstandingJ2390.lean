set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2390.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2390, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2390 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2390.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2390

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










/-- Cell 0 at j = 2390: u = 0 + 2390*2 = 4780, B = 2753362, arrivals 169/142. -/
theorem cell0_arrivals :
    iter 169 2753362 = 1 ∧ iter 142 24780257 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2753362 ↔ P 24780257 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2753362 ≠ iter k 24780257 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2390: u = 1 + 2390*4 = 9561, B = 5507218, arrivals 67/124. -/
theorem cell1_arrivals :
    iter 67 5507218 = 1 ∧ iter 124 49564961 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5507218 ↔ P 49564961 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 5507218 ≠ iter k 49564961 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2390: u = 7 + 2390*8 = 19127, B = 11017234, arrivals 133/190. -/
theorem cell2_arrivals :
    iter 133 11017234 = 1 ∧ iter 190 99155105 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11017234 ↔ P 99155105 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 11017234 ≠ iter k 99155105 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2390: u = 11 + 2390*16 = 38251, B = 22032658, arrivals 115/180. -/
theorem cell3_arrivals :
    iter 115 22032658 = 1 ∧ iter 180 198293921 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22032658 ↔ P 198293921 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 22032658 ≠ iter k 198293921 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2390: u = 19 + 2390*32 = 76499, B = 44063506, arrivals 116/116. -/
theorem cell4_arrivals :
    iter 116 44063506 = 1 ∧ iter 116 396571553 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 44063506 ↔ P 396571553 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 62, value 1434125. -/
theorem cell4_meet : iter 62 44063506 = iter 62 396571553 := by
  decide +kernel
/-- Cell 5 at j = 2390: u = 3 + 2390*64 = 152963, B = 88106770, arrivals 98/98. -/
theorem cell5_arrivals :
    iter 98 88106770 = 1 ∧ iter 98 792960929 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 88106770 ↔ P 792960929 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 24, value 2790902. -/
theorem cell5_meet : iter 24 88106770 = iter 24 792960929 := by
  decide +kernel
/-- Cell 6 at j = 2390: u = 99 + 2390*128 = 306019, B = 176267026, arrivals 99/183. -/
theorem cell6_arrivals :
    iter 99 176267026 = 1 ∧ iter 183 1586403233 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 176267026 ↔ P 1586403233 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 182, value 2. -/
theorem cell6_meet : iter 182 176267026 = iter 182 1586403233 := by
  decide +kernel
/-- Cell 7 at j = 2390: u = 35 + 2390*256 = 611875, B = 352440082, arrivals 176/130. -/
theorem cell7_arrivals :
    iter 176 352440082 = 1 ∧ iter 130 3171960737 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 352440082 ↔ P 3171960737 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 175, value 2. -/
theorem cell7_meet : iter 175 352440082 = iter 175 3171960737 := by
  decide +kernel
/-- Cell 8 at j = 2390: u = 419 + 2390*512 = 1224099, B = 705081106, arrivals 261/261. -/
theorem cell8_arrivals :
    iter 261 705081106 = 1 ∧ iter 261 6345729953 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 705081106 ↔ P 6345729953 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 95, value 3104993. -/
theorem cell8_meet : iter 95 705081106 = iter 95 6345729953 := by
  decide +kernel
/-- Cell 9 at j = 2390: u = 675 + 2390*1024 = 2448035, B = 1410068242, arrivals 132/121. -/
theorem cell9_arrivals :
    iter 132 1410068242 = 1 ∧ iter 121 12690614177 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1410068242 ↔ P 12690614177 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1410068242 ≠ iter k 12690614177 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2390: u = 163 + 2390*2048 = 4894883, B = 2819452690, arrivals 133/179. -/
theorem cell10_arrivals :
    iter 133 2819452690 = 1 ∧ iter 179 25375074209 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2819452690 ↔ P 25375074209 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 178, value 2. -/
theorem cell10_meet : iter 178 2819452690 = iter 178 25375074209 := by
  decide +kernel
/-- Cell 11 at j = 2390: u = 1187 + 2390*4096 = 9790627, B = 5639401234, arrivals 85/199. -/
theorem cell11_arrivals :
    iter 85 5639401234 = 1 ∧ iter 199 50754611105 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5639401234 ↔ P 50754611105 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 198, value 2. -/
theorem cell11_meet : iter 198 5639401234 = iter 198 50754611105 := by
  decide +kernel
/-- Cell 12 at j = 2390: u = 7331 + 2390*8192 = 19586211, B = 11281657618, arrivals 89/124. -/
theorem cell12_arrivals :
    iter 89 11281657618 = 1 ∧ iter 124 101534918561 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11281657618 ↔ P 101534918561 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 11281657618 ≠ iter k 101534918561 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2390: u = 3235 + 2390*16384 = 39160995, B = 22556733202, arrivals 128/125. -/
theorem cell13_arrivals :
    iter 128 22556733202 = 1 ∧ iter 125 203010598817 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22556733202 ↔ P 203010598817 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 22556733202 ≠ iter k 203010598817 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2390: u = 11427 + 2390*32768 = 78326947, B = 45116321554, arrivals 202/202. -/
theorem cell14_arrivals :
    iter 202 45116321554 = 1 ∧ iter 202 406046893985 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 45116321554 ↔ P 406046893985 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 81, value 55126514. -/
theorem cell14_meet : iter 81 45116321554 = iter 81 406046893985 := by
  decide +kernel
/-- Cell 16 at j = 2390: u = 27811 + 2390*131072 = 313289891, B = 180454977298, arrivals 158/185. -/
theorem cell16_arrivals :
    iter 158 180454977298 = 1 ∧ iter 185 1624094795681 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 180454977298 ↔ P 1624094795681 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 180454977298 ≠ iter k 1624094795681 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2390: u = 224419 + 2390*262144 = 626748579, B = 361007181586, arrivals 194/278. -/
theorem cell17_arrivals :
    iter 194 361007181586 = 1 ∧ iter 278 3249064634273 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 361007181586 ↔ P 3249064634273 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 277, value 2. -/
theorem cell17_meet : iter 277 361007181586 = iter 277 3249064634273 := by
  decide +kernel
/-- Cell 18 at j = 2390: u = 93347 + 2390*524288 = 1253141667, B = 721809600274, arrivals 141/214. -/
theorem cell18_arrivals :
    iter 141 721809600274 = 1 ∧ iter 214 6496286402465 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 721809600274 ↔ P 6496286402465 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 721809600274 ≠ iter k 6496286402465 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2390: u = 409824419 + 2390*452984832 = 1083043572899, B = 623833097989906, arrivals 200/200. -/
theorem cell28_arrivals :
    iter 200 623833097989906 = 1 ∧ iter 200 5614497881909153 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 623833097989906 ↔ P 5614497881909153 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 121, value 13646. -/
theorem cell28_meet : iter 121 623833097989906 = iter 121 5614497881909153 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 2390: [0, 1, 2, 3, 9, 12, 13, 16, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2753362 ≠ iter k 24780257 ∧
    iter k 5507218 ≠ iter k 49564961 ∧
    iter k 11017234 ≠ iter k 99155105 ∧
    iter k 22032658 ≠ iter k 198293921 ∧
    iter k 1410068242 ≠ iter k 12690614177 ∧
    iter k 11281657618 ≠ iter k 101534918561 ∧
    iter k 22556733202 ≠ iter k 203010598817 ∧
    iter k 180454977298 ≠ iter k 1624094795681 ∧
    iter k 721809600274 ≠ iter k 6496286402465 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell9_never_meet k, cell12_never_meet k, cell13_never_meet k, cell16_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2390
