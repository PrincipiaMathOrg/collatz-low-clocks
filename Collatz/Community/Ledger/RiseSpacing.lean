import Mathlib
import Collatz.Community.Ledger.RiseShadow
import Collatz.Community.Ledger.FitsInverseCount
import Collatz.Community.Ledger.SparseCylinderFitsCount
import Collatz.Ledger.SignedShortcutClock

/-!
# Exact prices along an odd rise

An inverse path ending at y with i inverse odd steps and b doubles
sends the starting value plus one into the interval from y+1 to
y+2^b after scaling. Normalizing by the rise cancels its q odd steps.
This controls the final gain even if the path ends in arbitrarily
many doubles.
-/

namespace CollatzConjecture.RisePrice

open RiseShadow

/-- Two-sided endpoint control. Only the upper endpoint of the
interval doubles its additive term at a doubling. -/
theorem balance {start y : ℕ} {w : List Bool} (path : Run start w y) :
    3^w.count true * (y+1) ≤ 2^w.length * (start+1) ∧
    2^w.length * (start+1) ≤ 3^w.count true * (y+2^w.count false) := by
  induction path with
  | nil => simp
  | @double w x _ ih =>
    rw [List.length_append, List.length_singleton, List.count_append,
      List.count_append, show [false].count true = 0 by decide,
      show [false].count false = 1 by decide, Nat.add_zero, pow_succ, pow_succ]
    constructor
    · calc
        _ ≤ 3^w.count true * (2*(x+1)) := Nat.mul_le_mul_left _ (by omega)
        _ = 2 * (3^w.count true * (x+1)) := by ring
        _ ≤ 2 * (2^w.length * (start+1)) := Nat.mul_le_mul_left _ ih.1
        _ = _ := by ring
    · calc
        _ = 2 * (2^w.length * (start+1)) := by ring
        _ ≤ 2 * (3^w.count true * (x+2^w.count false)) := Nat.mul_le_mul_left _ ih.2
        _ = _ := by ring
  | @inverseOdd w x y _ edge ih =>
    rw [List.length_append, List.length_singleton, List.count_append,
      List.count_append, show [true].count true = 1 by decide,
      show [true].count false = 0 by decide, Nat.add_zero, pow_succ, pow_succ]
    have grow : 2 * (x+2^w.count false) ≤ 3 * (y+2^w.count false) := by
      have := Nat.two_pow_pos (w.count false)
      omega
    constructor
    · calc
        _ = 3^w.count true * (3*(y+1)) := by ring
        _ = 2 * (3^w.count true * (x+1)) := by rw [← edge]; ring
        _ ≤ 2 * (2^w.length * (start+1)) := Nat.mul_le_mul_left _ ih.1
        _ = _ := by ring
    · calc
        _ = 2 * (2^w.length * (start+1)) := by ring
        _ ≤ 2 * (3^w.count true * (x+2^w.count false)) := Nat.mul_le_mul_left _ ih.2
        _ = 3^w.count true * (2 * (x+2^w.count false)) := by ring
        _ ≤ 3^w.count true * (3 * (y+2^w.count false)) := Nat.mul_le_mul_left _ grow
        _ = _ := by ring

/-- Clear the denominators from the rise as well as the inverse word. -/
theorem scaled {m mq q y : ℕ} {w : List Bool}
    (rise : 2^q*(mq+1) = 3^q*(m+1)) (path : Run mq w y) :
    (3^w.count true * 2^q) * (y+1) ≤ (2^w.length * 3^q) * (m+1) ∧
    (2^w.length * 3^q) * (m+1) ≤ (3^w.count true * 2^q) * (y+2^w.count false) := by
  have eq : (2^w.length * 3^q) * (m+1) = 2^q * (2^w.length * (mq+1)) := by
    rw [Nat.mul_assoc, ← rise, mul_left_comm]
  rw [eq]
  exact ⟨by simpa only [mul_assoc, mul_left_comm, mul_comm] using
    Nat.mul_le_mul_left (2^q) (balance path).1,
    by simpa only [mul_assoc, mul_left_comm, mul_comm] using
      Nat.mul_le_mul_left (2^q) (balance path).2⟩

private theorem below {i q : ℕ} (hi : i ≤ q) : 3^i * 2^q ≤ 2^i * 3^q := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hi
  rw [pow_add, pow_add]
  calc
    _ ≤ 3^i * (2^i * 3^r) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _))
    _ = _ := by ring

private theorem loss {M q : ℕ} {w : List Bool} (cap : w.count true ≤ q+M) :
    (3^w.count true * 2^q) * 2^w.count false ≤ (2^w.length * 3^q) * 3^M := by
  have exp : 3^w.count true * 2^q ≤ (2^w.count true * 3^q) * 3^M := by
    rcases le_total (w.count true) q with h | h
    · exact (below h).trans (Nat.le_mul_of_pos_right _ (by positivity))
    · calc
        _ ≤ 3^(q+M) * 2^w.count true :=
          Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) cap)
            (Nat.pow_le_pow_right (by decide) h)
        _ = _ := by rw [pow_add]; ring
  refine (Nat.mul_le_mul_right _ exp).trans_eq ?_
  rw [← List.count_false_add_count_true w, pow_add]
  ring

/-- It is enough to have one more unit of height than the additive
error. A paid word then has strictly positive excess and gain above one. -/
theorem paid {M m mq q y : ℕ} {w : List Bool}
    (hm : 3^M+y < m+1) (rise : 2^q*(mq+1) = 3^q*(m+1))
    (path : Run mq w y) (cap : w.count true ≤ q+M) :
    q < w.count true ∧ 2^w.length * 3^q < 3^w.count true * 2^q := by
  have gain : 2^w.length * 3^q < 3^w.count true * 2^q := by
    by_contra! bad
    have le := (scaled rise path).2
    rw [Nat.mul_add _ y _] at le
    have err := loss cap
    have up := Nat.mul_le_mul_right y bad
    have lt := Nat.mul_lt_mul_of_pos_left hm (by positivity : 0 < 2^w.length * 3^q)
    rw [Nat.mul_add] at lt
    omega
  refine ⟨?_, gain⟩
  by_contra! low
  have count : w.count true ≤ w.length := by
    rw [← List.count_false_add_count_true w]; omega
  exact gain.not_ge ((below low).trans
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) count)))

private theorem tall {M m u : ℕ} (height : m+1 = 2^(4*M+82)*u) (hu : 0 < u) :
    5 * 3^M * 3^M < m+1 := by
  rw [height]
  calc
    _ = 5 * (3^2)^M := by rw [← pow_mul, mul_comm 2 M, pow_mul]; ring
    _ ≤ 5 * (2^4)^M := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
    _ < 2^82 * (2^4)^M := Nat.mul_lt_mul_of_pos_right (by decide) (by positivity)
    _ = 2^(4*M+82) := by rw [pow_add, pow_mul, mul_comm]
    _ ≤ _ := Nat.le_mul_of_pos_right _ hu

/-- A genuine affordable path anywhere along the rise has the required
gain at its final letter. No cancellation or stopping-time choice is needed. -/
theorem fits {M m mq q u y : ℕ} {w : List Bool}
    (height : m+1 = 2^(4*M+82)*u) (hu : 0 < u)
    (rise : 2^q*(mq+1) = 3^q*(m+1)) (path : Run mq w y)
    (cash : 5308443*y ≤ 4*m+2) (cap : w.count true ≤ q+M) :
    q < w.count true ∧ 2^w.length * 3^q < 3^w.count true * 2^q := by
  apply paid _ rise path cap
  have large := tall height hu
  have lower := Nat.le_mul_of_pos_right (5 * 3^M) (by positivity : 0 < (3:ℕ)^M)
  omega

private theorem factors {q r : ℕ} {w : List Bool} (cnt : w.count true = q+r) :
    2^w.length * 3^q = (2^q * 3^q) * 2^(r+w.count false) ∧
    3^w.count true * 2^q = (2^q * 3^q) * 3^r := by
  rw [← List.count_false_add_count_true w, cnt]
  simp only [pow_add]
  constructor <;> ring

/-- The relaxed price after cancelling the q odd steps on the rise. -/
theorem excess {M m mq q r u y : ℕ} {w : List Bool}
    (height : m+1 = 2^(4*M+82)*u) (hu : 0 < u)
    (rise : 2^q*(mq+1) = 3^q*(m+1)) (path : Run mq w y)
    (cash : 5308443*y ≤ 4*m+2) (cnt : w.count true = q+r) (hr : r ≤ M) :
    2^(r+w.count false) ≤ 3^r := by
  have gain := (fits height hu rise path cash (by omega)).2
  rw [(factors cnt).1, (factors cnt).2] at gain
  exact (Nat.lt_of_mul_lt_mul_left gain).le

/-- The strict price gap of one unit outweighs the entire additive
error at this height. -/
private theorem forceFee {m y d f P : ℕ} (hp : 0 < P) (large : 5*P*P < m+1)
    (small : f ≤ P) (bound : d*(m+1) ≤ f*y+d*P)
    (cash : 5308443*y ≤ 4*m+2) :
    5308443*d ≤ 4*f := by
  have enough : P ≤ m+1 := by
    have := Nat.le_mul_of_pos_right (5*P) hp
    omega
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le enough
  rw [ht, Nat.mul_add] at bound
  have reduced : d*t ≤ f*y := by omega
  by_contra! bad
  have gap : (4*f+1)*t ≤ f*(4*m+2) := by
    calc
      _ ≤ 5308443*d*t := Nat.mul_le_mul_right _ bad
      _ = 5308443*(d*t) := Nat.mul_assoc _ _ _
      _ ≤ 5308443*(f*y) := Nat.mul_le_mul_left _ reduced
      _ = f*(5308443*y) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ cash
  have tiny : (4*f+1)*P ≤ 5*P*P := Nat.mul_le_mul_right _ (by omega)
  have eq := congrArg (f * ·) ht
  nlinarith only [gap, tiny, eq, large, ht]

private theorem normalizedFee {M m mq q r u y : ℕ} {w : List Bool}
    (height : m+1 = 2^(4*M+82)*u) (hu : 0 < u)
    (rise : 2^q*(mq+1) = 3^q*(m+1)) (path : Run mq w y)
    (cnt : w.count true = q+r) (hr : r ≤ M)
    (cash : 5308443*y ≤ 4*m+2) :
    5308443 * 2^(r+w.count false) ≤ 4 * 3^r := by
  have bound := (scaled rise path).2
  rw [Nat.mul_add _ y _] at bound
  have err := loss (w := w) (q := q) (M := M) (by omega)
  have le := bound.trans (Nat.add_le_add_left err _)
  rw [(factors cnt).1, (factors cnt).2] at le
  simp only [Nat.mul_assoc (2^q*3^q)] at le
  rw [← Nat.mul_add] at le
  exact forceFee (by positivity) (tall height hu)
    (Nat.pow_le_pow_right (by decide) hr)
    (Nat.le_of_mul_le_mul_left le (by positivity)) cash

private theorem cancelFee {q r : ℕ} {w : List Bool} (cnt : w.count true = q+r) :
    5308443 * (2^w.length * 3^q) ≤ 4 * (3^w.count true * 2^q) ↔
    5308443 * 2^(r+w.count false) ≤ 4 * 3^r := by
  rw [(factors cnt).1, (factors cnt).2, mul_left_comm 5308443, mul_left_comm 4]
  exact ⟨fun h => Nat.le_of_mul_le_mul_left h (by positivity), Nat.mul_le_mul_left _⟩

/-- The exact original price, uniform in the rise height, clock and
number of doubling runs. -/
theorem exactPrice {M m mq q u y : ℕ} {w : List Bool}
    (height : m+1 = 2^(4*M+82)*u) (hu : 0 < u)
    (rise : 2^q*(mq+1) = 3^q*(m+1)) (path : Run mq w y)
    (cap : w.count true ≤ q+M) :
    5308443*y ≤ 4*m+2 ↔
    5308443 * (2^w.length * 3^q) ≤ 4 * (3^w.count true * 2^q) := by
  constructor
  · intro cash
    obtain ⟨r, cnt⟩ := Nat.exists_eq_add_of_le (fits height hu rise path cash cap).1.le
    exact (cancelFee cnt).mpr (normalizedFee height hu rise path cnt (by omega) cash)
  · intro fee
    have le := (scaled rise path).1
    have paid' : (3^w.count true * 2^q) * (5308443*(y+1)) ≤
        (3^w.count true * 2^q) * (4*(m+1)) := by
      calc
        _ = 5308443*((3^w.count true * 2^q)*(y+1)) := by ring
        _ ≤ 5308443*((2^w.length * 3^q)*(m+1)) := Nat.mul_le_mul_left _ le
        _ = 5308443*(2^w.length * 3^q)*(m+1) := by ring
        _ ≤ 4*(3^w.count true * 2^q)*(m+1) := Nat.mul_le_mul_right _ fee
        _ = _ := by ring
    have := Nat.le_of_mul_le_mul_left paid' (by positivity)
    omega

/-- The normalized price uses only the excess odd count and the number
of doubles, with no explicit q in the fee. -/
theorem excessPrice {M m mq q r u y : ℕ} {w : List Bool}
    (height : m+1 = 2^(4*M+82)*u) (hu : 0 < u)
    (rise : 2^q*(mq+1) = 3^q*(m+1)) (path : Run mq w y)
    (cnt : w.count true = q+r) (hr : r ≤ M) :
    5308443*y ≤ 4*m+2 ↔ 5308443 * 2^(r+w.count false) ≤ 4 * 3^r :=
  (exactPrice height hu rise path (by omega)).trans (cancelFee cnt)

#print axioms balance
#print axioms scaled
#print axioms paid
#print axioms fits
#print axioms excess
#print axioms exactPrice
#print axioms excessPrice

end CollatzConjecture.RisePrice

/-!
# Exact prices through three halves of the reference depth

After cancelling q, the endpoint error is 3^r times 2^b. Multiply by
2^r to factor out the full clock power 2^(r+b). The remaining error
test costs 9^r against 2^r times the height. The inequality 9^3 < 2^11
then suffices up to 2r ≤ 3M, uniformly in the number of doubles.
-/

namespace CollatzConjecture.ReferencePrice

open RiseShadow

theorem fits {M m mq q u y : ℕ} {w : List Bool}
    (height : m+1 = 2^(4*M+82)*u) (hu : 0 < u)
    (rise : 2^q*(mq+1) = 3^q*(m+1)) (path : Run mq w y)
    (cash : 5308443*y ≤ 4*m+2) (cap : w.count true ≤ q+2*M) :
    q < w.count true ∧ 2^w.length * 3^q < 3^w.count true * 2^q := by
  apply RisePrice.paid _ rise path cap
  have h : 5 * 3^(2*M) < m+1 := by
    rw [height, pow_mul, pow_add, pow_mul, mul_comm _ (2^82)]
    exact lt_of_lt_of_le
      (Nat.mul_lt_mul_of_lt_of_le (by decide) (Nat.pow_le_pow_left (by decide) _) (by positivity))
      (Nat.le_mul_of_pos_right _ hu)
  omega

private theorem heightBound {M m u r : ℕ}
    (height : m+1 = 2^(4*M+82)*u) (hu : 0 < u) (hr : 2*r ≤ 3*M) (large : 1 ≤ M) :
    (4*3^r+1)*3^r < 2^r*(m+1) := by
  have geo : 9^r < 2^(r+4*M) := by
    rcases eq_zero_or_pos r with rfl | pos
    · rw [pow_zero]
      exact one_lt_pow₀ (by decide) (by omega)
    apply lt_of_pow_lt_pow_left₀ 3 (by positivity)
    calc
      _ = (9^3)^r := by rw [← pow_mul, mul_comm, pow_mul]
      _ < (2^11)^r := Nat.pow_lt_pow_left (by decide) pos.ne'
      _ ≤ _ := by
        rw [← pow_mul, ← pow_mul]
        exact Nat.pow_le_pow_right (by decide) (by omega)
  have pos : 0 < 3^r := by positivity
  calc
    _ ≤ 5*3^r*3^r := Nat.mul_le_mul_right _ (by omega)
    _ = 5 * 9^r := by rw [show 9 = 3*3 by decide, mul_pow, mul_assoc]
    _ < 5 * 2^(r+4*M) := Nat.mul_lt_mul_of_pos_left geo (by decide)
    _ ≤ 2^82 * 2^(r+4*M) := Nat.mul_le_mul_right _ (by decide)
    _ = 2^r * 2^(4*M+82) := by rw [← pow_add, ← pow_add]; congr 1; omega
    _ ≤ _ := by rw [height]; exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ hu)

private theorem force {X z d f : ℕ} (small : (4*f+1)*f < X)
    (bound : d*X ≤ f*z+d*f) (cash : 5308443*z ≤ 4*X) :
    5308443*d ≤ 4*f := by
  have low : f ≤ X := (Nat.le_mul_of_pos_left _ (by omega : 0 < 4*f+1)).trans small.le
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le low
  rw [ht, Nat.mul_add] at bound
  have reduced : d*t ≤ f*z := by omega
  by_contra! bad
  have gap : (4*f+1)*t ≤ f*(4*X) := by
    calc
      _ ≤ 5308443*d*t := Nat.mul_le_mul_right _ bad
      _ = 5308443*(d*t) := Nat.mul_assoc _ _ _
      _ ≤ 5308443*(f*z) := Nat.mul_le_mul_left _ reduced
      _ = f*(5308443*z) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ cash
  nlinarith only [gap, small, congrArg (f * ·) ht, ht]

/-- Exact price at the final letter, with no restriction on the rise
height, number of doubles or gains at preceding letters. -/
theorem excessPrice {M m mq q r u y : ℕ} {w : List Bool}
    (height : m+1 = 2^(4*M+82)*u) (hu : 0 < u)
    (rise : 2^q*(mq+1) = 3^q*(m+1)) (path : Run mq w y)
    (cnt : w.count true = q+r) (hr : 2*r ≤ 3*M) (large : 1 ≤ M) :
    5308443*y ≤ 4*m+2 ↔ 5308443 * 2^(r+w.count false) ≤ 4 * 3^r := by
  obtain ⟨lo, hi⟩ := RisePrice.scaled rise path
  have two : 2^w.length * 3^q = (2^q * 3^q) * 2^(r+w.count false) := by
    rw [← List.count_false_add_count_true w, cnt]
    simp only [pow_add]
    ring
  have three : 3^w.count true * 2^q = (2^q * 3^q) * 3^r := by
    rw [cnt, pow_add]; ring
  rw [two, three, mul_assoc (2^q*3^q), mul_assoc (2^q*3^q)] at lo hi
  have lower := Nat.le_of_mul_le_mul_left lo (by positivity)
  have upper := Nat.le_of_mul_le_mul_left hi (by positivity)
  constructor
  · intro cash
    apply force (z := 2^r*y) (heightBound height hu hr large)
    · calc
        _ = 2^r*(2^(r+w.count false)*(m+1)) := by ring
        _ ≤ 2^r*(3^r*(y+2^w.count false)) := Nat.mul_le_mul_left _ upper
        _ = _ := by rw [pow_add]; ring
    · calc
        _ = 2^r*(5308443*y) := by ring
        _ ≤ 2^r*(4*(m+1)) := Nat.mul_le_mul_left _ (by omega)
        _ = _ := by ring
  · intro fee
    have bound : 3^r * (5308443*(y+1)) ≤ 3^r * (4*(m+1)) := by
      calc
        _ = 5308443*(3^r*(y+1)) := by ring
        _ ≤ 5308443*(2^(r+w.count false)*(m+1)) := Nat.mul_le_mul_left _ lower
        _ = 5308443*2^(r+w.count false)*(m+1) := by ring
        _ ≤ 4*3^r*(m+1) := Nat.mul_le_mul_right _ fee
        _ = _ := by ring
    have := Nat.le_of_mul_le_mul_left bound (by positivity)
    omega

#print axioms fits
#print axioms excessPrice

end CollatzConjecture.ReferencePrice

/-!
# Counting lifts by a projected distance and a quotient

For a common tail, equal displacements force the original lifts to
agree modulo one power of three per odd letter. The displacement
estimate below is uniform over the entire range of rise heights.
-/

namespace CollatzConjecture.RiseCode

open RiseShadow

/-- A positive displacement smaller than two can occur only at the
first double. After that, a double multiplies by at most 5/2. -/
private theorem distance {w : List Bool} (hw : Valid w) :
    (RiseShadow.dist w : ℝ) < (5/2 : ℝ)^w.count false * (2/3)^w.count true := by
  induction hw with
  | nil => simp
  | @double w h ih =>
    by_cases emp : w = []
    · subst w
      norm_num [RiseShadow.dist]
    by_cases one : RiseShadow.dist w = 1
    · have single : Valid [false] := .double .nil
      have eq : w = [false] := dist_injective h single one
      subst w
      norm_num [RiseShadow.dist]
    have two : 2 ≤ RiseShadow.dist w := by
      have := h.positive emp
      omega
    have two' : (2 : ℝ) ≤ RiseShadow.dist w := by exact_mod_cast two
    simp only [dist_D, List.count_append]
    simp
    rw [pow_succ]
    linarith only [two', ih]
  | @inverseOdd w h hp hd ih =>
    have eq : 3 * RiseShadow.dist (w ++ [true]) = 2 * RiseShadow.dist w := by
      rw [dist_I]
      omega
    have cv : (3 : ℝ) * RiseShadow.dist (w ++ [true]) = 2 * RiseShadow.dist w := by
      exact_mod_cast eq
    rw [List.count_append, List.count_append, show [true].count false = 0 by decide,
      show [true].count true = 1 by decide, add_zero, pow_succ]
    linarith only [cv, ih]

theorem dist_sharp {w : List Bool} {a Q : ℕ} (hw : Valid w)
    (ha : w.count false = a) (hq : Q ≤ w.count true) :
    (RiseShadow.dist w : ℝ) < (5/2 : ℝ)^a * (2/3)^Q := by
  rw [← ha]
  exact (distance hw).trans_le (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) hq) (by positivity))

theorem dist_bound {w : List Bool} {a Q : ℕ} (hw : Valid w)
    (ha : w.count false = a) (hq : Q ≤ w.count true) :
    (RiseShadow.dist w : ℝ) < 3^a * (2/3 : ℝ)^Q :=
  (dist_sharp hw ha hq).trans_le
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) (by norm_num) _) (by positivity))

/-- Accumulate the affine offset and denominator for a legal inverse tail. -/
private def code (t : List Bool) : ℕ × ℕ :=
  t.foldl (fun s b => if b then (2*s.1+s.2, 3*s.2) else (2*s.1, s.2)) (0,1)

private theorem formula {t : List Bool} {x y : ℕ} (p : Run x t y) :
    (code t).2 = 3^t.count true ∧
    2^t.length*x = (code t).1 + 3^t.count true*y := by
  induction p with
  | nil => simp [code]
  | @double t y _ ih =>
    have eq : code (t ++ [false]) = (2*(code t).1, (code t).2) := by
      simp [code]
    simp [eq, ih.1, pow_succ]
    linear_combination 2 * ih.2
  | @inverseOdd t y z _ e ih =>
    have eq : code (t ++ [true]) = (2*(code t).1+(code t).2, 3*(code t).2) := by
      simp [code]
    simp [eq, ih.1, pow_succ, mul_comm 3]
    linear_combination 2 * ih.2 + 3^t.count true * e

private theorem cancel {x y k n : ℕ} (h : 2^k*x ≡ 2^k*y [MOD 3^n]) :
    x ≡ y [MOD 3^n] :=
  Nat.ModEq.cancel_left_of_coprime
    (((by decide : Nat.Coprime 3 2).pow_left n).pow_right k) h

/-- The same tail fixes the initial state modulo one trit per odd letter. -/
theorem tail_mod {t : List Bool} {x y x' y' : ℕ} (p : Run x t y) (p' : Run x' t y') :
    x ≡ x' [MOD 3^t.count true] := by
  apply cancel (k := t.length)
  unfold Nat.ModEq
  rw [(formula p).2, (formula p').2, Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left]

/-- The projected prefix may have any number of odd letters at least Q. -/
def Lifted (H M Q a : ℕ) (t : List Bool) (u : ℕ) : Prop :=
  0 < u ∧ u < 3^M ∧ ∃ (w : List Bool) (x y : ℕ), Valid w ∧ Q ≤ w.count true ∧
    w.count false = a ∧ x+1+RiseShadow.dist w = 2^a*(2^H*u) ∧ Run x t y

private theorem count_pool {H M Q a : ℕ} {t : List Bool} {U D : Finset ℕ}
    (ht : t.count true ≤ M) (hU : ∀ u ∈ U, Lifted H M Q a t u)
    (mem : ∀ w : List Bool, Valid w → Q ≤ w.count true → w.count false = a →
      RiseShadow.dist w ∈ D) :
    U.card ≤ D.card * 3^(M-t.count true) := by
  classical
  let r := t.count true
  have wit : ∀ u ∈ U, ∃ d x y : ℕ, d ∈ D ∧ x+1+d = 2^a*(2^H*u) ∧ Run x t y := by
    intro u hu
    obtain ⟨_, _, w, x, y, valid, hq, ha, e, run⟩ := hU u hu
    exact ⟨_, x, y, mem w valid hq ha, e, run⟩
  choose! d x y h using wit
  let f (u : ℕ) := (d u, u / 3^r)
  have size : U.card ≤ (D ×ˢ Finset.range (3^(M-r))).card := by
    apply Finset.card_le_card_of_injOn f
    · intro u hu
      refine Finset.mem_product.mpr ⟨(h u hu).1, Finset.mem_range.mpr ?_⟩
      change u / 3^r < 3^(M-r)
      rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.sub_add_cancel ht]
      exact (hU u hu).2.1
    · intro u hu v hv eq
      have de : d u = d v := congrArg Prod.fst eq
      have qe : u / 3^r = v / 3^r := congrArg Prod.snd eq
      have z := ((tail_mod (h u hu).2.2 (h v hv).2.2).add_right 1).add_right (d u)
      have ev := (h v hv).2.1
      rw [← de] at ev
      rw [(h u hu).2.1, ev] at z
      have re : u % 3^r = v % 3^r := cancel (cancel z)
      have eu := Nat.mod_add_div u (3^r)
      rw [re, qe, Nat.mod_add_div] at eu
      exact eu.symm
  rw [Finset.card_product, Finset.card_range] at size
  exact size

/-- The unrestricted estimate also counts the empty prefix at height zero. -/
theorem count_all {H M Q a : ℕ} {t : List Bool} {U : Finset ℕ}
    (ht : t.count true ≤ M) (hU : ∀ u ∈ U, Lifted H M Q a t u) :
    (U.card : ℝ) ≤ 2^a * 3^(M-t.count true) := by
  have size : U.card ≤ (Finset.range (2^a)).card * 3^(M-t.count true) := by
    apply count_pool ht hU
    intro w valid _ ha
    rw [Finset.mem_range, ← ha]
    exact valid.bound
  rw [Finset.card_range] at size
  exact_mod_cast size

theorem count_sharp {H M Q a : ℕ} {t : List Bool} {U : Finset ℕ}
    (pos : 1 ≤ Q) (ht : t.count true ≤ M) (hU : ∀ u ∈ U, Lifted H M Q a t u) :
    (U.card : ℝ) ≤ (5/2 : ℝ)^a * (2/3)^Q * 3^(M-t.count true) := by
  let B : ℝ := (5/2 : ℝ)^a * (2/3)^Q
  have size : U.card ≤ (Finset.Icc 1 ⌊B⌋₊).card * 3^(M-t.count true) := by
    apply count_pool ht hU
    intro w valid hq ha
    have ne : w ≠ [] := by
      rintro rfl
      simp at hq
      omega
    exact Finset.mem_Icc.mpr ⟨valid.positive ne, Nat.le_floor (dist_sharp valid ha hq).le⟩
  rw [Nat.card_Icc, Nat.add_sub_cancel] at size
  calc
    _ ≤ (⌊B⌋₊ : ℝ) * 3^(M-t.count true) := by exact_mod_cast size
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.floor_le (by unfold B; positivity)) (by positivity)

/-- Counting all rise heights at once costs a single interval of
possible distances. No separate factor for the height occurs. -/
theorem count {H M Q a : ℕ} {t : List Bool} {U : Finset ℕ}
    (pos : 1 ≤ Q) (ht : t.count true ≤ M) (hU : ∀ u ∈ U, Lifted H M Q a t u) :
    (U.card : ℝ) ≤ 3^a * (2/3 : ℝ)^Q * 3^(M-t.count true) := by
  refine (count_sharp pos ht hU).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by norm_num) (by norm_num) a) (by positivity)) (by positivity)

#print axioms count_all
#print axioms count_sharp
#print axioms count

end CollatzConjecture.RiseCode

/-!
# A weighted count of inverse tails after an odd rise

The natural number a counts doubles before the split. In the remaining
word, true is an inverse odd step and false a double. The affordability
inequality limits the combined number of doubles. Two elementary
geometric sums give a uniform bound for all excess caps M.
-/

namespace CollatzConjecture.RiseTail

open Finset

private def words : ℕ → Finset (List Bool)
  | 0 => {[]}
  | n+1 => insert [] ((words n).image (true :: ·) ∪ (words n).image (false :: ·))

private theorem words_mem {t : List Bool} {n : ℕ} (h : t.length ≤ n) :
    t ∈ words n := by
  induction n generalizing t with
  | zero => simpa [words] using h
  | succ n ih =>
    cases t with
    | nil => simp [words]
    | cons b t =>
      have ht := ih (t := t) (by simpa using h)
      rw [words]
      apply mem_insert_of_mem
      cases b
      · exact mem_union_right _ (mem_image_of_mem _ ht)
      · exact mem_union_left _ (mem_image_of_mem _ ht)

/-- All pairs satisfying the count and growth inequalities. -/
def Codes (M : ℕ) : Finset (ℕ × List Bool) :=
  ((range (2*M+1)) ×ˢ (words (2*M))).filter fun p =>
    p.2.count true ≤ M ∧ 2^(p.1+p.2.length) ≤ 3^(p.2.count true)

@[simp] theorem mem_Codes {M a : ℕ} {t : List Bool} :
    (a,t) ∈ Codes M ↔ t.count true ≤ M ∧ 2^(a+t.length) ≤ 3^(t.count true) := by
  rw [Codes, mem_filter]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  have len : a+t.length ≤ 2*M := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    rw [pow_mul]
    exact h.2.trans ((Nat.pow_le_pow_right (by decide) h.1).trans
      (Nat.pow_le_pow_left (by decide) _))
  exact mem_product.mpr ⟨mem_range.mpr (by omega), words_mem (t := t) (by omega)⟩

theorem mem_Codes_iff {M : ℕ} {p : ℕ × List Bool} :
    p ∈ Codes M ↔ p.2.count true ≤ M ∧ 2^(p.1+p.2.length) ≤ 3^(p.2.count true) :=
  mem_Codes

noncomputable section

private def wt (t : List Bool) : ℝ :=
  (2/3:ℝ)^(t.count true) * (8/25:ℝ)^(t.count false)

private theorem word_mass (n : ℕ) : ∑ t ∈ words n, wt t ≤ 75 := by
  induction n with
  | zero => norm_num [words, wt]
  | succ n ih =>
    have sep : Disjoint ((words n).image (true :: ·)) ((words n).image (false :: ·)) := by
      rw [disjoint_left]
      simp
    have inj (c : Bool) : Set.InjOn (c :: ·) (↑(words n) : Set (List Bool)) := by
      intro u _ v _ h
      simpa using h
    have one (t : List Bool) : wt (true :: t) = (2/3) * wt t := by
      simp [wt, pow_succ]
      ring
    have two (t : List Bool) : wt (false :: t) = (8/25) * wt t := by
      simp [wt, pow_succ]
      ring
    rw [words, sum_insert (by simp), sum_union sep, sum_image (inj true), sum_image (inj false)]
    simp only [one, two, ← Finset.mul_sum, show wt [] = 1 by simp [wt]]
    linarith

private theorem prefix_mass (n : ℕ) : ∑ a ∈ range n, (24/25:ℝ)^a ≤ 25 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [sum_range_succ']
    simp only [pow_succ', ← Finset.mul_sum, pow_zero]
    linarith

/-- For r odds and d doubles, the growth condition implies 5d ≤ 3r.
Cubing then bounds the reciprocal weight of all d doubles by 2^r. -/
private theorem charge {d r : ℕ} (growth : 2^(d+r) ≤ 3^r) :
    1 ≤ (2:ℝ)^r * (8/25:ℝ)^d := by
  have ratio : 5*d ≤ 3*r := by
    have h : 2^((d+r)*5) ≤ (2:ℕ)^(8*r) := by
      rw [pow_mul, pow_mul 2 8 r]
      calc
        _ ≤ (3^r)^5 := Nat.pow_le_pow_left growth 5
        _ = (3^5)^r := by rw [← pow_mul, ← pow_mul, Nat.mul_comm r]
        _ ≤ _ := Nat.pow_le_pow_left (by decide) r
    have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h
    omega
  have h : (25/8:ℝ)^d ≤ 2^r := by
    have cubes : ((25/8:ℝ)^d)^3 ≤ ((2:ℝ)^r)^3 := by
      calc
        _ = ((25/8:ℝ)^3)^d := by rw [← pow_mul, ← pow_mul, Nat.mul_comm d]
        _ ≤ ((2:ℝ)^5)^d := pow_le_pow_left₀ (by positivity) (by norm_num) d
        _ = (2:ℝ)^(5*d) := (pow_mul ..).symm
        _ ≤ 2^(3*r) := pow_le_pow_right₀ (by norm_num) ratio
        _ = ((2:ℝ)^r)^3 := by rw [← pow_mul, Nat.mul_comm 3]
    exact le_of_not_gt fun bad => (not_lt_of_ge cubes)
      (pow_lt_pow_left₀ bad (by positivity) (by decide))
  calc
    _ = (25/8:ℝ)^d * (8/25:ℝ)^d := by rw [← mul_pow]; norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_right h (by positivity)

private theorem point {a M : ℕ} {t : List Bool} (h : (a,t) ∈ Codes M) :
    (3:ℝ)^a * 3^(M-t.count true) ≤ 3^M * ((24/25:ℝ)^a * wt t) := by
  obtain ⟨le, gain⟩ := mem_Codes.mp h
  rw [← List.count_false_add_count_true, ← Nat.add_assoc] at gain
  have factor : (3:ℝ)^M * (2/3:ℝ)^t.count true =
      3^(M-t.count true) * 2^t.count true := by
    conv_lhs =>
      lhs
      rw [← Nat.sub_add_cancel le, pow_add]
    rw [mul_assoc, ← mul_pow]
    norm_num
  calc
    _ ≤ ((3:ℝ)^a * 3^(M-t.count true)) *
        (2^t.count true * (8/25:ℝ)^(a+t.count false)) :=
      le_mul_of_one_le_right (by positivity) (charge gain)
    _ = (3^M * (2/3:ℝ)^t.count true) *
        (3^a * (8/25:ℝ)^a * (8/25:ℝ)^t.count false) := by
      rw [factor, pow_add]
      ring
    _ = _ := by
      unfold wt
      rw [← mul_pow (3:ℝ) (8/25)]
      norm_num
      ring

/-- Weighted tail count, uniform in M, including the empty tail. -/
theorem total (M : ℕ) :
    (∑ p ∈ Codes M, (3:ℝ)^p.1 * 3^(M-p.2.count true)) ≤ 1875 * (3:ℝ)^M := by
  let f := fun p : ℕ × List Bool => (24/25:ℝ)^p.1 * wt p.2
  have sub : Codes M ⊆ (range (2*M+1)) ×ˢ words (2*M) := filter_subset _ _
  have mass : ∑ p ∈ Codes M, f p ≤ 1875 := by
    refine (sum_le_sum_of_subset_of_nonneg (f := f) sub ?_).trans ?_
    · intros; dsimp [f, wt]; positivity
    · simp only [sum_product, f, ← Finset.mul_sum, ← Finset.sum_mul]
      exact (mul_le_mul (prefix_mass _) (word_mass _)
        (sum_nonneg (by intros; unfold wt; positivity)) (by norm_num)).trans (by norm_num)
  calc
    _ ≤ ∑ p ∈ Codes M, (3:ℝ)^M * f p := sum_le_sum fun p hp => point hp
    _ = (3:ℝ)^M * ∑ p ∈ Codes M, f p := (Finset.mul_sum ..).symm
    _ ≤ (3:ℝ)^M * 1875 := mul_le_mul_of_nonneg_left mass (by positivity)
    _ = _ := mul_comm _ _

#print axioms mem_Codes
#print axioms total

end
end CollatzConjecture.RiseTail

/-!
# Shallow payments over the full rise

A pair consists of the number a of doubles before the split and an
inverse tail. Its weight counts up to 2^a prefix displacements and
allows each odd tail letter to fix one ternary digit.
The full price inequality makes this weighted count small even when
all words satisfying the price are included.
-/

namespace CollatzConjecture.RiseShallow

open Finset

private def words : ℕ → Finset (List Bool)
  | 0 => {[]}
  | n+1 => insert [] ((words n).image (true :: ·) ∪ (words n).image (false :: ·))

private theorem words_mem {t : List Bool} {n : ℕ} (h : t.length ≤ n) :
    t ∈ words n := by
  induction n generalizing t with
  | zero => simpa [words] using h
  | succ n ih =>
    cases t with
    | nil => simp [words]
    | cons b t =>
      have ht := ih (t := t) (by simpa using h)
      rw [words]
      apply mem_insert_of_mem
      cases b
      · exact mem_union_right _ (mem_image_of_mem _ ht)
      · exact mem_union_left _ (mem_image_of_mem _ ht)

/-- All pairs satisfying the count and growth inequalities. -/
def Codes (M : ℕ) : Finset (ℕ × List Bool) :=
  ((range (2*M+1)) ×ˢ (words (2*M))).filter fun p =>
    p.2.count true ≤ M ∧ 5308443 * 2^(p.1+p.2.length) ≤ 4 * 3^(p.2.count true)

@[simp] theorem mem_Codes {M a : ℕ} {t : List Bool} :
    (a,t) ∈ Codes M ↔ t.count true ≤ M ∧ 5308443 * 2^(a+t.length) ≤ 4 * 3^(t.count true) := by
  rw [Codes, mem_filter]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  have len : a+t.length ≤ 2*M := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    rw [pow_mul]
    have small : 2^(a+t.length) ≤ 3^(t.count true) := by omega
    exact small.trans ((Nat.pow_le_pow_right (by decide) h.1).trans
      (Nat.pow_le_pow_left (by decide) _))
  exact mem_product.mpr ⟨mem_range.mpr (by omega), words_mem (t := t) (by omega)⟩

theorem mem_Codes_iff {M : ℕ} {p : ℕ × List Bool} :
    p ∈ Codes M ↔ p.2.count true ≤ M ∧ 5308443 * 2^(p.1+p.2.length) ≤ 4 * 3^(p.2.count true) :=
  mem_Codes

noncomputable section

private def wt (t : List Bool) : ℝ :=
  (17/25:ℝ)^(t.count true) * (3/10:ℝ)^(t.count false)

private theorem word_mass (n : ℕ) : ∑ t ∈ words n, wt t ≤ 50 := by
  induction n with
  | zero => norm_num [words, wt]
  | succ n ih =>
    have sep : Disjoint ((words n).image (true :: ·)) ((words n).image (false :: ·)) := by
      rw [disjoint_left]
      simp
    have inj (c : Bool) : Set.InjOn (c :: ·) (↑(words n) : Set (List Bool)) := by
      intro u _ v _ h
      simpa using h
    have one (t : List Bool) : wt (true :: t) = (17/25) * wt t := by
      simp [wt, pow_succ]
      ring
    have two (t : List Bool) : wt (false :: t) = (3/10) * wt t := by
      simp [wt, pow_succ]
      ring
    rw [words, sum_insert (by simp), sum_union sep, sum_image (inj true), sum_image (inj false)]
    simp only [one, two, ← Finset.mul_sum, show wt [] = 1 by simp [wt]]
    linarith

private theorem prefix_mass (n : ℕ) : ∑ a ∈ range n, (3/5:ℝ)^a ≤ 5/2 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [sum_range_succ']
    simp only [pow_succ', ← Finset.mul_sum, pow_zero]
    linarith

/-- The price exceeds 2^20. Taking the seventh power and comparing
fourth powers gives rational weights for the odd and doubling steps. -/
private theorem charge {d r : ℕ} (growth : 5308443 * 2^(d+r) ≤ 4 * 3^r) :
    (2:ℝ)^35 ≤ (3 * (17/25):ℝ)^r * (3/10:ℝ)^d := by
  have gain : (2:ℝ)^20 ≤ (3/2:ℝ)^r * (1/2:ℝ)^d := by
    rw [div_pow, div_pow, one_pow, div_mul_div_comm, mul_one, mul_comm ((2:ℝ)^r),
      ← pow_add, le_div_iff₀ (by positivity)]
    have h : 2^20 * 2^(d+r) ≤ (3:ℕ)^r := by norm_num; omega
    exact_mod_cast h
  have fourth : ((2:ℝ)^35)^4 ≤ ((3 * (17/25):ℝ)^r * (3/10:ℝ)^d)^4 := by
    calc
      _ = ((2:ℝ)^20)^7 := by rw [← pow_mul, ← pow_mul]
      _ ≤ ((3/2:ℝ)^r * (1/2:ℝ)^d)^7 := pow_le_pow_left₀ (by positivity) gain _
      _ ≤ _ := by
        rw [mul_pow, mul_pow, pow_right_comm _ r 7, pow_right_comm _ d 7,
          pow_right_comm _ r 4, pow_right_comm _ d 4]
        exact mul_le_mul (pow_le_pow_left₀ (by positivity) (by norm_num) _)
          (pow_le_pow_left₀ (by positivity) (by norm_num) _) (by positivity) (by positivity)
  exact le_of_not_gt fun bad => (not_lt_of_ge fourth)
    (pow_lt_pow_left₀ bad (by positivity) (by decide))

private theorem point {a M : ℕ} {t : List Bool} (h : (a,t) ∈ Codes M) :
    (2:ℝ)^35 * (2^a * 3^(M-t.count true)) ≤ 3^M * ((3/5:ℝ)^a * wt t) := by
  obtain ⟨le, gain⟩ := mem_Codes.mp h
  rw [← List.count_false_add_count_true, ← Nat.add_assoc] at gain
  calc
    _ ≤ ((3 * (17/25):ℝ)^t.count true * (3/10:ℝ)^(a+t.count false)) *
        (2^a * 3^(M-t.count true)) := mul_le_mul_of_nonneg_right (charge gain) (by positivity)
    _ = _ := by
      have eq : (3:ℝ)^M = 3^(M-t.count true) * 3^t.count true := by
        rw [← pow_add, Nat.sub_add_cancel le]
      unfold wt
      rw [eq, show (3/5:ℝ) = 2 * (3/10) by norm_num, pow_add, mul_pow, mul_pow]
      ring

/-- All pairs under the cap satisfying the full price inequality. -/
theorem total (M : ℕ) :
    (∑ p ∈ Codes M, (2:ℝ)^p.1 * 3^(M-p.2.count true)) ≤ (125/2^35:ℝ) * (3:ℝ)^M := by
  let f := fun p : ℕ × List Bool => (3/5:ℝ)^p.1 * wt p.2
  have sub : Codes M ⊆ (range (2*M+1)) ×ˢ words (2*M) := filter_subset _ _
  have mass : ∑ p ∈ Codes M, f p ≤ 125 := by
    refine (sum_le_sum_of_subset_of_nonneg (f := f) sub ?_).trans ?_
    · intros; dsimp [f, wt]; positivity
    · simp only [sum_product, f, ← Finset.mul_sum, ← Finset.sum_mul]
      exact (mul_le_mul (prefix_mass _) (word_mass _)
        (sum_nonneg (by intros; unfold wt; positivity)) (by norm_num)).trans (by norm_num)
  apply (mul_le_mul_iff_right₀ (by positivity : (0:ℝ) < 2^35)).mp
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ p ∈ Codes M, (3:ℝ)^M * f p := sum_le_sum fun p hp => point hp
    _ = (3:ℝ)^M * ∑ p ∈ Codes M, f p := (Finset.mul_sum ..).symm
    _ ≤ (3:ℝ)^M * 125 := mul_le_mul_of_nonneg_left mass (by positivity)
    _ = _ := by ring

#print axioms mem_Codes
#print axioms mem_Codes_iff
#print axioms total

end
end CollatzConjecture.RiseShallow

/-!
# Counting paid contacts at all positive heights of a forced odd rise

Read the forward shortcut steps backwards. The first inverse letter
must be D. An initial I merely cancels a rise step, and the estimate
uses the remaining height. The cap applies to the excess odd count.
-/

namespace CollatzConjecture.RiseCount

open RiseShadow SparseCylinderFitsCount Function Finset

/-- Split a genuine run after q inverse odd letters. -/
theorem split_run {mq y q : ℕ} {a : List Bool} (path : Run mq a y)
    (enough : q ≤ a.count true) :
    ∃ w u x, a = w ++ u ∧ w.count true = q ∧ Run mq w x ∧ Run x u y := by
  induction path with
  | nil => exact ⟨[], [], mq, rfl, by symm; simpa using enough, .nil, .nil⟩
  | @double w x _ ih =>
    simp at enough
    obtain ⟨p, u, z, rfl, cnt, h, t⟩ := ih enough
    exact ⟨p, u ++ [false], z, by simp, cnt, h, .double t⟩
  | @inverseOdd w x y prev edge ih =>
    by_cases eq : (w ++ [true]).count true = q
    · exact ⟨w ++ [true], [], y, by simp, eq, .inverseOdd prev edge, .nil⟩
    simp at enough eq
    obtain ⟨p, u, z, rfl, cnt, h, t⟩ := ih (by omega)
    exact ⟨p, u ++ [true], z, by simp, cnt, h, .inverseOdd t edge⟩

theorem chain {a b : List Bool} {x y z : ℕ}
    (p : Run x a y) (q : Run y b z) : Run x (a ++ b) z := by
  induction q with
  | nil => simpa using p
  | double _ ih => simpa only [List.append_assoc] using Run.double ih
  | inverseOdd _ edge ih => simpa only [List.append_assoc] using Run.inverseOdd ih edge

theorem reversePath (j y : ℕ) : ∃ w : List Bool,
    Run (shortcutStep^[j] y) w y ∧ w.count true = shortcutOddCount j y := by
  induction j generalizing y with
  | zero => exact ⟨[], .nil, by simp [shortcutOddCount]⟩
  | succ j ih =>
    obtain ⟨w, hw, hc⟩ := ih (shortcutStep y)
    rw [iterate_succ_apply, shortcutOddCount]
    by_cases he : Even y
    · have e : 2 * shortcutStep y = y := by
        rw [shortcutStep, ite_eq_left he]
        rw [Nat.even_iff] at he
        omega
      exact ⟨w ++ [false], by simpa only [e] using Run.double hw, by simp [he, hc]⟩
    · have e : 2 * shortcutStep y + 2 = 3*(y+1) := by
        rw [shortcutStep, ite_eq_right he]
        rw [Nat.even_iff] at he
        omega
      exact ⟨w ++ [true], .inverseOdd hw e, by simp [he, hc]⟩

theorem Dfirst {j y mq : ℕ} (hit : shortcutStep^[j+1] y = mq)
    (ev : Even (shortcutStep^[j] y)) :
    ∃ w : List Bool, Run mq w y ∧ w.head? = some false ∧
      w.count true = shortcutOddCount (j+1) y := by
  obtain ⟨t, ht, hc⟩ := reversePath j y
  have e : 2*mq = shortcutStep^[j] y := by
    rw [← hit, iterate_succ_apply', shortcutStep, ite_eq_left ev]
    rw [Nat.even_iff] at ev
    omega
  have p : Run mq [false] (shortcutStep^[j] y) := e ▸ Run.double (.nil (start := mq))
  exact ⟨[false] ++ t, chain p ht, rfl, by rw [shortcutOddCount_add]; simp [hc, shortcutOddCount, ev]⟩

/-- Time j+1 is an arrival via an even departure, so that reversing
the path begins by doubling. No clock bound is imposed. -/
def Contact (N Q k : ℕ) : Prop :=
  Fits N k ∧ ∃ q mq j y : ℕ, Q ≤ q ∧ q ≤ 4*N+102 ∧
    2^q*(mq+1) = 3^q*(972*k+67+1) ∧ 0 < y ∧
    196609*y ≤ 10+144*k ∧ shortcutStep^[j+1] y = mq ∧ Even (shortcutStep^[j] y) ∧
    shortcutOddCount (j+1) y ≤ q+(N+5)

theorem count_by_codes {M Q H : ℕ} {U : Finset ℕ} (pos : 1 ≤ Q)
    (codes : ∀ u ∈ U, ∃ p ∈ RiseTail.Codes M, RiseCode.Lifted H M Q p.1 p.2 u) :
    (U.card : ℝ) ≤ 1875 * (3:ℝ)^M * (2/3:ℝ)^Q := by
  classical
  let C := RiseTail.Codes M
  let P := fun (p : ℕ × List Bool) u => RiseCode.Lifted H M Q p.1 p.2 u
  have cp : (U.card:ℝ) ≤ ∑ p ∈ C, ((U.filter (P p)).card:ℝ) := by
    suffices h : ∑ _u ∈ U, (1:ℝ) ≤ ∑ p ∈ C, ∑ u ∈ U with P p u, (1:ℝ) by simpa using h
    simp only [sum_filter]
    rw [sum_comm]
    refine sum_le_sum fun u hu => ?_
    obtain ⟨p, hp, pu⟩ := codes u hu
    have hp' : P p u := pu
    have nn : ∀ i ∈ C, (0:ℝ) ≤ if P i u then 1 else 0 := by intros; split <;> norm_num
    simpa only [ite_eq_left hp'] using single_le_sum nn hp
  refine cp.trans (le_trans ?_ (mul_le_mul_of_nonneg_right (RiseTail.total M) (by positivity)))
  rw [Finset.sum_mul]
  refine sum_le_sum fun p hp => ?_
  rw [mul_right_comm]
  exact RiseCode.count (H := H) pos (RiseTail.mem_Codes_iff.mp hp).1
    (fun u hu => (mem_filter.mp hu).2)

theorem shallow_by_codes {M Q H : ℕ} {U : Finset ℕ} 
    (codes : ∀ u ∈ U, ∃ p ∈ RiseShallow.Codes M, RiseCode.Lifted H M Q p.1 p.2 u) :
    (U.card : ℝ) ≤ (125/2^35:ℝ) * (3:ℝ)^M := by
  classical
  let C := RiseShallow.Codes M
  let P := fun (p : ℕ × List Bool) u => RiseCode.Lifted H M Q p.1 p.2 u
  have cp : (U.card:ℝ) ≤ ∑ p ∈ C, ((U.filter (P p)).card:ℝ) := by
    suffices h : ∑ _u ∈ U, (1:ℝ) ≤ ∑ p ∈ C, ∑ u ∈ U with P p u, (1:ℝ) by simpa using h
    simp only [sum_filter]
    rw [sum_comm]
    refine sum_le_sum fun u hu => ?_
    obtain ⟨p, hp, pu⟩ := codes u hu
    have hp' : P p u := pu
    have nn : ∀ i ∈ C, (0:ℝ) ≤ if P i u then 1 else 0 := by intros; split <;> norm_num
    simpa only [ite_eq_left hp'] using single_le_sum nn hp
  refine cp.trans (le_trans ?_ (RiseShallow.total M))
  refine sum_le_sum fun p hp => ?_
  exact RiseCode.count_all (H := H) (Q := Q) (RiseShallow.mem_Codes_iff.mp hp).1
    (fun u hu => (mem_filter.mp hu).2)

theorem encode {M Q m mq q u y : ℕ} {w : List Bool}
    (height : m+1 = 2^(4*M+82)*u) (hu : 0 < u) (lt : u < 3^M)
    (rise : 2^q*(mq+1) = 3^q*(m+1)) (path : Run mq w y)
    (cash : 5308443*y ≤ 4*m+2) (cap : w.count true ≤ q+M)
    (lo : Q ≤ q) (first : q = 0 ∨ w.head? ≠ some true) :
    ∃ p ∈ RiseShallow.Codes M, RiseCode.Lifted (4*M+82) M Q p.1 p.2 u := by
  have hi := (RisePrice.fits height hu rise path cash cap).1
  obtain ⟨v, t, x, rfl, cnt, p, tail⟩ := split_run path hi.le
  have head : v.head? ≠ some true := by
    intro bad
    cases v with
    | nil => simp at bad
    | cons b vs =>
      simp at bad
      subst b
      simp at first cnt
      omega
  have hv := (transfer_cleared (m := m) head (by rw [cnt]; exact rise)).mp p
  rw [height] at hv
  rw [List.count_append, cnt] at cap
  have fee := (RisePrice.excessPrice height hu rise path (r := t.count true)
    (by rw [List.count_append, cnt]) (by omega)).mp cash
  rw [List.count_append, show t.count true + (v.count false + t.count false) =
    v.count false + t.length by have := List.count_true_add_count_false t; omega] at fee
  exact ⟨(v.count false,t), RiseShallow.mem_Codes.mpr ⟨by omega,fee⟩, hu,lt,v,x,y,hv.1,
    cnt.symm ▸ lo,rfl,hv.2,tail⟩

/-- The positive lift parametrizing the buyer. -/
def number (N k : ℕ) := (17+243*k) / 2^(4*N+100)

theorem data {N k : ℕ} (fit : Fits N k) :
    972*k+67+1 = 2^(4*(N+5)+82)*number N k ∧ 0 < number N k ∧ number N k < 3^(N+5) := by
  have eq : 2^(4*N+100)*number N k = 17+243*k := Nat.mul_div_cancel' fit.1
  have small := fit.2.2
  change 17+243*k < 2^(4*N+100)*3^(N+5) at small
  rw [← eq] at small
  refine ⟨?_,?_, Nat.lt_of_mul_lt_mul_left small⟩
  · rw [show 4*(N+5)+82 = 2+(4*N+100) by omega, pow_add, mul_assoc, eq]; omega
  · by_contra! h
    rw [show number N k = 0 by omega, mul_zero] at eq
    omega

theorem number_inj {N k l : ℕ} (fk : Fits N k) (fl : Fits N l)
    (eq : number N k = number N l) : k = l := by
  have hk := (data fk).1
  rw [eq, ← (data fl).1] at hk
  omega

theorem affordable {N Q k : ℕ} (contact : Contact N Q k) :
    ∃ p ∈ RiseShallow.Codes (N+5),
      RiseCode.Lifted (4*(N+5)+82) (N+5) Q p.1 p.2 (number N k) := by
  obtain ⟨fit,q,mq,j,y,lo,_,rise,_,cash,hit,ev,cap⟩ := contact
  obtain ⟨w, hw, hd, hc⟩ := Dfirst hit ev
  obtain ⟨eq, pos, lt⟩ := data fit
  exact encode eq pos lt rise hw (by omega) (by omega) lo (.inr (by simp [hd]))

/-- The height cutoff costs a geometric factor on the entire union.
The same bound works for all Fits, without a residue condition on k. -/
theorem all_heights {N Q : ℕ} {K : Finset ℕ} (pos : 1 ≤ Q)
    (contacts : ∀ k ∈ K, Contact N Q k) :
    (K.card:ℝ) ≤ 1875 * (3:ℝ)^(N+5) * (2/3:ℝ)^Q := by
  have hin : Set.InjOn (number N) K :=
    fun k hk l hl => number_inj (contacts k hk).1 (contacts l hl).1
  rw [← card_image_of_injOn hin]
  apply count_by_codes (H := 4*(N+5)+82) pos
  intro u hu
  obtain ⟨k, hk, rfl⟩ := mem_image.mp hu
  obtain ⟨p, hp, ok⟩ := affordable (contacts k hk)
  obtain ⟨lim, fee⟩ := RiseShallow.mem_Codes_iff.mp hp
  exact ⟨p,RiseTail.mem_Codes_iff.mpr ⟨lim,by omega⟩,ok⟩

#print axioms all_heights

end CollatzConjecture.RiseCount

/-!
# Binomial bounds for the projection on the forced rise

At a cut after l excess odd letters, a record with a doubles leaves at
most b-a doubles for the tail. Summing over the possible records costs a
constant factor. In the range of depths relevant to the upper bound,
Stirling's estimate also saves half a logarithm.
-/

namespace CollatzConjecture.RiseBinomial

open Finset Real

/-- The ratio of consecutive binomial factors is at most 2/5. -/
theorem series {l b : ℕ} (h : 3*b ≤ 2*l) :
    (∑ a ∈ range (b+1), 2^a * (l+(b-a)).choose l) ≤ 5 * (l+b).choose l := by
  induction b with
  | zero => simp
  | succ b ih =>
    have step : 5 * (l+b).choose l ≤ 2 * (l+(b+1)).choose l := by
      apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos (l+b))
      rw [mul_assoc, Nat.choose_mul_succ_eq, show l+b+1-l = b+1 by omega, Nat.add_assoc l]
      nlinarith [Nat.mul_le_mul_left ((l+(b+1)).choose l) h]
    rw [sum_range_succ']
    simp only [Nat.succ_sub_succ_eq_sub, pow_succ', mul_assoc, ← Finset.mul_sum,
      pow_zero, one_mul, Nat.sub_zero]
    have := ih (by omega)
    omega

/-- Bound one term of the weighted binomial expansion. -/
theorem tangent (l b : ℕ) {μ : ℝ} (hμ : 1 < μ) :
    log ((l+b).choose l : ℝ) ≤ l * log μ + b * log (μ/(μ-1)) := by
  have hp : 0 < μ - 1 := by linarith
  have hc : 0 < ((l+b).choose l : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
  have ht : (μ-1)^b * ((l+b).choose l : ℝ) ≤ μ^(l+b) := by
    have nn : ∀ i ∈ range (l+b+1),
        0 ≤ (1:ℝ)^i * (μ-1)^(l+b-i) * ((l+b).choose i : ℝ) := by
      intros
      positivity
    have s := single_le_sum nn (show l ∈ range (l+b+1) by simp)
    rw [← add_pow, show (1:ℝ) + (μ-1) = μ by ring] at s
    simpa using s
  have le := log_le_log (by positivity) ht
  rw [log_mul (by positivity) hc.ne', log_pow, log_pow, Nat.cast_add] at le
  rw [log_div (by linarith) hp.ne']
  linarith

/-- The entropy is bounded by its tangent for every choice of μ. -/
private theorem entropy {x y μ : ℝ} (hx : 0 < x) (hy : 0 < y) (hμ : 1 < μ) :
    (x+y) * log (x+y) - x * log x - y * log y ≤
      x * log μ + y * log (μ/(μ-1)) := by
  have hm : 0 < μ := by linarith
  have hp : 0 < μ-1 := by linarith
  have aux (w t : ℝ) (hw : 0 < w) (ht : 0 < t) :
      w * log (x+y) - w * log w - w * log t ≤ (x+y)/t - w := by
    have e := mul_le_mul_of_nonneg_left
      (log_le_sub_one_of_pos (show 0 < (x+y)/w/t by positivity)) hw.le
    rw [log_div (by positivity) ht.ne', log_div (by positivity) hw.ne'] at e
    rw [mul_sub w _ 1, mul_div_assoc', mul_div_cancel₀ _ hw.ne'] at e
    linarith
  have split : (x+y)/μ + (x+y)/(μ/(μ-1)) = x+y := by
    field_simp
    ring
  linarith only [aux x μ hx hm, aux y (μ/(μ-1)) hy (by positivity), split]

/-- Uniform logarithmic Stirling bounds with explicit remainders. -/
private theorem factorial_bounds {n : ℕ} (hn : 0 < n) :
    let r := log (n.factorial : ℝ) - (n * log n - n + log n / 2)
    11/12 ≤ r ∧ r ≤ 1 := by
  cases n with
  | zero => omega
  | succ n =>
    have lo := Stirling.log_stirlingSeq_bounded_by_constant n
    have hi : log (Stirling.stirlingSeq (n+1)) ≤ log (Stirling.stirlingSeq 1) :=
      Stirling.log_stirlingSeq'_antitone (Nat.zero_le n)
    rw [Stirling.stirlingSeq_one, log_div (by positivity) (by positivity), log_exp,
      log_sqrt (by norm_num)] at hi
    rw [Stirling.log_stirlingSeq_formula, log_mul (by positivity) (by positivity),
      log_div (by positivity) (by positivity), log_exp] at lo hi
    dsimp
    constructor <;> linarith only [lo, hi]

/-- The square-root saving holds uniformly once b ≥ l/2. -/
theorem sharp {l b : ℕ} {μ : ℝ} (hμ : 1 < μ) (hl : 0 < l) (hb : l ≤ 2*b) :
    log ((l+b).choose l : ℝ) ≤ l * log μ + b * log (μ/(μ-1)) - log l / 2 := by
  have hb' : 0 < b := by omega
  have hc : 0 < ((l+b).choose l : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
  have c : ((l+b).choose l : ℝ) * l.factorial * b.factorial = (l+b).factorial := by
    have ce := Nat.choose_mul_factorial_mul_factorial (show l ≤ l+b by omega)
    rw [Nat.add_sub_cancel_left] at ce
    exact_mod_cast ce
  have e := congrArg Real.log c
  rw [log_mul (by positivity) (by positivity), log_mul hc.ne' (by positivity)] at e
  have logN : log ((l+b : ℕ) : ℝ) ≤ log b + 2 * log 2 := by
    rw [two_mul, ← log_mul (show (2:ℝ) ≠ 0 by norm_num) (by norm_num),
      ← log_mul (by positivity) (by positivity)]
    exact log_le_log (by positivity) (by exact_mod_cast (show l+b ≤ b*(2*2) by omega))
  have top := (factorial_bounds (show 0 < l+b by omega)).2
  rw [Nat.cast_add] at top logN
  linarith only [e, top, (factorial_bounds hl).1, (factorial_bounds hb').1, logN,
    Real.log_two_lt_d9, entropy (x := l) (y := b) (by positivity) (by positivity) hμ]

end CollatzConjecture.RiseBinomial

/-!
# The critical depth of the projection on the forced rise

The entropy equation selects the tangent whose leading term balances
the ternary cells. Stirling's square-root saving gives an explicit
logarithmic correction uniform in the height and the doubling budget.
-/

namespace CollatzConjecture.RiseDepth

open Real

/-- The power budget gives the exact slope bound on the number of doubles. -/
theorem budget {b M : ℕ} (hp : 2^b * 2^M ≤ 3^M) :
    (b : ℝ) ≤ (log 3 / log 2 - 1) * M := by
  have h2 : 0 < log 2 := log_pos (by norm_num)
  have h := log_le_log (by positivity)
    (show (2:ℝ)^b * 2^M ≤ 3^M by exact_mod_cast hp)
  rw [log_mul (by positivity) (by positivity), log_pow, log_pow, log_pow] at h
  apply (mul_le_mul_iff_left₀ h2).mp
  field_simp
  linarith

/-- The projected cell count gives the sharp logarithmic upper bound. -/
theorem sharp {ℓ b M : ℕ} {μ : ℝ} (hμ : 1 < μ) (hμ3 : μ < 3)
    (he : log μ + (μ-1)*log (μ/(μ-1)) = log 3)
    (hl : 0 < ℓ) (hm : M ≤ 2*ℓ) (hb : ℓ ≤ 2*b)
    (hp : 2^b * 2^M ≤ 3^M) (hc : 3^ℓ ≤ 6*3^16*(ℓ+b).choose ℓ) :
    (ℓ : ℝ) ≤ ((log 3 / log 2 - 1) / (μ-1)) * M -
      log M / (2 * log (3/μ)) + (log (6*3^16) + log 2 / 2) / log (3/μ) := by
  have hμ0 : 0 < μ := by linarith
  have hpμ : 0 < μ - 1 := by linarith
  have hg : 0 < log (3/μ) := log_pos ((one_lt_div hμ0).mpr hμ3)
  have ht : (μ-1) * log (μ/(μ-1)) = log (3/μ) := by
    rw [log_div (by norm_num) hμ0.ne']
    linarith
  have hc' := log_le_log (by positivity)
    (show (3:ℝ)^ℓ ≤ 6*3^16*((ℓ+b).choose ℓ : ℝ) by exact_mod_cast hc)
  rw [log_pow, log_mul (by positivity)
    (show ((ℓ+b).choose ℓ : ℝ) ≠ 0 by exact_mod_cast (Nat.choose_pos (by omega)).ne')] at hc'
  have hm' : log M ≤ log 2 + log ℓ := by
    rw [← log_mul (by positivity) (by positivity)]
    by_cases hz : M = 0
    · simp only [hz, Nat.cast_zero, log_zero]
      exact log_nonneg (by exact_mod_cast (show 1 ≤ 2*ℓ by omega))
    · exact log_le_log (by positivity) (by exact_mod_cast hm)
  have hratio : (log 3 / log 2 - 1) / (μ-1) * M * log (3/μ) =
      (log 3 / log 2 - 1) * M * log (μ/(μ-1)) := by
    rw [← ht]
    field_simp
  have hgain : 0 < log (μ/(μ-1)) := log_pos ((one_lt_div hpμ).mpr (by linarith))
  have hlog : log (3/μ) = log 3 - log μ := log_div (by norm_num) hμ0.ne'
  apply (mul_le_mul_iff_left₀ hg).mp
  rw [add_mul, sub_mul, hratio, div_mul_cancel₀ _ hg.ne',
    show log M / (2 * log (3/μ)) * log (3/μ) = log M / 2 by field_simp, hlog]
  norm_num at hc' ⊢
  linarith only [hc', hm', RiseBinomial.sharp hμ hl hb,
    mul_le_mul_of_nonneg_right (budget hp) hgain.le]

/-- An elementary rational interval for the doubling rate. -/
theorem beta_bounds :
    7 / 12 < log 3 / log 2 - 1 ∧ log 3 / log 2 - 1 < 10 / 17 := by
  have h2 : 0 < log 2 := log_pos (by norm_num)
  have lo := log_lt_log (by positivity) (show (2:ℝ)^19 < 3^12 by norm_num)
  have hi := log_lt_log (by positivity) (show (3:ℝ)^17 < 2^27 by norm_num)
  rw [log_pow, log_pow] at lo hi
  norm_num at lo hi
  constructor <;> field_simp <;> linarith

private noncomputable def entropy (x : ℝ) := log x + (x-1) * log (x/(x-1))

private theorem endpoints :
    entropy (41/25) < log 3 ∧ log 3 < entropy (23/14) := by
  have lo := log_lt_log (by positivity)
    (show (41:ℝ)^41 < 3^25 * 25^25 * 16^16 by norm_num)
  have hi := log_lt_log (by positivity)
    (show (3:ℝ)^14 * 14^14 * 9^9 < 23^23 by norm_num)
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_pow, log_pow, log_pow, log_pow] at lo hi
  norm_num at lo hi
  unfold entropy
  rw [show (41:ℝ)/25 - 1 = 16/25 by norm_num, show (23:ℝ)/14 - 1 = 9/14 by norm_num,
    show (41:ℝ)/25 / (16/25) = 41/16 by norm_num,
    show (23:ℝ)/14 / (9/14) = 23/9 by norm_num,
    log_div (by norm_num) (by norm_num), log_div (by norm_num) (by norm_num),
    log_div (by norm_num) (by norm_num), log_div (by norm_num) (by norm_num)]
  constructor <;> linarith

/-- The defining entropy equation has a solution in the indicated range. -/
theorem exists_mu :
    ∃ μ : ℝ, 1 < μ ∧ μ < 3 ∧ log μ + (μ-1)*log (μ/(μ-1)) = log 3 := by
  have hc : ContinuousOn entropy (Set.Icc (41/25) (23/14)) := by
    intro x hx
    have hp : 1 < x := by linarith [hx.1]
    have hp' : 0 < x-1 := by linarith
    have hx' : 0 < x := by linarith
    apply ContinuousAt.continuousWithinAt
    unfold entropy
    fun_prop (disch := positivity)
  obtain ⟨μ, hμ, he⟩ := intermediate_value_Icc (by norm_num) hc
    (show log 3 ∈ Set.Icc (entropy (41/25)) (entropy (23/14)) from
      ⟨endpoints.1.le, endpoints.2.le⟩)
  exact ⟨μ, by linarith [hμ.1], by linarith [hμ.2], he⟩

private theorem entropy_mono {x y : ℝ} (hx : 1 < x) (hxy : x < y) :
    entropy x < entropy y := by
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := by linarith
  have hx1 : 0 < x - 1 := by linarith
  have hy1 : 0 < y - 1 := by linarith
  have h₁ := log_le_sub_one_of_pos (show 0 < x / y by positivity)
  have h₂ := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos
    (show 0 < x/(x-1) / (y/(y-1)) by positivity)) hx1.le
  rw [log_div hx0.ne' hy0.ne'] at h₁
  rw [log_div (by positivity) (by positivity)] at h₂
  have h₃ : x / y - 1 + (x-1) * (x/(x-1) / (y/(y-1)) - 1) = 0 := by
    field_simp
    ring
  have h₄ : 0 < log (y/(y-1)) := log_pos ((one_lt_div hy1).mpr (by linarith))
  unfold entropy
  linarith only [h₁, h₂, h₃, mul_lt_mul_of_pos_right hxy h₄]

/-- The two exact endpoint comparisons bracket every admissible root. -/
theorem mu_bounds {μ : ℝ} (hμ : 1 < μ)
    (he : log μ + (μ-1)*log (μ/(μ-1)) = log 3) :
    41/25 < μ ∧ μ < 23/14 := by
  change entropy μ = log 3 at he
  constructor
  · by_contra! h
    rcases h.eq_or_lt with h | h
    · rw [h] at he
      exact endpoints.1.ne he
    · exact (lt_trans (entropy_mono hμ h) endpoints.1).ne he
  · by_contra! h
    rcases h.eq_or_lt with h | h
    · rw [← h] at he
      exact endpoints.2.ne he.symm
    · exact (lt_trans endpoints.2 (entropy_mono (by norm_num) h)).ne he.symm

/-- The critical density lies between 90 and 92 percent. -/
theorem delta_bounds {μ : ℝ} (hμ : 1 < μ)
    (he : log μ + (μ-1)*log (μ/(μ-1)) = log 3) :
    90 / 100 < (log 3 / log 2 - 1) / (μ-1) ∧
      (log 3 / log 2 - 1) / (μ-1) < 92 / 100 := by
  have hp : 0 < μ - 1 := by linarith
  have hm := mu_bounds hμ he
  rw [lt_div_iff₀ hp, div_lt_iff₀ hp]
  constructor <;> linarith [beta_bounds.1, beta_bounds.2]

/-- At smaller depths the same bound follows from the gap to the critical
density, without any assumption on the number of projected cells. -/
theorem small {ℓ M : ℕ} {μ : ℝ} (hμ : 1 < μ) (hμ3 : μ < 3)
    (he : log μ + (μ-1)*log (μ/(μ-1)) = log 3) (hsmall : 100*ℓ ≤ 89*M) :
    (ℓ : ℝ) ≤ ((log 3 / log 2 - 1) / (μ-1)) * M -
      log M / (2 * log (3/μ)) + (log (6*3^16) + log 2 / 2) / log (3/μ) := by
  have hμ0 : 0 < μ := by linarith
  have hg : 0 < log (3/μ) := log_pos ((one_lt_div hμ0).mpr hμ3)
  have hgap : 1/4 ≤ log (3/μ) := by
    have h := log_le_sub_one_of_pos (show 0 < μ / 3 by positivity)
    rw [log_div hμ0.ne' (by norm_num)] at h
    rw [log_div (by norm_num) hμ0.ne']
    linarith [(mu_bounds hμ he).2]
  have hlog : log M ≤ M / 200 + log 200 := by
    by_cases hz : M = 0
    · simp only [hz, Nat.cast_zero, log_zero, zero_div, zero_add]
      exact log_nonneg (by norm_num)
    · have h := log_le_sub_one_of_pos (show 0 < (M:ℝ)/200 by positivity)
      rw [log_div (by positivity) (by norm_num)] at h
      linarith
  have hd : (ℓ:ℝ) + M/100 ≤ ((log 3 / log 2 - 1) / (μ-1)) * M := by
    have hs : 100 * (ℓ:ℝ) ≤ 89 * M := by exact_mod_cast hsmall
    linarith only [hs, mul_le_mul_of_nonneg_right (delta_bounds hμ he).1.le
      (show 0 ≤ (M:ℝ) by positivity)]
  have hc := log_le_log (by norm_num) (show (200:ℝ) ≤ 6*3^16 by norm_num)
  apply (mul_le_mul_iff_left₀ hg).mp
  rw [add_mul, sub_mul, div_mul_cancel₀ _ hg.ne',
    show log M / (2 * log (3/μ)) * log (3/μ) = log M / 2 by field_simp]
  norm_num at hc ⊢
  linarith only [hc, hlog, log_nonneg (show (1:ℝ) ≤ 200 by norm_num),
    log_nonneg (show (1:ℝ) ≤ 2 by norm_num), mul_le_mul_of_nonneg_right hd hg.le,
    mul_le_mul_of_nonneg_right hgap (show 0 ≤ (M:ℝ) by positivity)]

/-- For depths above 89 percent, the exact integral doubling budget satisfies
both the geometric series condition and the Stirling range condition. -/
theorem choose_budget {ℓ M : ℕ} (hM : 16 ≤ M) (hl : ℓ ≤ M) (hlarge : 89*M < 100*ℓ) :
    ∃ b : ℕ, 2^b * 2^M ≤ 3^M ∧ 3^M < 2^(M+b+1) ∧ 3*b ≤ 2*ℓ ∧ ℓ ≤ 2*b := by
  have lo := Nat.pow_log_le_self 2 (show 3^M ≠ 0 by positivity)
  have hi := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (3^M)
  have hn : M ≤ Nat.log 2 (3^M) := Nat.le_of_lt_succ
    ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
      ((Nat.pow_le_pow_left (by decide : 2 ≤ 3) M).trans_lt hi))
  obtain ⟨b,eq⟩ := Nat.exists_eq_add_of_le hn
  rw [eq] at lo hi
  rw [Nat.add_comm M, pow_add] at lo
  refine ⟨b, lo, hi, ?_⟩
  have h2 : 0 < log 2 := log_pos (by norm_num)
  have h := log_lt_log (by positivity)
    (show (3:ℝ)^M < 2^(M+b+1) by exact_mod_cast hi)
  rw [log_pow, log_pow, Nat.cast_add, Nat.cast_add, Nat.cast_one] at h
  have h₁ : (log 3/log 2 - 1) * M < b + (1:ℝ) := by field_simp; linarith
  have h₂ := budget lo
  have hp : 0 < (M:ℝ) := by exact_mod_cast (show 0 < M by omega)
  have h₃ := mul_lt_mul_of_pos_right beta_bounds.1 hp
  have h₄ := mul_lt_mul_of_pos_right beta_bounds.2 hp
  have h₅ : 16 ≤ (M:ℝ) := by exact_mod_cast hM
  have h₆ : (ℓ:ℝ) ≤ M := by exact_mod_cast hl
  have h₇ : 89 * (M:ℝ) < 100 * ℓ := by exact_mod_cast hlarge
  constructor
  · exact_mod_cast (show 3*(b:ℝ) ≤ 2*ℓ by linarith only [h₂, h₄, h₇, hp])
  · exact_mod_cast (show (ℓ:ℝ) ≤ 2*b by linarith only [h₁, h₃, h₅, h₆])

end CollatzConjecture.RiseDepth

/-!
# Prefixes at a fixed excess odd depth on the rise

A code records the number of doubles before the split, the projected
distance, and the shortest following prefix containing l inverse odd
steps. The empty prefix represents depth zero. Pascal's identity counts
these prefixes with any unused doubles left out of the word.
-/

namespace CollatzConjecture.RisePrefixes

open Finset RiseShadow

private def words : ℕ → ℕ → Finset (List Bool)
  | 0, _ => {[]}
  | l+1, 0 => (words l 0).image (true :: ·)
  | l+1, b+1 =>
    (words l (b+1)).image (true :: ·) ∪ (words (l+1) b).image (false :: ·)
termination_by l b => l + b

private theorem mem_words {t : List Bool} {l b : ℕ} :
    t ∈ words l b ↔ t.count true = l ∧ t.count false ≤ b ∧
      (t = [] ∨ t.getLast? = some true) := by
  induction t generalizing l b with
  | nil => cases l <;> cases b <;> simp [words]
  | cons e t ih =>
    cases l with
    | zero =>
      rw [words, mem_singleton]
      refine ⟨by simp, ?_⟩
      rintro ⟨h, _, hnil | last⟩
      · exact hnil
      · exact False.elim ((List.count_eq_zero.mp h) (List.mem_of_getLast? last))
    | succ l =>
      cases e with
      | true =>
        have last : (true :: t).getLast? = some true ↔ t = [] ∨ t.getLast? = some true := by
          cases t <;> simp
        cases b <;> simp [words, ih, last]
      | false =>
        have last : (false :: t).getLast? = some true ↔ t.getLast? = some true := by
          cases t <;> simp
        cases b with
        | zero => simp [words]
        | succ b =>
          simp [words, ih, last]
          rintro h _ rfl
          simp at h

private theorem words_card (l b : ℕ) : (words l b).card = (l+b).choose l := by
  have inj (e : Bool) : Function.Injective (fun t : List Bool => e :: t) := by
    intro u v h
    simpa using h
  induction l generalizing b with
  | zero => simp [words]
  | succ l ih =>
    induction b with
    | zero => rw [words, card_image_of_injective _ (inj true), ih]; simp
    | succ b prev =>
      rw [words, card_union_of_disjoint (by simp [disjoint_left]),
        card_image_of_injective _ (inj true), card_image_of_injective _ (inj false),
        ih, prev, show l+1+b = l+(b+1) by omega,
        show l+1+(b+1) = l+(b+1)+1 by omega, Nat.choose_succ_succ]

/-- Distance and tail codes, including all rise heights simultaneously. -/
def Codes (l b : ℕ) : Finset (ℕ × ℕ × List Bool) :=
  (range (b+1)).biUnion fun a => {a} ×ˢ (range (2^a) ×ˢ words l (b-a))

theorem mem_Codes {a d l b : ℕ} {t : List Bool} :
    (a,d,t) ∈ Codes l b ↔ d < 2^a ∧ t.count true = l ∧ a + t.count false ≤ b ∧
      (t = [] ∨ t.getLast? = some true) := by
  simp only [Codes, mem_biUnion, mem_range, mem_product, mem_singleton, mem_words]
  constructor
  · rintro ⟨_, ha, rfl, hd, hl, hb, last⟩
    exact ⟨hd, hl, by omega, last⟩
  · rintro ⟨hd, hl, hb, last⟩
    exact ⟨a, by omega, rfl, hd, hl, by omega, last⟩

theorem odds {a d l b : ℕ} {t : List Bool} (h : (a,d,t) ∈ Codes l b) :
    t.count true = l :=
  (mem_Codes.mp h).2.1

theorem card_eq (l b : ℕ) :
    (Codes l b).card = ∑ a ∈ range (b+1), 2^a * (l+(b-a)).choose l := by
  unfold Codes
  rw [card_biUnion]
  · simp [card_product, words_card]
  · intro i _ j _ ne
    apply disjoint_left.mpr
    rintro ⟨a,d,t⟩ hi hj
    exact ne ((mem_singleton.mp (mem_product.mp hi).1).symm.trans
      (mem_singleton.mp (mem_product.mp hj).1))

theorem card (l b : ℕ) :
    (Codes l b).card ≤ ∑ a ∈ range (b+1), 2^a * (l+(b-a)).choose l :=
  (card_eq l b).le

/-- Stop at the l-th inverse odd step, even if the path continues. -/
theorem grab {x z l b a d : ℕ} {w : List Bool} (path : Run x w z)
    (h : l ≤ w.count true) (hb : a+w.count false ≤ b) (hd : d < 2^a) :
    ∃ t y, (a,d,t) ∈ Codes l b ∧ Run x t y := by
  induction path with
  | nil =>
    exact ⟨[], x, mem_Codes.mpr ⟨hd, (Nat.eq_zero_of_le_zero h).symm, hb, .inl rfl⟩, .nil⟩
  | double _ ih =>
    simp at h hb
    exact ih h (by omega)
  | @inverseOdd w u y p edge ih =>
    by_cases h' : l ≤ w.count true
    · exact ih h' (by simpa using hb)
    · have hl : (w ++ [true]).count true = l := by simp at h ⊢; omega
      exact ⟨_, y, mem_Codes.mpr ⟨hd, hl, hb, .inr (by simp)⟩, .inverseOdd p edge⟩

#print axioms mem_Codes
#print axioms odds
#print axioms card_eq
#print axioms card
#print axioms grab

end CollatzConjecture.RisePrefixes

/-!
# Counting projections of lifts at a fixed depth

The lift X can vary freely above a residue modulo 3^l. A displacement
and a common legal tail with r odd letters determine its low r digits.
-/

namespace CollatzConjecture.RiseResidue

def Witness (l a d : ℕ) (t : List Bool) (u : ℕ) : Prop :=
  u < 3^l ∧ ∃ X x y : ℕ, X % 3^l = u ∧ x+1+d = 2^a*X ∧ RiseShadow.Run x t y

theorem agree {l a d r u v : ℕ} {t : List Bool} (ht : t.count true = r)
    (le : r ≤ l) (hu : Witness l a d t u) (hv : Witness l a d t v) :
    u % 3^r = v % 3^r := by
  obtain ⟨_, X, x, y, hX, ex, hx⟩ := hu
  obtain ⟨_, Y, x', y', hY, ey, hy⟩ := hv
  have h := ((RiseCode.tail_mod hx hy).add_right 1).add_right d
  rw [ht, ex, ey] at h
  rw [← hX, ← hY, Nat.mod_mod_of_dvd X (Nat.pow_dvd_pow 3 le),
    Nat.mod_mod_of_dvd Y (Nat.pow_dvd_pow 3 le)]
  exact Nat.ModEq.cancel_left_of_coprime
    (((by decide : Nat.Coprime 3 2).pow_left r).pow_right a) h

theorem unique {l a d u v : ℕ} {t : List Bool} (ht : t.count true = l)
    (hu : Witness l a d t u) (hv : Witness l a d t v) : u = v := by
  have h := agree ht le_rfl hu hv
  rwa [Nat.mod_eq_of_lt hu.1, Nat.mod_eq_of_lt hv.1] at h

/-- Arbitrary finite displacement sets can be used for restricted rise heights. -/
theorem card_of_mem {l a r : ℕ} {t : List Bool} {U D : Finset ℕ}
    (ht : t.count true = r) (le : r ≤ l)
    (hU : ∀ u ∈ U, ∃ d ∈ D, Witness l a d t u) :
    U.card ≤ D.card * 3^(l-r) := by
  classical
  choose! d hd hw using hU
  let f (u : ℕ) := (d u, u / 3^r)
  have h : U.card ≤ (D ×ˢ Finset.range (3^(l-r))).card := by
    apply Finset.card_le_card_of_injOn f
    · intro u hu
      refine Finset.mem_product.mpr ⟨hd u hu, Finset.mem_range.mpr ?_⟩
      change u / 3^r < 3^(l-r)
      rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.sub_add_cancel le]
      exact (hw u hu).1
    · intro u hu v hv he
      have de : d u = d v := congrArg Prod.fst he
      have qe : u / 3^r = v / 3^r := congrArg Prod.snd he
      have re := agree ht le (hw u hu) (de.symm ▸ hw v hv)
      have eq := Nat.mod_add_div u (3^r)
      rw [re, qe, Nat.mod_add_div] at eq
      exact eq.symm
  rwa [Finset.card_product, Finset.card_range] at h

theorem card {l a r : ℕ} {t : List Bool} {U : Finset ℕ}
    (ht : t.count true = r) (le : r ≤ l)
    (hU : ∀ u ∈ U, ∃ d < 2^a, Witness l a d t u) :
    U.card ≤ 2^a * 3^(l-r) := by
  have h := card_of_mem (U := U) (a := a) (D := Finset.range (2^a)) ht le
    (by simpa only [Finset.mem_range] using hU)
  rwa [Finset.card_range] at h

#print axioms unique
#print axioms card

end CollatzConjecture.RiseResidue

/-!
# A finite projection bound for every affordable rise height

The common address is X = m+1 modulo 3^l. One label per occupied
address suffices. The word need neither start with D nor stop when
it first becomes affordable. The length and height are unrestricted.
-/

namespace CollatzConjecture.RiseProjection

open Function Finset RiseShadow RiseCount RiseResidue SparseCylinderFitsCount

/-- Initial I letters simply loop at the projected state 0. Erasing them
preserves the double count and the displacement formula. -/
theorem normalize {mq x v : ℕ} {w : List Bool} (path : Run mq w x)
    (rise : mq+1 = 3^w.count true * v) :
    ∃ p, Valid p ∧ p.count false = w.count false ∧ x+1+dist p = 2^w.length*v := by
  induction path generalizing v with
  | nil => exact ⟨[], .nil, rfl, by simpa using rise⟩
  | @double w x _ ih =>
    simp at rise
    obtain ⟨p, hp, cnt, he⟩ := ih rise
    refine ⟨p ++ [false], .double hp, by simp [cnt], ?_⟩
    rw [dist_D, List.length_append, List.length_singleton, pow_succ', mul_assoc, ← he]
    omega
  | @inverseOdd w x y _ edge ih =>
    obtain ⟨p, hp, cnt, he⟩ := ih (v := 3*v) (by simpa [pow_succ, mul_assoc] using rise)
    rw [mul_left_comm] at he
    by_cases zero : dist p = 0
    · refine ⟨p, hp, by simp [cnt], ?_⟩
      rw [List.length_append, List.length_singleton, pow_succ', mul_assoc]
      omega
    · refine ⟨p ++ [true], .inverseOdd hp (by omega) (by omega), by simp [cnt], ?_⟩
      rw [dist_I, List.length_append, List.length_singleton, pow_succ', mul_assoc]
      omega

/-- Projection of a paid tail. -/
def Bought (M l u : ℕ) : Prop :=
  ∃ (a d : ℕ) (t : List Bool), d < 2^a ∧ Witness l a d t u ∧
    t.count true ≤ M ∧ 5308443 * 2^(a+t.length) ≤ 4 * 3^t.count true

def AnyHeight (N k : ℕ) : Prop :=
  Fits N k ∧ ∃ q mq j y : ℕ, q ≤ 4*N+102 ∧
    2^q*(mq+1) = 3^q*(972*k+67+1) ∧ 0 < y ∧ 196609*y ≤ 10+144*k ∧
    shortcutStep^[j] y = mq ∧ shortcutOddCount j y ≤ q+(N+5)

theorem bought {N k : ℕ} (l : ℕ) (h : AnyHeight N k) :
    Bought (N+5) l ((972*k+68) % 3^l) := by
  obtain ⟨fit,q,mq,j,y,_,rise,_,cash,hit,cap⟩ := h
  obtain ⟨w, path, cnt⟩ := reversePath j y
  rw [hit] at path
  obtain ⟨height, hu, _⟩ := RiseCount.data fit
  have pay : 5308443*y ≤ 4*(972*k+67)+2 := by omega
  have en := (RisePrice.fits height hu rise path pay (by omega)).1
  obtain ⟨v,t,x,rfl,cv,p,s⟩ := split_run path en.le
  rw [List.count_append, cv] at cnt
  have fee := (RisePrice.excessPrice height hu rise path (r := t.count true)
    (by rw [List.count_append,cv]) (by omega)).mp pay
  have cop := (show Nat.Coprime 2 3 by decide).pow_left q
  obtain ⟨z, hz⟩ := (cop.pow_right q).dvd_of_dvd_mul_left
    (show 2^q ∣ 3^q*(972*k+67+1) from ⟨mq+1,rise.symm⟩)
  have hq : mq+1 = 3^v.count true * z := by
    apply Nat.mul_left_cancel (by positivity : 0 < 2^q)
    rw [cv,rise,hz,mul_left_comm]
  obtain ⟨v', pv, hd, hx⟩ := normalize p hq
  have start : x+1+dist v' = 2^v'.count false * (972*k+67+1) := by
    rw [hx,hd,hz,← mul_assoc,← pow_add,← cv,List.count_false_add_count_true]
  refine ⟨_,_,t,pv.bound,⟨Nat.mod_lt _ (by positivity),_,x,y,rfl,start,s⟩,by omega,?_⟩
  rw [hd]
  rw [List.count_append, show t.count true + (v.count false + t.count false) =
    v.count false + t.length by have := List.count_true_add_count_false t; omega] at fee
  exact fee

def short (l : ℕ) (p : ℕ × List Bool) (u : ℕ) : Prop :=
  ∃ d < 2^p.1, Witness l p.1 d p.2 u

def long (l : ℕ) (p : ℕ × ℕ × List Bool) (u : ℕ) : Prop :=
  Witness l p.1 p.2.1 p.2.2 u

theorem split {l M b u : ℕ} (hb : 3^M < 2^(M+b+1)) (h : Bought M l u) :
    (∃ p ∈ RiseShallow.Codes l, short l p u) ∨
    (∃ p ∈ RisePrefixes.Codes l b, long l p u) := by
  obtain ⟨a,d,t,hd,hw,ht,fee⟩ := h
  by_cases low : t.count true ≤ l
  · exact Or.inl ⟨(a,t),RiseShallow.mem_Codes.mpr ⟨low,fee⟩,d,hd,hw⟩
  have clock : 2^(M+(a+t.count false)) ≤ 3^M := by
    have sm : 2^(a+t.length) ≤ 3^t.count true := by omega
    calc
      _ = 2^(a+t.length) * 2^(M-t.count true) := by
        rw [← pow_add, show M+(a+t.count false) = a+t.length+(M-t.count true) by
          have := List.count_true_add_count_false t; omega]
      _ ≤ 3^t.count true * 3^(M-t.count true) :=
        Nat.mul_le_mul sm (Nat.pow_le_pow_left (by decide) _)
      _ = _ := by rw [← pow_add,Nat.add_sub_of_le ht]
  have le := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (clock.trans_lt hb)
  obtain ⟨lt,X,x,y,hX,eq,path⟩ := hw
  obtain ⟨v,z,code,run⟩ := RisePrefixes.grab (l := l) (b := b) path (by omega) (by omega) hd
  exact Or.inr ⟨(a,d,v),code,lt,X,x,z,hX,eq,run⟩

private theorem cover {α β : Type} {U : Finset ℕ} {C : Finset α} {D : Finset β}
    (f : α → ℕ → Prop) (g : β → ℕ → Prop)
    [∀ i, DecidablePred (f i)] [∀ i, DecidablePred (g i)]
    (cv : ∀ u ∈ U, (∃ p ∈ C, f p u) ∨ (∃ p ∈ D, g p u)) :
    (U.card:ℝ) ≤ (∑ p ∈ C, ((U.filter (f p)).card:ℝ)) +
        ∑ p ∈ D, ((U.filter (g p)).card:ℝ) := by
  classical
  have h : U ⊆ (C.biUnion fun p => U.filter (f p)) ∪ (D.biUnion fun p => U.filter (g p)) := by
    intro u hu
    rcases cv u hu with ⟨p,hp,ok⟩|⟨p,hp,ok⟩
    · exact mem_union_left _ (mem_biUnion.mpr ⟨p,hp,mem_filter.mpr ⟨hu,ok⟩⟩)
    · exact mem_union_right _ (mem_biUnion.mpr ⟨p,hp,mem_filter.mpr ⟨hu,ok⟩⟩)
  exact_mod_cast (card_le_card h).trans ((card_union_le _ _).trans
    (Nat.add_le_add card_biUnion_le card_biUnion_le))

theorem projected {l M b : ℕ} {U : Finset ℕ}
    (hb : 3^M < 2^(M+b+1)) (ratio : 3*b ≤ 2*l)
    (hu : ∀ u ∈ U, Bought M l u) :
    (U.card:ℝ) ≤ (125/2^35:ℝ)*3^l + 5*((l+b).choose l:ℝ) := by
  classical
  have cv := cover (short l) (long l) (fun u (h : u ∈ U) => split hb (hu u h))
  refine cv.trans (add_le_add (le_trans ?_ (RiseShallow.total l)) ?_)
  · refine sum_le_sum fun p hp => ?_
    exact_mod_cast RiseResidue.card rfl (RiseShallow.mem_Codes_iff.mp hp).1
      (U := U.filter (short l p)) (a := p.1) (fun u h => (mem_filter.mp h).2)
  · refine (sum_le_card_nsmul _ _ (1:ℝ) ?_).trans ?_
    · rintro ⟨a,d,t⟩ hp
      have cc := RisePrefixes.odds hp
      exact_mod_cast (Finset.card_le_one.mpr (fun u hu v hv =>
        RiseResidue.unique cc (mem_filter.mp hu).2 (mem_filter.mp hv).2) :
        (U.filter (long l (a,d,t))).card ≤ 1)
    · rw [nsmul_eq_mul,mul_one]
      exact_mod_cast (RisePrefixes.card l b).trans (RiseBinomial.series ratio)

#print axioms projected

/-- One paid Fits index in every depth-d address of C(1,11). -/
def Full (N d : ℕ) : Prop :=
  ∀ a < 3^d, a % 3^11 = 1 → ∃ k, k % 3^d = a ∧ AnyHeight N k

theorem occupancy {N d : ℕ} (hd : 11 ≤ d) (full : Full N d) :
    ∃ U : Finset ℕ, U.card = 3^(d-11) ∧ ∀ u ∈ U, Bought (N+5) (d+5) u := by
  let I := range (3^(d-11))
  have ex (i : ℕ) (hi : i ∈ I) : ∃ k, k%3^d = 1+3^11*i ∧ AnyHeight N k := by
    have h := mem_range.mp hi
    have h' := Nat.mul_le_mul_left (3^11) (Nat.succ_le_of_lt h)
    rw [← pow_add, Nat.add_sub_of_le hd,Nat.mul_succ] at h'
    exact full _ (by omega) (by rw [Nat.add_mul_mod_self_left]; decide)
  choose! k hk using ex
  let f := fun i => (972*k i+68) % 3^(d+5)
  have inj : Set.InjOn f I := by
    intro i hi j hj eq
    have ht : 972*k i+67 ≡ 972*k j+67 [MOD 3^(d+5)] :=
      Nat.ModEq.add_right_cancel' 1 eq
    have hm := (FitsInverseCount.target_mod_iff d (k i) (k j)).mp ht
    unfold Nat.ModEq at hm
    rw [(hk i hi).1, (hk j hj).1] at hm
    omega
  refine ⟨I.image f, (card_image_of_injOn inj).trans (card_range _), ?_⟩
  intro u hu
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
  exact bought _ (hk i hi).2

theorem necessary {N d b : ℕ} (hd : 11 ≤ d) (full : Full N d)
    (hb : 3^(N+5) < 2^(N+5+b+1)) (ratio : 3*b ≤ 2*(d+5)) :
    3^(d+5) ≤ 6*3^16*(d+5+b).choose (d+5) := by
  obtain ⟨U,card,mem⟩ := occupancy hd full
  have cp := projected hb ratio mem
  rw [card, Nat.cast_pow, Nat.cast_ofNat] at cp
  have eq : (3:ℝ)^(d+5) = 3^(d-11)*3^16 := by
    rw [← pow_add, show d-11+16 = d+5 by omega]
  rw [eq] at cp
  have small : 0 ≤ (3:ℝ)^(d-11) := by positivity
  have cc : (3:ℝ)^(d+5) ≤ 6*3^16*((d+5+b).choose (d+5) : ℝ) := by
    rw [eq]
    linarith only [cp,small]
  exact_mod_cast cc

open Real in
theorem ceiling {N d : ℕ} {μ : ℝ} (hμ : 1 < μ) (hμ3 : μ < 3)
    (he : log μ + (μ-1)*log (μ/(μ-1)) = log 3)
    (hd : 11 ≤ d) (hn : d ≤ N) (full : Full N d) :
    ((d+5:ℕ):ℝ) ≤ ((log 3 / log 2 - 1) / (μ-1)) * ((N+5:ℕ):ℝ) -
      log ((N+5:ℕ):ℝ) / (2 * log (3/μ)) + (log (6*3^16) + log 2/2) / log (3/μ) := by
  by_cases low : 100*(d+5) ≤ 89*(N+5)
  · exact RiseDepth.small hμ hμ3 he low
  obtain ⟨b,lo,hi,hu,hb⟩ := RiseDepth.choose_budget (M := N+5) (ℓ := d+5) (by omega) (by omega) (by omega)
  exact RiseDepth.sharp hμ hμ3 he (by omega) (by omega) (by omega) lo
    (necessary hd full hi (by omega))

#print axioms ceiling

end CollatzConjecture.RiseProjection

/-!
# Stop the projection at the first affordable prefix

The mass of the two children is exactly the mass of the parent.
One may therefore pay for the union of every continuation once at
the first prefix with sufficient gain.
-/

namespace CollatzConjecture.RiseStopMass
open RiseShadow RiseResidue RiseProjection Finset

private theorem prior {x y : ℕ} {p t : List Bool} {b : Bool}
    (h : Run x t y) (eq : t = p ++ [b]) : ∃ z, Run x p z := by
  cases h with
  | nil => simp at eq
  | double prev =>
    simp at eq
    exact ⟨_,eq.1 ▸ prev⟩
  | inverseOdd prev _ =>
    simp at eq
    exact ⟨_,eq.1 ▸ prev⟩

theorem restrict_run {x y : ℕ} {p t : List Bool} (h : Run x (p++t) y) :
    ∃ z, Run x p z := by
  induction t using List.reverseRecOn generalizing y with
  | nil => exact ⟨y,by simpa using h⟩
  | append_singleton t b ih =>
    rw [← List.append_assoc] at h
    obtain ⟨z,hz⟩ := prior h rfl
    exact ih hz

noncomputable def mass (l a : ℕ) (p : List Bool) : ℝ :=
  (16/5308443^2:ℝ)*3^l*(1/2)^a*3^(p.count true)/4^p.length

theorem conserved (l a : ℕ) (p : List Bool) :
    mass l a (p++[true]) + mass l a (p++[false]) = mass l a p := by
  simp [mass,pow_succ]
  ring

def Fee (a : ℕ) (p : List Bool) : Prop :=
  5308443*2^(a+p.length) ≤ 4*3^(p.count true)

theorem price {l a : ℕ} {p : List Bool} (le : p.count true ≤ l) (fee : Fee a p) :
    (2:ℝ)^a * 3^(l-p.count true) ≤ mass l a p := by
  have f : (5308443:ℝ)*2^(a+p.length) ≤ 4*3^p.count true := by
    unfold Fee at fee
    exact_mod_cast fee
  have sq := pow_le_pow_left₀ (by positivity) f 2
  rw [mul_pow,mul_pow,pow_add] at sq
  have eq : (3:ℝ)^l = 3^(l-p.count true)*3^p.count true := by
    rw [← pow_add,Nat.sub_add_cancel le]
  unfold mass
  rw [eq, div_pow, one_pow, show (4:ℝ)^p.length = (2^p.length)^2 by
    rw [pow_right_comm]; norm_num]
  field_simp
  convert sq using 1 <;> ring

def Ext (l a n : ℕ) (p : List Bool) (u : ℕ) : Prop :=
  ∃ t : List Bool, t.length ≤ n ∧ (p++t).count true ≤ l ∧ Fee a (p++t) ∧
    ∃ d < 2^a, Witness l a d (p++t) u

private theorem stop {l a n : ℕ} {p : List Bool} {U : Finset ℕ}
    (fee : Fee a p) (seen : ∀ u ∈ U, Ext l a n p u) : (U.card:ℝ) ≤ mass l a p := by
  rcases U.eq_empty_or_nonempty with he|⟨v,hv⟩
  · rw [he,card_empty,Nat.cast_zero]; unfold mass; positivity
  obtain ⟨t,_,le,_⟩ := seen v hv
  rw [List.count_append] at le
  have small : p.count true ≤ l := by omega
  apply le_trans _ (price small fee)
  have cv : ∀ u ∈ U, ∃ d < 2^a, Witness l a d p u := by
    intro u hu
    obtain ⟨s,_,_,_,d,hd,lt,X,x,y,hX,ex,path⟩ := seen u hu
    obtain ⟨z,hz⟩ := restrict_run path
    exact ⟨d,hd,lt,X,x,z,hX,ex,hz⟩
  exact_mod_cast RiseResidue.card rfl small cv

theorem paths {l a n : ℕ} {p : List Bool} {U : Finset ℕ}
    (seen : ∀ u ∈ U, Ext l a n p u) : (U.card:ℝ) ≤ mass l a p := by
  classical
  induction n generalizing p U with
  | zero =>
    by_cases fee : Fee a p
    · exact stop fee seen
    have empty : U = ∅ := eq_empty_iff_forall_notMem.mpr (by
      intro u hu
      obtain ⟨t,ht,_,f,_⟩ := seen u hu
      have : t = [] := by simpa using ht
      exact fee (by simpa [this] using f))
    rw [empty,card_empty,Nat.cast_zero]; unfold mass; positivity
  | succ n ih =>
    by_cases fee : Fee a p
    · exact stop fee seen
    let A := Ext l a n (p++[true])
    have a₁ := ih (p := p++[true]) (U := U.filter A)
      (fun _ h => (mem_filter.mp h).2)
    have a₂ := ih (p := p++[false]) (U := U.filter fun u => ¬ A u) (by
      intro u hu
      obtain ⟨mem,ne⟩ := mem_filter.mp hu
      obtain ⟨t,len,le,f,h⟩ := seen u mem
      cases t with
      | nil => exact (fee (by simpa using f)).elim
      | cons b t =>
        have e : Ext l a n (p++[b]) u :=
          ⟨t,by simpa using len, by simpa using le, by simpa using f, by simpa using h⟩
        cases b
        · exact e
        · exact (ne e).elim)
    have both := add_le_add a₁ a₂
    rwa [← Nat.cast_add,card_filter_add_card_filter_not,conserved] at both

private theorem cover {α β : Type} {U : Finset ℕ} {C : Finset α} {D : Finset β}
    (f : α → ℕ → Prop) (g : β → ℕ → Prop)
    [∀ i, DecidablePred (f i)] [∀ i, DecidablePred (g i)]
    (cv : ∀ u ∈ U, (∃ p ∈ C, f p u) ∨ (∃ p ∈ D, g p u)) :
    (U.card:ℝ) ≤ (∑ p ∈ C, ((U.filter (f p)).card:ℝ)) +
        ∑ p ∈ D, ((U.filter (g p)).card:ℝ) := by
  classical
  have h : U ⊆ (C.biUnion fun p => U.filter (f p)) ∪ (D.biUnion fun p => U.filter (g p)) := by
    intro u hu
    rcases cv u hu with ⟨p,hp,ok⟩|⟨p,hp,ok⟩
    · exact mem_union_left _ (mem_biUnion.mpr ⟨p,hp,mem_filter.mpr ⟨hu,ok⟩⟩)
    · exact mem_union_right _ (mem_biUnion.mpr ⟨p,hp,mem_filter.mpr ⟨hu,ok⟩⟩)
  exact_mod_cast (card_le_card h).trans ((card_union_le _ _).trans
    (Nat.add_le_add card_biUnion_le card_biUnion_le))


private theorem geo (n : ℕ) : ∑ a ∈ range n, (1/2:ℝ)^a ≤ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ']
    simp only [pow_succ', ← Finset.mul_sum, pow_zero]
    linarith

theorem projected {l M b : ℕ} {U : Finset ℕ}
    (hb : 3^M < 2^(M+b+1)) (ratio : 3*b ≤ 2*l)
    (hu : ∀ u ∈ U, Bought M l u) :
    (U.card:ℝ) ≤ (32/5308443^2:ℝ)*3^l + 5*((l+b).choose l:ℝ) := by
  classical
  let R := fun a => Ext l a (2*l) []
  have cv : ∀ u ∈ U, (∃ a ∈ range (2*l+1), R a u) ∨
      (∃ p ∈ RisePrefixes.Codes l b, long l p u) := by
    intro u h
    rcases RiseProjection.split hb (hu u h) with ⟨⟨a,t⟩,hp,hw⟩ | hi
    · obtain ⟨le,fee⟩ := RiseShallow.mem_Codes.mp hp
      have len : a+t.length ≤ 2*l := by
        apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
        rw [pow_mul]
        have sm : 2^(a+t.length) ≤ 3^t.count true := by omega
        exact sm.trans ((Nat.pow_le_pow_right (by decide) le).trans
          (Nat.pow_le_pow_left (by decide) _))
      exact .inl ⟨a,mem_range.mpr (by omega),t,by omega,le,fee,hw⟩
    · exact .inr hi
  refine (cover R (long l) cv).trans (add_le_add ?_ ?_)
  · refine (sum_le_sum (g := fun a => mass l a []) (fun a _ =>
      paths (n := 2*l) (U := U.filter (R a)) (fun u h => (mem_filter.mp h).2))).trans ?_
    simp only [mass,List.count_nil,List.length_nil,pow_zero,mul_one,div_one,← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left (geo _) (by positivity)).trans_eq (by ring)
  · refine (sum_le_card_nsmul _ _ (1:ℝ) ?_).trans ?_
    · rintro ⟨a,d,t⟩ hp
      have cc := RisePrefixes.odds hp
      exact_mod_cast (Finset.card_le_one.mpr (fun u hu v hv =>
        RiseResidue.unique cc (mem_filter.mp hu).2 (mem_filter.mp hv).2) :
        (U.filter (long l (a,d,t))).card ≤ 1)
    · rw [nsmul_eq_mul,mul_one]
      exact_mod_cast (RisePrefixes.card l b).trans (RiseBinomial.series ratio)


#print axioms paths
#print axioms projected
end CollatzConjecture.RiseStopMass

/-!
# Projection after the available trits

RiseTen.ceiling treats the two-chunk cut at positive height.
RiseAllCeiling.ceiling treats all heights and any fixed linear cap.
Both display their Diophantine spacing hypotheses explicitly.
-/

namespace CollatzConjecture.RisePolynomial

open RiseShadow Finset

private noncomputable def factor (d : ℕ) : ℝ :=
  (2 * d + 1 : ℝ) / (2 * d - 1)

private theorem factors (s : Finset ℕ) (hs : ∀ d ∈ s, 0 < d) :
    ∏ d ∈ s, factor d ≤ 2 * (s.card : ℝ) + 1 := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert d s hmax ih =>
    have hn : d ∉ s := fun h => lt_irrefl d (hmax d h)
    have hp := hs d (mem_insert_self _ _)
    have hs' : ∀ x ∈ s, 0 < x := fun x hx => hs x (mem_insert_of_mem hx)
    have hsub : s ⊆ Finset.Ioo 0 d :=
      fun x hx => mem_Ioo.mpr ⟨hs' x hx, hmax x hx⟩
    have hcard := card_le_card hsub
    rw [Nat.card_Ioo] at hcard
    have hd : (1 : ℝ) ≤ d := by exact_mod_cast hp
    have hlt : (s.card : ℝ) + 1 ≤ d := by exact_mod_cast (show s.card + 1 ≤ d by omega)
    rw [prod_insert hn, card_insert_of_notMem hn, Nat.cast_add, Nat.cast_one]
    have den : 0 < (2 * d - 1 : ℝ) := by linarith
    refine (mul_le_mul_of_nonneg_left (ih hs') (show 0 ≤ factor d by unfold factor; positivity)).trans ?_
    rw [factor, div_mul_eq_mul_div, div_le_iff₀ den]
    linarith

private theorem double_sq (d : ℕ) (hd : 0 < d) :
    (2 * (2 * (d : ℝ) + 1)) ^ 2 ≤ (2 * d : ℝ) ^ 2 * (4 * factor d) := by
  have one : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have den : 0 < (2 * d - 1 : ℝ) := by linarith
  unfold factor
  field_simp
  linarith

private theorem witnesses {w : List Bool} (hw : Valid w) :
    ∃ s : Finset ℕ,
      (∀ d ∈ s, 0 < d ∧ ∃ u, Valid u ∧ u.length < w.length ∧ RiseShadow.dist u = d) ∧
      s.card ≤ w.count false ∧
      (2 * (RiseShadow.dist w : ℝ)) ^ 2 ≤
        ((2 : ℝ) ^ w.count false * (2/3) ^ w.count true) ^ 2 * ∏ d ∈ s, factor d := by
  induction hw with
  | nil => exact ⟨∅, by simp, by simp, by simp⟩
  | @double w h ih =>
    by_cases emp : w = []
    · subst w
      exact ⟨∅, by simp, by simp, by norm_num [RiseShadow.dist]⟩
    obtain ⟨s, hs, hc, he⟩ := ih
    have hp := h.positive emp
    have hn : RiseShadow.dist w ∉ s := by
      intro mem
      obtain ⟨_, u, hu, len, eq⟩ := hs _ mem
      exact (ne_of_lt len) (congrArg List.length (dist_injective hu h eq))
    refine ⟨insert (RiseShadow.dist w) s, ?_, ?_, ?_⟩
    · intro d hd
      rcases mem_insert.mp hd with rfl | hd
      · exact ⟨hp, w, h, by simp, rfl⟩
      obtain ⟨p, u, hu, len, eq⟩ := hs _ hd
      exact ⟨p, u, hu, by simp; omega, eq⟩
    · simpa [card_insert_of_notMem hn] using hc
    · have one : (1 : ℝ) ≤ RiseShadow.dist w := by exact_mod_cast hp
      have den : 0 < (2 * RiseShadow.dist w - 1 : ℝ) := by linarith
      have pos : 0 ≤ 4 * factor (RiseShadow.dist w) := by unfold factor; positivity
      rw [prod_insert hn, dist_D]
      push_cast
      simp only [List.count_append, show [false].count false = 1 by decide,
        show [false].count true = 0 by decide, add_zero, pow_succ]
      refine (double_sq _ hp).trans ((mul_le_mul_of_nonneg_right he pos).trans_eq ?_)
      ring
  | @inverseOdd w h hp hd ih =>
    obtain ⟨s, hs, hc, he⟩ := ih
    refine ⟨s, ?_, by simpa using hc, ?_⟩
    · intro d hd
      obtain ⟨p, u, hu, len, eq⟩ := hs _ hd
      exact ⟨p, u, hu, by simp; omega, eq⟩
    · have eq : 3 * RiseShadow.dist (w ++ [true]) = 2 * RiseShadow.dist w := by
        rw [dist_I]
        omega
      have cv : (3 : ℝ) * RiseShadow.dist (w ++ [true]) = 2 * RiseShadow.dist w := by
        exact_mod_cast eq
      have e : (RiseShadow.dist (w ++ [true]) : ℝ) = RiseShadow.dist w * (2/3 : ℝ) := by
        linarith only [cv]
      rw [e]
      simp only [List.count_append, show [true].count false = 0 by decide,
        show [true].count true = 1 by decide, add_zero, pow_succ]
      linear_combination (4/9) * he

theorem dist_sq {w : List Bool} (hw : Valid w) :
    (2 * (RiseShadow.dist w : ℝ)) ^ 2 ≤
      ((2 : ℝ) ^ w.count false * (2/3) ^ w.count true) ^ 2 *
        (2 * (w.count false : ℝ) + 1) := by
  obtain ⟨s, hs, hc, he⟩ := witnesses hw
  have hsr : (s.card : ℝ) ≤ w.count false := by exact_mod_cast hc
  refine he.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
  exact (factors s (fun d hd => (hs d hd).1)).trans (by linarith)

theorem dist_bound {w : List Bool} {a Q : ℕ} (hw : Valid w)
    (ha : w.count false = a) (hq : Q ≤ w.count true) :
    (RiseShadow.dist w : ℝ) ≤ (a + 1 : ℝ) * 2 ^ a * (2/3) ^ Q := by
  subst a
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) hq) (by positivity))
  have cmp : 2 * (w.count false : ℝ) + 1 ≤ (2 * ((w.count false : ℝ) + 1)) ^ 2 := by
    nlinarith [Nat.cast_nonneg (α := ℝ) (w.count false)]
  have h := (dist_sq hw).trans (mul_le_mul_of_nonneg_left cmp (sq_nonneg _))
  apply le_of_sq_le_sq _ (by positivity)
  linear_combination (1/4) * h

end CollatzConjecture.RisePolynomial

namespace CollatzConjecture.RiseEntropy

open Real RiseShadow Finset

private theorem log_records (a q : ℕ) :
    log ((a+1:ℝ)*2^a*(2/3)^q) =
      ((a:ℝ) - (log 3/log 2-1)*q + log (a+1:ℝ)/log 2) * log 2 := by
  have h : 0 < log 2 := log_pos (by norm_num)
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_pow, log_pow, log_div (by norm_num) (by norm_num)]
  field_simp
  ring

theorem one_le_records {w : List Bool} {a q : ℕ} (hw : Valid w)
    (ha : w.count false = a) (hq : w.count true = q) :
    (1:ℝ) ≤ (a+1:ℝ)*2^a*(2/3)^q := by
  by_cases h : w = []
  · subst w
    simp at ha hq
    simp [← ha, ← hq]
  exact le_trans (by exact_mod_cast hw.positive h) (RisePolynomial.dist_bound hw ha hq.ge)

private theorem slack {a q : ℕ} (hD : (1:ℝ) ≤ (a+1:ℝ)*2^a*(2/3)^q) :
    0 ≤ (a:ℝ) - (log 3/log 2-1)*q + log (a+1:ℝ)/log 2 := by
  have h := log_nonneg hD
  rw [log_records] at h
  exact nonneg_of_mul_nonneg_left h (log_pos (by norm_num))

theorem before_split {w : List Bool} {q : ℕ} {μ : ℝ} (hμ : log 3/log 2 ≤ μ)
    (hw : Valid w) (hq : w.count true ≤ q) :
    μ*((w.count true:ℝ)-q)+(log 3/log 2-1)*q-log (w.count false+1:ℝ)/log 2 ≤
      (w.length:ℝ)-q := by
  have hr : (w.count true:ℝ) - q ≤ 0 := sub_nonpos.mpr (by exact_mod_cast hq)
  rw [← List.count_false_add_count_true, Nat.cast_add]
  linarith only [slack (one_le_records hw rfl rfl), mul_le_mul_of_nonpos_right hμ hr]

theorem log_count {a r b q : ℕ} {μ : ℝ} (hμ : 1 < μ) (h₂ : μ < 2)
    (he : log μ + (μ-1)*log (μ/(μ-1)) ≤ log 3)
    (hD : (1:ℝ) ≤ (a+1:ℝ)*2^a*(2/3)^q) :
    log ((a+1:ℝ)*2^a*(2/3)^q*((r+b).choose r : ℝ)) ≤
      r*log 3 + ((a:ℝ)+r+b-(log 3/log 2-1)*q-μ*r)*log (μ/(μ-1)) +
        (log (μ/(μ-1))/log 2)*log (a+1:ℝ) := by
  have cp : 0 < ((r+b).choose r : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
  have hB : log 2 ≤ log (μ/(μ-1)) := by
    apply log_le_log (by norm_num)
    rw [le_div_iff₀ (by linarith : 0 < μ-1)]
    linarith
  rw [log_mul (by positivity) cp.ne', log_records]
  linear_combination mul_le_mul_of_nonneg_left hB (slack hD) +
    RiseBinomial.tangent r b hμ + mul_le_mul_of_nonneg_left he (Nat.cast_nonneg r)

def words : ℕ → ℕ → Finset (List Bool)
  | 0, 0 => {[]}
  | r+1, 0 => (words r 0).image (true :: ·)
  | 0, b+1 => (words 0 b).image (false :: ·)
  | r+1, b+1 =>
    (words r (b+1)).image (true :: ·) ∪ (words (r+1) b).image (false :: ·)
termination_by r b => r + b

theorem mem_words {t : List Bool} {r b : ℕ} :
    t ∈ words r b ↔ t.count true = r ∧ t.count false = b := by
  induction t generalizing r b with
  | nil => cases r <;> cases b <;> simp [words]
  | cons e t ih => cases e <;> cases r <;> cases b <;> simp [words, ih]

theorem card_words (r b : ℕ) : (words r b).card = (r+b).choose r := by
  have inj (e : Bool) : Function.Injective (fun t : List Bool => e :: t) := by
    intro u v h
    simpa using h
  induction r generalizing b with
  | zero =>
    induction b with
    | zero => simp [words]
    | succ b ih => rw [words, card_image_of_injective _ (inj false), ih]; simp
  | succ r ih =>
    induction b with
    | zero => rw [words, card_image_of_injective _ (inj true), ih]; simp
    | succ b prev =>
      rw [words, card_union_of_disjoint (by simp [disjoint_left]),
        card_image_of_injective _ (inj true), card_image_of_injective _ (inj false),
        ih, prev, show r+1+b = r+(b+1) by omega,
        show r+1+(b+1) = r+(b+1)+1 by omega, Nat.choose_succ_succ]

def Cloud (l a r b q u : ℕ) : Prop :=
  ∃ (d : ℕ) (t : List Bool), 0 < d ∧ (d:ℝ) ≤ (a+1:ℝ)*2^a*(2/3)^q ∧
    t.count true = r ∧ t.count false = b ∧ RiseResidue.Witness l a d t u

theorem cloud {l a r b q : ℕ} {U : Finset ℕ} (hr : r ≤ l)
    (hU : ∀ u ∈ U, Cloud l a r b q u) :
    (U.card:ℝ) ≤ (a+1:ℝ)*2^a*(2/3)^q*((r+b).choose r:ℝ)*3^(l-r) := by
  classical
  let D := (a+1:ℝ)*2^a*(2/3)^q
  let I := Finset.Icc 1 ⌊D⌋₊
  let F (t : List Bool) := U.filter fun u => ∃ d ∈ I, RiseResidue.Witness l a d t u
  have sub : U ⊆ (words r b).biUnion F := by
    intro u hu
    obtain ⟨d,t,hd,hD,ht,hb,h⟩ := hU u hu
    exact mem_biUnion.mpr ⟨t,mem_words.mpr ⟨ht,hb⟩,mem_filter.mpr
      ⟨hu,d,mem_Icc.mpr ⟨hd,Nat.le_floor hD⟩,h⟩⟩
  have ca : U.card ≤ ⌊D⌋₊ * (r+b).choose r * 3^(l-r) := by
    refine ((card_le_card sub).trans card_biUnion_le).trans ?_
    refine (sum_le_card_nsmul _ _ (I.card * 3^(l-r)) ?_).trans ?_
    · intro t ht
      exact RiseResidue.card_of_mem (mem_words.mp ht).1 hr (a := a)
        (fun u hu => (mem_filter.mp hu).2)
    · rw [card_words, smul_eq_mul, show I.card = ⌊D⌋₊ by simp [I]]
      exact le_of_eq (by ring)
  calc
    _ ≤ (⌊D⌋₊:ℝ)*((r+b).choose r:ℝ)*3^(l-r) := by exact_mod_cast ca
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (Nat.floor_le (by unfold D; positivity)) (by positivity)) (by positivity)

theorem price {l a r b q : ℕ} {U : Finset ℕ} {μ E : ℝ} (hμ : 1 < μ) (h₂ : μ < 2)
    (he : log μ + (μ-1)*log (μ/(μ-1)) ≤ log 3)
    (hr : r ≤ l) (hU : ∀ u ∈ U, Cloud l a r b q u) (hne : U.Nonempty)
    (hm : l*log 3 - E ≤ log (U.card:ℝ)) :
    μ*r+(log 3/log 2-1)*q ≤ (a:ℝ)+r+b+ E/log (μ/(μ-1)) + log (a+1:ℝ)/log 2 := by
  obtain ⟨u,hu⟩ := hne
  obtain ⟨d,_,hd,hD,_⟩ := hU u hu
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hB : 0 < log (μ/(μ-1)) :=
    log_pos ((lt_div_iff₀ (by linarith : 0 < μ-1)).mpr (by linarith))
  have cp : 0 < ((r+b).choose r : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
  have hu' : 0 < (U.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr ⟨u,hu⟩
  have h := hm.trans (log_le_log hu' (cloud hr hU))
  rw [log_mul (by positivity) (by positivity), log_pow, Nat.cast_sub hr] at h
  apply le_of_mul_le_mul_right _ hB
  rw [add_mul, add_mul, add_mul, div_mul_cancel₀ _ hB.ne']
  linear_combination h + log_count (r := r) (b := b) hμ h₂ he (hd'.trans hD)

end CollatzConjecture.RiseEntropy

namespace CollatzConjecture.RiseSpacing

open RiseShadow

def Spacing (M H r P g : ℕ) (E : ℝ) : Prop :=
  ∀ u v : ℤ, 0 < u → u < 3^M →
    (|2^(H+P)*u - 3^r*v| : ℤ) ≤ (2:ℝ)^P*E → (g:ℤ) ≤ u

theorem earlier {M H r P P' g : ℕ} {E : ℝ}
    (gap : Spacing M H r P g E) (h : P' ≤ P) : Spacing M H r P' g E := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  intro u v hu hm err
  apply gap u (2^d*v) hu hm
  rw [← add_assoc H P' d, pow_add, show (2:ℤ)^(H+P') * 2^d * u - 3^r * (2^d*v)
    = 2^d * (2^(H+P')*u - 3^r*v) by ring, abs_mul, abs_of_pos (by positivity : 0 < (2:ℤ)^d),
    Int.cast_mul, Int.cast_pow, Int.cast_ofNat, pow_add (2:ℝ) P' d, mul_comm _ ((2:ℝ)^d), mul_assoc]
  exact mul_le_mul_of_nonneg_left err (by positivity)

def residual (H r P s w x : ℕ) : ℤ :=
  2^(H+P)*3^s*w - 3^r*((x:ℤ)+1)

def Cut (H r P s w x : ℕ) (E : ℝ) : Prop :=
  0 ≤ residual H r P s w x ∧
    (residual H r P s w x : ℝ) ≤ 2^P*3^s*E

theorem separate {M H r P g a b x y x' y' : ℕ} {E : ℝ} {t : List Bool}
    (gap : Spacing M H r P g E) (lt : a < b) (upper : b < 3^M)
    (p : Run x t y) (p' : Run x' t y')
    (c : Cut H r P (t.count true) a x E) (c' : Cut H r P (t.count true) b x' E) :
    a + g ≤ b := by
  obtain ⟨v, eq⟩ := (RiseCode.tail_mod p p').dvd
  rw [Nat.cast_pow, Nat.cast_ofNat] at eq
  have identity :
      (3:ℤ)^t.count true * (2^(H+P)*((b:ℤ)-a) - 3^r*v) =
        residual H r P (t.count true) b x' - residual H r P (t.count true) a x := by
    unfold residual
    linear_combination 3^r * eq
  have hz : (b:ℤ) < 3^M := by exact_mod_cast upper
  suffices (g:ℤ) ≤ (b:ℤ)-a by omega
  apply gap _ v (by omega) (by omega)
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < ↑((3:ℤ)^t.count true))
  rw [← Int.cast_mul, ← abs_of_pos (by positivity : 0 < (3:ℤ)^t.count true),
    ← abs_mul, identity, Int.cast_abs, Int.cast_sub, abs_sub_le_iff]
  have az : (0:ℝ) ≤ residual H r P (t.count true) a x := by exact_mod_cast c.1
  have bz : (0:ℝ) ≤ residual H r P (t.count true) b x' := by exact_mod_cast c'.1
  rw [abs_of_pos (by positivity : 0 < (3:ℤ)^t.count true), Int.cast_pow, Int.cast_ofNat]
  constructor <;> linarith only [az, bz, c.2, c'.2]

theorem count {M H r P g : ℕ} {E : ℝ} {t : List Bool} {U : Finset ℕ}
    (hg : 0 < g) (gap : Spacing M H r P g E)
    (hU : ∀ w ∈ U, 0 < w ∧ w < 3^M ∧
      ∃ x y : ℕ, Run x t y ∧ Cut H r P (t.count true) w x E) :
    U.card ≤ 1 + 3^M/g := by
  have strict : ∀ a ∈ U, ∀ b ∈ U, a < b → a/g < b/g := by
    intro a ha b hb lt
    obtain ⟨_, _, x, y, p, c⟩ := hU a ha
    obtain ⟨_, upper, x', y', p', c'⟩ := hU b hb
    have h := Nat.div_le_div_right (c := g) (separate gap lt upper p p' c c')
    rwa [Nat.add_div_right _ hg] at h
  rw [← Finset.card_range (1 + 3^M/g)]
  apply Finset.card_le_card_of_injOn (fun w => w/g)
  · intro w hw
    rw [Finset.mem_coe, Finset.mem_range, add_comm]
    exact Nat.lt_succ_of_le (Nat.div_le_div_right (hU w hw).2.1.le)
  · intro a ha b hb eq
    rcases lt_trichotomy a b with h | h | h
    · exact ((strict _ ha _ hb h).ne eq).elim
    · exact h
    · exact ((strict _ hb _ ha h).ne eq.symm).elim

def Before (q : ℕ) (A : ℝ) (p : List Bool) : Prop :=
  ∀ u v : List Bool, p = u ++ true :: v →
    (3:ℝ)^u.count true * 2^q ≤ 2^u.length * 3^q * A

theorem Before.take {p t : List Bool} {q : ℕ} {A : ℝ}
    (h : Before q A (p ++ t)) : Before q A p := by
  intro u v e
  exact h u (v ++ t) (by simp [e])

theorem budget {q mq X x : ℕ} {p : List Bool} {A : ℝ}
    (rise : 2^q*(mq+1) = 3^q*X) (path : Run mq p x) (cap : Before q A p) :
    (3:ℝ)^p.count true * 2^q * (x+1) ≤ 2^p.length * 3^q * X ∧
    (2:ℝ)^p.length * 3^q * X - 3^p.count true * 2^q * x ≤
      2^p.length * 3^q * (1 + A/2 * p.count true) := by
  induction path with
  | nil =>
    have eq : (2:ℝ)^q * (mq+1) = 3^q * X := by exact_mod_cast rise
    have le : (2:ℝ)^q ≤ 3^q := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    simp only [List.count_nil, List.length_nil, pow_zero, one_mul, Nat.cast_zero,
      mul_zero, add_zero, mul_one]
    exact ⟨eq.le, by linarith only [eq, le]⟩
  | @double p x _ ih =>
    obtain ⟨lo, hi⟩ := ih cap.take
    simp only [List.count_append, List.length_append, List.length_singleton,
      show [false].count true = 0 by decide, Nat.add_zero, Nat.cast_mul, Nat.cast_ofNat,
      pow_succ]
    constructor
    · have pos : (0:ℝ) ≤ 3^p.count true * 2^q := by positivity
      linarith only [lo, pos]
    · linarith only [hi]
  | @inverseOdd p x y _ edge ih =>
    obtain ⟨lo, hi⟩ := ih cap.take
    have bound := cap p [] rfl
    have eq : 2*(x:ℝ)+2 = 3*(y+1) := by exact_mod_cast edge
    have step := congrArg (((3:ℝ)^p.count true * 2^q) * ·) eq
    simp only [List.count_append, List.length_append, List.length_singleton,
      show [true].count true = 1 by decide, Nat.cast_add, Nat.cast_one, pow_succ]
    constructor
    · linarith only [lo, step]
    · linarith only [hi, step, bound]

theorem cut {H r P s q w mq x : ℕ} {p : List Bool} {A E : ℝ}
    (rise : 2^q*(mq+1) = 3^q*(2^H*w)) (path : Run mq p x)
    (len : p.length = q+P) (cnt : p.count true + s = q+r)
    (cap : Before q A p) (allow : 1 + A/2 * p.count true ≤ E) :
    Cut H r P s w x E := by
  obtain ⟨lo, hi⟩ := budget rise path cap
  have cost := hi.trans (mul_le_mul_of_nonneg_left allow (by positivity))
  have pos : (0:ℝ) ≤ 3^p.count true * 2^q := by positivity
  have bound :
      (2:ℝ)^p.length * 3^q * ↑(2^H*w : ℕ) - 3^p.count true * 2^q * (x+1) ≤
        2^p.length * 3^q * E := by linarith only [cost, pos]
  have threes : (3:ℝ)^p.count true * 3^s = 3^q * 3^r := by
    rw [← pow_add, cnt, pow_add]
  have id : (2:ℝ)^q * 3^q * (residual H r P s w x : ℝ) =
      3^s * (2^p.length * 3^q * ↑(2^H*w : ℕ) - 3^p.count true * 2^q * (x+1)) := by
    unfold residual
    push_cast
    rw [len, pow_add (2:ℝ) q P, pow_add (2:ℝ) H P]
    linear_combination 2^q * ((x:ℝ)+1) * threes
  have scale : (0:ℝ) < 2^q * 3^q := by positivity
  constructor
  · suffices (0:ℝ) ≤ (residual H r P s w x : ℝ) by exact_mod_cast this
    apply le_of_mul_le_mul_left _ scale
    rw [mul_zero, id]
    exact mul_nonneg (by positivity) (sub_nonneg.mpr lo)
  · apply le_of_mul_le_mul_left _ scale
    rw [id]
    refine (mul_le_mul_of_nonneg_left bound (by positivity : (0:ℝ) ≤ 3^s)).trans_eq ?_
    rw [len, pow_add]
    ring

theorem count_runs {M H r P g : ℕ} {A E : ℝ} {t : List Bool} {U : Finset ℕ}
    (hg : 0 < g) (gap : Spacing M H r P g E)
    (hU : ∀ w ∈ U, 0 < w ∧ w < 3^M ∧
      ∃ (q mq x y : ℕ) (p : List Bool), 2^q*(mq+1) = 3^q*(2^H*w) ∧
        Run mq p x ∧ Run x t y ∧ p.length = q+P ∧ (p ++ t).count true = q+r ∧
        Before q A (p ++ t) ∧ 1 + A/2*p.count true ≤ E) :
    U.card ≤ 1 + 3^M/g := by
  apply count (t := t) hg gap
  intro w hw
  obtain ⟨pos, lt, q, mq, x, y, p, rise, path, tail, len, cnt, cap, allow⟩ := hU w hw
  rw [List.count_append] at cnt
  exact ⟨pos, lt, x, y, tail, cut rise path len cnt cap.take allow⟩

theorem split_at {mq y : ℕ} {p t : List Bool} (run : Run mq (p ++ t) y) :
    ∃ x, Run mq p x ∧ Run x t y := by
  generalize h : p ++ t = w at run
  induction run generalizing t with
  | nil =>
    obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp h
    exact ⟨mq, .nil, .nil⟩
  | @double w x prev ih =>
    rcases List.eq_nil_or_concat t with rfl | ⟨u, b, rfl⟩
    · rw [List.append_nil] at h
      exact ⟨_, h.symm ▸ Run.double prev, .nil⟩
    rw [List.concat_eq_append, ← List.append_assoc, List.append_singleton_inj] at h
    obtain ⟨z, a, b'⟩ := ih h.1
    rw [List.concat_eq_append, h.2]
    exact ⟨z, a, .double b'⟩
  | @inverseOdd w x y prev edge ih =>
    rcases List.eq_nil_or_concat t with rfl | ⟨u, b, rfl⟩
    · rw [List.append_nil] at h
      exact ⟨_, h.symm ▸ Run.inverseOdd prev edge, .nil⟩
    rw [List.concat_eq_append, ← List.append_assoc, List.append_singleton_inj] at h
    obtain ⟨z, a, b'⟩ := ih h.1
    rw [List.concat_eq_append, h.2]
    exact ⟨z, a, .inverseOdd b' edge⟩

theorem count_stopped {M H r P g : ℕ} {A : ℝ} {t : List Bool} {U : Finset ℕ}
    (hg : 0 < g) (hA : 0 ≤ A)
    (gap : Spacing M H r P g (1 + A/2*((H:ℝ)+r)))
    (hU : ∀ w ∈ U, 0 < w ∧ w < 3^M ∧
      ∃ (q mq y : ℕ) (a : List Bool), q ≤ H ∧ 2^q*(mq+1) = 3^q*(2^H*w) ∧
        Run mq a y ∧ q+P ≤ a.length ∧ a.drop (q+P) = t ∧
        a.count true = q+r ∧ Before q A a) :
    U.card ≤ 1 + 3^M/g := by
  apply count_runs (t := t) (A := A) hg gap
  intro w hw
  obtain ⟨pos, lt, q, mq, y, a, qH, rise, run, enough, suffix, cnt, cap⟩ := hU w hw
  let p := a.take (q+P)
  have eq : p ++ t = a := by rw [← suffix]; exact List.take_append_drop _ _
  rw [← eq] at run cnt cap
  obtain ⟨x, left, right⟩ := split_at run
  refine ⟨pos, lt, q, mq, x, y, p, rise, left, right, ?_, cnt, cap, ?_⟩
  · exact (List.length_take.trans (min_eq_left enough))
  · apply add_le_add_right
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [List.count_append] at cnt
    exact_mod_cast (show p.count true ≤ H+r by omega)

end CollatzConjecture.RiseSpacing
