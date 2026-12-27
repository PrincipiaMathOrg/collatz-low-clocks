import Mathlib.Tactic.Ring

set_option exponentiation.threshold 4096
set_option maxRecDepth 8192

/-!
Two strictly smaller same-ray owner payments on lower H16
(part `lean-fc63b3f60eaf`, triage classification `n-0b16f3c3b0`,
building on `n-10c5668d88`).

For `owner z = 1524834053938 + 3522410053632 * z`, uniformly in the
parameters:

* negative anchor, `w = t + 1 ≥ 1`,
  `z = 9 * 2^135 * w - 6302`, `z' = 2^138 * w - 6302`:
  `iter 164 (owner z) = iter 167 (owner z') = 3^81 * w - 7` and
  `iter 164 (9 * owner z - 1) = iter 167 (9 * owner z' - 1)
    = 3^82 * w - 10`, with `z' < z`;
* positive anchor, every `w`,
  `z = 1669 + 2^118 * w`, `z' = 1669 + 3 * 2^116 * w`:
  `iter 147 (owner z) = iter 145 (owner z') = 1 + 3^67 * w` and
  `iter 147 (9 * owner z - 1) = iter 145 (9 * owner z' - 1)
    = 2 + 3^68 * w`, with `z' < z` for `w ≥ 1`.

The exceptional third-sibling phase is included:
`w = 11389330 + 3^15 * t` gives `z % 3^17 = 76024744`.

Explicit remaining inputs, not proved here: exact old stock
`2^65 * owner z` at actual buyers (Foot/Floor/Raised geometry),
`Paid` at the original rank from these contacts, the optional
`w = 0` donor pin, and transport to `¬ Mark` via
`Lower16NodeShape.selected`.  Those enter only through the explicit
hypotheses of `q_of_contacts` / `not_mark_of_paid`.  This arithmetic
core alone pays no buyer and discharges neither callback.
-/

namespace Lower16OwnerSameRay

def T (x : Nat) : Nat := if x % 2 = 0 then x / 2 else (3 * x + 1) / 2

def iter : Nat → Nat → Nat
  | 0, x => x
  | n + 1, x => iter n (T x)

def oddCount : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, x => (if x % 2 = 1 then 1 else 0) + oddCount n (T x)

theorem iter_succ' (k x : Nat) : iter (k + 1) x = T (iter k x) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => exact ih (T x)

theorem oddCount_succ' (k x : Nat) :
    oddCount (k + 1) x
      = oddCount k x + (if iter k x % 2 = 1 then 1 else 0) := by
  induction k generalizing x with
  | zero =>
      by_cases h : x % 2 = 1 <;> simp [oddCount, iter, h]
  | succ k ih =>
      have h := ih (T x)
      show (if x % 2 = 1 then 1 else 0) + oddCount (k + 1) (T x)
          = ((if x % 2 = 1 then 1 else 0) + oddCount k (T x))
            + (if iter k (T x) % 2 = 1 then 1 else 0)
      rw [h]
      omega

theorem T_add_even (y t : Nat) :
    T (y + 2 * t) = T y + (if y % 2 = 1 then 3 * t else t) := by
  unfold T
  by_cases hy : y % 2 = 0
  · have h1 : (y + 2 * t) % 2 = 0 := by omega
    have h2 : ¬ y % 2 = 1 := by omega
    simp [h1, hy]
    omega
  · have h1 : ¬ (y + 2 * t) % 2 = 0 := by omega
    have h2 : y % 2 = 1 := by omega
    simp [h2]
    omega

/-- Exact dyadic transport of a high part through `k ≤ N` steps. -/
theorem transport (k N a u : Nat) (hk : k ≤ N) :
    iter k (a + 2 ^ N * u)
      = iter k a + 3 ^ oddCount k a * 2 ^ (N - k) * u := by
  induction k with
  | zero =>
      simp [iter, oddCount]
  | succ k ih =>
      have hkN : k < N := hk
      have ih' := ih (by omega)
      rw [iter_succ', iter_succ', ih', oddCount_succ']
      have hterm : 3 ^ oddCount k a * 2 ^ (N - k) * u
          = 2 * (3 ^ oddCount k a * 2 ^ (N - (k + 1)) * u) := by
        have hpow : 2 ^ (N - k) = 2 * 2 ^ (N - (k + 1)) := by
          have e : N - k = (N - (k + 1)) + 1 := by omega
          rw [e]
          exact (Nat.pow_succ 2 (N - (k + 1))).trans (Nat.mul_comm _ _)
        rw [hpow]
        simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      rw [hterm, T_add_even]
      by_cases hy : iter k a % 2 = 1
      · have h3 : 3 ^ (oddCount k a + 1) * 2 ^ (N - (k + 1)) * u
            = 3 * (3 ^ oddCount k a * 2 ^ (N - (k + 1)) * u) := by
          rw [Nat.pow_succ]
          simp [Nat.mul_left_comm, Nat.mul_comm]
        simp [hy, h3]
      · have hy0 : ¬ iter k a % 2 = 1 := hy
        simp [hy0]

/-- The owner-1156 ray from `n-10c5668d88`. -/
def owner (z : Nat) : Nat := 1524834053938 + 3522410053632 * z

/-- Negative-anchor buyer parameter, `w = t + 1 ≥ 1`. -/
def zNeg (t : Nat) : Nat := 9 * 2 ^ 135 * (t + 1) - 6302

/-- Negative-anchor helper parameter, `w = t + 1 ≥ 1`. -/
def zNegHelper (t : Nat) : Nat := 2 ^ 138 * (t + 1) - 6302

/-- Positive-anchor buyer parameter. -/
def zPos (w : Nat) : Nat := 1669 + 2 ^ 118 * w

/-- Positive-anchor helper parameter. -/
def zPosHelper (w : Nat) : Nat := 1669 + 3 * 2 ^ 116 * w

theorem owner_parent (z : Nat) :
    owner z = 82 + 288 * (5294562687 + 12230590464 * z) := by
  unfold owner
  ring

theorem owner_mod2304 (z : Nat) : owner z % 2304 = 2098 := by
  rw [owner_parent]
  omega

theorem owner_mod9 (z : Nat) : owner z % 9 = 1 := by
  unfold owner
  omega

theorem owner_pos (z : Nat) : 0 < owner z := by
  unfold owner
  omega

theorem owner_strict_mono {z z' : Nat} (h : z' < z) :
    owner z' < owner z := by
  unfold owner
  omega

theorem stock_strict {z z' : Nat} (h : z' < z) :
    2 ^ 65 * owner z' < 2 ^ 65 * owner z :=
  Nat.mul_lt_mul_of_pos_left (owner_strict_mono h) (by decide)

theorem zNegHelper_lt (t : Nat) : zNegHelper t < zNeg t := by
  unfold zNegHelper zNeg
  have h1 : 6302 ≤ 2 ^ 138 * (t + 1) := by
    calc 6302 ≤ 2 ^ 138 := by decide
    _ ≤ 2 ^ 138 * (t + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have h2 : 2 ^ 138 * (t + 1) < 9 * 2 ^ 135 * (t + 1) := by
    have e : 9 * 2 ^ 135 * (t + 1) = 2 ^ 138 * (t + 1) + 2 ^ 135 * (t + 1) := by
      ring
    rw [e]
    have : 0 < 2 ^ 135 * (t + 1) :=
      Nat.mul_pos (by decide) (by omega)
    omega
  omega

theorem zPosHelper_lt {w : Nat} (hw : 1 ≤ w) :
    zPosHelper w < zPos w := by
  unfold zPosHelper zPos
  have h : 3 * 2 ^ 116 * w < 2 ^ 118 * w := by
    have e : 2 ^ 118 * w = 3 * 2 ^ 116 * w + 2 ^ 116 * w := by ring
    rw [e]
    have : 0 < 2 ^ 116 * w := Nat.mul_pos (by decide) hw
    omega
  omega

theorem sub_add_mul (a c t : Nat) (h : c ≤ a) :
    a * (t + 1) - c = (a - c) + a * t := by
  rw [Nat.mul_succ]
  omega

theorem owner_zNeg (t : Nat) :
    owner (zNeg t)
      = owner (9 * 2 ^ 135 - 6302) + 2 ^ 164 * (59049 * t) := by
  have hz : zNeg t = (9 * 2 ^ 135 - 6302) + 9 * 2 ^ 135 * t := by
    unfold zNeg
    exact sub_add_mul _ _ _ (by decide)
  have hslope : 3522410053632 * (9 * 2 ^ 135) = 2 ^ 164 * 59049 := by
    decide
  have hterm : 3522410053632 * (9 * 2 ^ 135 * t)
      = 2 ^ 164 * (59049 * t) := by
    calc 3522410053632 * (9 * 2 ^ 135 * t)
        = (3522410053632 * (9 * 2 ^ 135)) * t := by ring
    _ = 2 ^ 164 * (59049 * t) := by rw [hslope]; ring
  unfold owner
  rw [hz, Nat.mul_add, hterm]
  ring

theorem owner_zNegHelper (t : Nat) :
    owner (zNegHelper t)
      = owner (2 ^ 138 - 6302) + 2 ^ 167 * (6561 * t) := by
  have hz : zNegHelper t = (2 ^ 138 - 6302) + 2 ^ 138 * t := by
    unfold zNegHelper
    exact sub_add_mul _ _ _ (by decide)
  have hslope : 3522410053632 * 2 ^ 138 = 2 ^ 167 * 6561 := by
    decide
  have hterm : 3522410053632 * (2 ^ 138 * t)
      = 2 ^ 167 * (6561 * t) := by
    calc 3522410053632 * (2 ^ 138 * t)
        = (3522410053632 * 2 ^ 138) * t := by ring
    _ = 2 ^ 167 * (6561 * t) := by rw [hslope]; ring
  unfold owner
  rw [hz, Nat.mul_add, hterm]
  ring

theorem nine_owner_zNeg (t : Nat) :
    9 * owner (zNeg t) - 1
      = (9 * owner (9 * 2 ^ 135 - 6302) - 1)
        + 2 ^ 164 * (531441 * t) := by
  rw [owner_zNeg]
  have h1 : 1 ≤ owner (9 * 2 ^ 135 - 6302) := owner_pos _
  have h2 : 2 ^ 164 * (531441 * t) = 9 * (2 ^ 164 * (59049 * t)) := by
    ring
  rw [h2]
  generalize 2 ^ 164 * (59049 * t) = X
  omega

theorem nine_owner_zNegHelper (t : Nat) :
    9 * owner (zNegHelper t) - 1
      = (9 * owner (2 ^ 138 - 6302) - 1)
        + 2 ^ 167 * (59049 * t) := by
  rw [owner_zNegHelper]
  have h1 : 1 ≤ owner (2 ^ 138 - 6302) := owner_pos _
  have h2 : 2 ^ 167 * (59049 * t) = 9 * (2 ^ 167 * (6561 * t)) := by
    ring
  rw [h2]
  generalize 2 ^ 167 * (6561 * t) = X
  omega

theorem owner_zPos (w : Nat) :
    owner (zPos w) = owner 1669 + 2 ^ 147 * (6561 * w) := by
  have hslope : 3522410053632 * 2 ^ 118 = 2 ^ 147 * 6561 := by
    decide
  have hterm : 3522410053632 * (2 ^ 118 * w)
      = 2 ^ 147 * (6561 * w) := by
    calc 3522410053632 * (2 ^ 118 * w)
        = (3522410053632 * 2 ^ 118) * w := by ring
    _ = 2 ^ 147 * (6561 * w) := by rw [hslope]; ring
  unfold owner zPos
  rw [Nat.mul_add, hterm]
  ring

theorem owner_zPosHelper (w : Nat) :
    owner (zPosHelper w) = owner 1669 + 2 ^ 145 * (19683 * w) := by
  have hslope : 3522410053632 * (3 * 2 ^ 116) = 2 ^ 145 * 19683 := by
    decide
  have hterm : 3522410053632 * (3 * 2 ^ 116 * w)
      = 2 ^ 145 * (19683 * w) := by
    calc 3522410053632 * (3 * 2 ^ 116 * w)
        = (3522410053632 * (3 * 2 ^ 116)) * w := by ring
    _ = 2 ^ 145 * (19683 * w) := by rw [hslope]; ring
  unfold owner zPosHelper
  rw [Nat.mul_add, hterm]
  ring

theorem nine_owner_zPos (w : Nat) :
    9 * owner (zPos w) - 1
      = (9 * owner 1669 - 1) + 2 ^ 147 * (59049 * w) := by
  rw [owner_zPos]
  have h1 : 1 ≤ owner 1669 := owner_pos _
  have h2 : 2 ^ 147 * (59049 * w) = 9 * (2 ^ 147 * (6561 * w)) := by
    ring
  rw [h2]
  generalize 2 ^ 147 * (6561 * w) = X
  omega

theorem nine_owner_zPosHelper (w : Nat) :
    9 * owner (zPosHelper w) - 1
      = (9 * owner 1669 - 1) + 2 ^ 145 * (177147 * w) := by
  rw [owner_zPosHelper]
  have h1 : 1 ≤ owner 1669 := owner_pos _
  have h2 : 2 ^ 145 * (177147 * w) = 9 * (2 ^ 145 * (19683 * w)) := by
    ring
  rw [h2]
  generalize 2 ^ 145 * (19683 * w) = X
  omega

/-- Base cases at the negative anchor (`w = 1`), exact replay. -/
theorem base_neg_lower : iter 164 (owner (9 * 2 ^ 135 - 6302)) = 3 ^ 81 - 7 := by
  decide +kernel

theorem base_neg_lower_odd :
    oddCount 164 (owner (9 * 2 ^ 135 - 6302)) = 71 := by
  decide +kernel

theorem base_neg_helper_lower :
    iter 167 (owner (2 ^ 138 - 6302)) = 3 ^ 81 - 7 := by
  decide +kernel

theorem base_neg_helper_lower_odd :
    oddCount 167 (owner (2 ^ 138 - 6302)) = 73 := by
  decide +kernel

theorem base_neg_upper :
    iter 164 (9 * owner (9 * 2 ^ 135 - 6302) - 1) = 3 ^ 82 - 10 := by
  decide +kernel

theorem base_neg_upper_odd :
    oddCount 164 (9 * owner (9 * 2 ^ 135 - 6302) - 1) = 70 := by
  decide +kernel

theorem base_neg_helper_upper :
    iter 167 (9 * owner (2 ^ 138 - 6302) - 1) = 3 ^ 82 - 10 := by
  decide +kernel

theorem base_neg_helper_upper_odd :
    oddCount 167 (9 * owner (2 ^ 138 - 6302) - 1) = 72 := by
  decide +kernel

/-- Base cases at the positive anchor (`w = 0`), exact replay. -/
theorem base_pos_lower : iter 147 (owner 1669) = 1 := by
  decide +kernel

theorem base_pos_lower_odd : oddCount 147 (owner 1669) = 59 := by
  decide +kernel

theorem base_pos_helper_lower : iter 145 (owner 1669) = 1 := by
  decide +kernel

theorem base_pos_helper_lower_odd : oddCount 145 (owner 1669) = 58 := by
  decide +kernel

theorem base_pos_upper : iter 147 (9 * owner 1669 - 1) = 2 := by
  decide +kernel

theorem base_pos_upper_odd : oddCount 147 (9 * owner 1669 - 1) = 58 := by
  decide +kernel

theorem base_pos_helper_upper : iter 145 (9 * owner 1669 - 1) = 2 := by
  decide +kernel

theorem base_pos_helper_upper_odd :
    oddCount 145 (9 * owner 1669 - 1) = 57 := by
  decide +kernel

theorem neg_lower (t : Nat) :
    iter 164 (owner (zNeg t)) = 3 ^ 81 * (t + 1) - 7 := by
  rw [owner_zNeg, transport 164 164 _ _ (le_refl 164),
    base_neg_lower, base_neg_lower_odd]
  have hprod : 3 ^ 71 * 2 ^ (164 - 164) * (59049 * t) = 3 ^ 81 * t := by
    ring
  rw [hprod, Nat.mul_succ]
  have h7 : 7 ≤ 3 ^ 81 := by decide
  omega

theorem neg_helper_lower (t : Nat) :
    iter 167 (owner (zNegHelper t)) = 3 ^ 81 * (t + 1) - 7 := by
  rw [owner_zNegHelper, transport 167 167 _ _ (le_refl 167),
    base_neg_helper_lower, base_neg_helper_lower_odd]
  have hprod : 3 ^ 73 * 2 ^ (167 - 167) * (6561 * t) = 3 ^ 81 * t := by
    ring
  rw [hprod, Nat.mul_succ]
  have h7 : 7 ≤ 3 ^ 81 := by decide
  omega

theorem neg_upper (t : Nat) :
    iter 164 (9 * owner (zNeg t) - 1) = 3 ^ 82 * (t + 1) - 10 := by
  rw [nine_owner_zNeg, transport 164 164 _ _ (le_refl 164),
    base_neg_upper, base_neg_upper_odd]
  have hprod : 3 ^ 70 * 2 ^ (164 - 164) * (531441 * t) = 3 ^ 82 * t := by
    ring
  rw [hprod, Nat.mul_succ]
  have h10 : 10 ≤ 3 ^ 82 := by decide
  omega

theorem neg_helper_upper (t : Nat) :
    iter 167 (9 * owner (zNegHelper t) - 1) = 3 ^ 82 * (t + 1) - 10 := by
  rw [nine_owner_zNegHelper, transport 167 167 _ _ (le_refl 167),
    base_neg_helper_upper, base_neg_helper_upper_odd]
  have hprod : 3 ^ 72 * 2 ^ (167 - 167) * (59049 * t) = 3 ^ 82 * t := by
    ring
  rw [hprod, Nat.mul_succ]
  have h10 : 10 ≤ 3 ^ 82 := by decide
  omega

theorem pos_lower (w : Nat) :
    iter 147 (owner (zPos w)) = 1 + 3 ^ 67 * w := by
  rw [owner_zPos, transport 147 147 _ _ (le_refl 147),
    base_pos_lower, base_pos_lower_odd]
  have hprod : 3 ^ 59 * 2 ^ (147 - 147) * (6561 * w) = 3 ^ 67 * w := by
    ring
  rw [hprod]

theorem pos_helper_lower (w : Nat) :
    iter 145 (owner (zPosHelper w)) = 1 + 3 ^ 67 * w := by
  rw [owner_zPosHelper, transport 145 145 _ _ (le_refl 145),
    base_pos_helper_lower, base_pos_helper_lower_odd]
  have hprod : 3 ^ 58 * 2 ^ (145 - 145) * (19683 * w) = 3 ^ 67 * w := by
    ring
  rw [hprod]

theorem pos_upper (w : Nat) :
    iter 147 (9 * owner (zPos w) - 1) = 2 + 3 ^ 68 * w := by
  rw [nine_owner_zPos, transport 147 147 _ _ (le_refl 147),
    base_pos_upper, base_pos_upper_odd]
  have hprod : 3 ^ 58 * 2 ^ (147 - 147) * (59049 * w) = 3 ^ 68 * w := by
    ring
  rw [hprod]

theorem pos_helper_upper (w : Nat) :
    iter 145 (9 * owner (zPosHelper w) - 1) = 2 + 3 ^ 68 * w := by
  rw [nine_owner_zPosHelper, transport 145 145 _ _ (le_refl 145),
    base_pos_helper_upper, base_pos_helper_upper_odd]
  have hprod : 3 ^ 57 * 2 ^ (145 - 145) * (177147 * w) = 3 ^ 68 * w := by
    ring
  rw [hprod]

/-- The two contacts, negative anchor: buyer clock 164, helper 167. -/
theorem neg_contacts (t : Nat) :
    iter 164 (owner (zNeg t)) = iter 167 (owner (zNegHelper t))
      ∧ iter 164 (9 * owner (zNeg t) - 1)
        = iter 167 (9 * owner (zNegHelper t) - 1)
      ∧ zNegHelper t < zNeg t
      ∧ 2 ^ 65 * owner (zNegHelper t) < 2 ^ 65 * owner (zNeg t) :=
  ⟨by rw [neg_lower, neg_helper_lower],
   by rw [neg_upper, neg_helper_upper],
   zNegHelper_lt t,
   stock_strict (zNegHelper_lt t)⟩

/-- The two contacts, positive anchor: buyer clock 147, helper 145.
    Holds also at `w = 0` (both arms reach `1` / `2`); strictness
    of the helper needs `w ≥ 1`. -/
theorem pos_contacts (w : Nat) :
    iter 147 (owner (zPos w)) = iter 145 (owner (zPosHelper w))
      ∧ iter 147 (9 * owner (zPos w) - 1)
        = iter 145 (9 * owner (zPosHelper w) - 1) :=
  ⟨by rw [pos_lower, pos_helper_lower],
   by rw [pos_upper, pos_helper_upper]⟩

theorem pos_contacts_strict {w : Nat} (hw : 1 ≤ w) :
    zPosHelper w < zPos w
      ∧ 2 ^ 65 * owner (zPosHelper w) < 2 ^ 65 * owner (zPos w) :=
  ⟨zPosHelper_lt hw, stock_strict (zPosHelper_lt hw)⟩

/-- Exceptional third-sibling phase: `w = 11389330 + 3^15 * t`
    (so the `zNeg` parameter is `11389329 + 14348907 * t`) lies in
    `z ≡ 76024744 (mod 3^17)`. -/
theorem exceptional_phase (t : Nat) :
    zNeg (11389329 + 14348907 * t) % 3 ^ 17 = 76024744 := by
  have heq : zNeg (11389329 + 14348907 * t)
      = 76024744 + 3 ^ 17
        * (34572339605071484885217841934621930604478 + 2 ^ 135 * t) := by
    unfold zNeg
    ring_nf
    omega
  rw [heq]
  omega

/-- `Q`-equivalence consumer: under a `T`-invariant predicate, the
    two contacts identify `Q` at the buyer with `Q` at the helper. -/
theorem q_of_contacts {P : Nat → Prop}
    (hP : ∀ x, P (T x) ↔ P x)
    {a a' b b' : Nat} {m n : Nat}
    (hlow : iter m a = iter n a')
    (hup : iter m b = iter n b') :
    (P a ↔ P b) ↔ (P a' ↔ P b') := by
  have hiter : ∀ k x, P (iter k x) ↔ P x := by
    intro k
    induction k with
    | zero => intro x; exact Iff.rfl
    | succ k ih =>
        intro x
        show P (iter k (T x)) ↔ P x
        exact (ih (T x)).trans (hP x)
  have ha : P a ↔ P a' := (hiter m a).symm.trans (by rw [hlow]; exact hiter n a')
  have hb : P b ↔ P b' := (hiter m b).symm.trans (by rw [hup]; exact hiter n b')
  constructor
  · intro h
    exact ha.symm.trans (h.trans hb)
  · intro h
    exact ha.trans (h.trans hb.symm)

/-- Mark-exclusion consumer interface: a proved `Paid` at the owner
    contradicts the owner's `¬ Paid` field under a mark.  The
    `Paid` proof and the mark-to-owner transport are explicit
    inputs, not proved here. -/
theorem not_mark_of_paid {Paid Mark : Prop}
    (hpaid : Paid) (hmark : Mark → ¬ Paid) : ¬ Mark :=
  fun hm => hmark hm hpaid

#print axioms neg_contacts
#print axioms pos_contacts
#print axioms exceptional_phase
#print axioms q_of_contacts

end Lower16OwnerSameRay
