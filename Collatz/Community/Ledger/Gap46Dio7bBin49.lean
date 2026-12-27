import Mathlib

/-!
# Gap46 DIO7b bin49: abstract representability / certificate hypothesis

Abstract form of the bin49 DIO7b statement in lean-1f434c45c14b
(from the bin49 DIO7b note on think-9b4eaabc6bba).  The C++
enumeration, the decoder identifications, and any `x < 2^49`
conclusion are explicit hypotheses / certificate data here and are
NOT claimed in Lean.  What is proved is the deterministic
accounting those inputs feed:

* B7 exponents nondecreasing makes the `(2/3)^exponent` weights
  nonincreasing;
* a representable excess decomposed as `FULL + P543 + P210`, with
  `FULL ≤ 45`, the P5/P4/P3 tail solved exactly, and the
  P2/P1/P0 part in an interval, lies in the corresponding explicit
  interval (prune form included);
* the `1e-12` FULL tolerance accounting;
* the theta7 `Omin19(49) = 111` term bound;
* the bin49 enumeration counts as certificate data, with
  survive/fallback `= 0` and the prune-count comparison.
-/

namespace Gap46Dio7bBin49

/-- B7 exponents nondecreasing: later exponents are at least earlier
ones, so the `(2/3)^exponent` weights are nonincreasing. -/
theorem weight_antitone_of_exponent_mono {b : ℕ → ℕ} (hb : Monotone b)
    {m n : ℕ} (hmn : m ≤ n) :
    (2 / 3 : ℝ) ^ (b n) ≤ (2 / 3 : ℝ) ^ (b m) :=
  pow_le_pow_of_le_one (by norm_num) (by norm_num) (hb hmn)

/-- A future term is dominated by the term at the `Omin` exponent
when the actual exponent is at least `Omin`. -/
theorem term_le_of_omin_le {i o omin : ℕ} (h : omin ≤ o) :
    (2 : ℝ) ^ (i - 1) * (2 / 3 : ℝ) ^ o
      ≤ (2 : ℝ) ^ (i - 1) * (2 / 3 : ℝ) ^ omin :=
  mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) h) (by positivity)

/-- Theta7 data point: `Omin19(49) = 111`, carried as explicit data. -/
def omin19_49 : ℕ := 111

theorem omin19_49_eq : omin19_49 = 111 := rfl

/-- At exponent at least `Omin19(49) = 111`, the `i = 19` theta term
is below the `1e-12` margin. -/
theorem theta19_term_le_margin {o : ℕ} (ho : omin19_49 ≤ o) :
    (2 : ℝ) ^ 18 * (2 / 3 : ℝ) ^ o ≤ 1 / 10 ^ 12 := by
  have h1 : (2 / 3 : ℝ) ^ o ≤ (2 / 3 : ℝ) ^ 111 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) ho
  have h2 : (2 : ℝ) ^ 18 * (2 / 3 : ℝ) ^ 111 ≤ 1 / 10 ^ 12 := by
    norm_num
  calc (2 : ℝ) ^ 18 * (2 / 3 : ℝ) ^ o
      ≤ (2 : ℝ) ^ 18 * (2 / 3 : ℝ) ^ 111 :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ ≤ 1 / 10 ^ 12 := h2

/-- Representability accounting.  Hypotheses are exactly the paper
inputs: decomposition into the FULL part, the exactly-solved
P5/P4/P3 tail, and the P2/P1/P0 interval part; `FULL ≤ 45`; the
tail equals its exact value; the interval part lies in `[lo, hi]`.
Conclusion: the excess lies in the explicit shifted interval. -/
theorem representable_mem_interval {e full tail exact lo hi : ℝ}
    (hfull : full ≤ 45)
    (htail : tail = exact)
    (hlo : lo ≤ e - full - tail)
    (hhi : e - full - tail ≤ hi) :
    lo + exact ≤ e - full ∧ e ≤ 45 + exact + hi := by
  constructor <;> linarith

/-- Prune form: an excess above `45 + exact + hi` cannot satisfy the
representability hypotheses. -/
theorem prune_of_gt {e full tail exact hi : ℝ}
    (hfull : full ≤ 45)
    (htail : tail = exact)
    (hhi : e - full - tail ≤ hi)
    (hgt : 45 + exact + hi < e) : False := by
  have : e ≤ 45 + exact + hi := by linarith
  exact not_lt_of_ge this hgt

/-- FULL tolerance accounting: an approximation within `1e-12` of a
FULL value at most 45 is at most `45 + 1e-12`. -/
theorem approx_le_of_full_le {approx full : ℝ}
    (hfull : full ≤ 45) (htol : |approx - full| ≤ 1 / 10 ^ 12) :
    approx ≤ 45 + 1 / 10 ^ 12 := by
  have h := abs_le.mp htol
  linarith [h.2]

/-- Bin49 enumeration counts from the part statement, carried as an
explicit certificate hypothesis.  This structure asserts the counts
as data; it does not formalize the enumeration, and no `x < 2^49`
conclusion is drawn from it here without the paper identifications.
Fields: nodes, leaves, dio-pruned numerator/denominator,
survive, fallback, selftest total/failures. -/
structure Bin49Certificate where
  nodes : ℕ
  leaves : ℕ
  dioPruned : ℕ
  dioTotal : ℕ
  survive : ℕ
  fallback : ℕ
  selftestTotal : ℕ
  selftestFail : ℕ
  nodes_eq : nodes = 177863199
  leaves_eq : leaves = 1141122
  dioPruned_eq : dioPruned = 64252802
  dioTotal_eq : dioTotal = 64271958
  survive_eq : survive = 0
  fallback_eq : fallback = 0
  selftestTotal_eq : selftestTotal = 60027
  selftestFail_eq : selftestFail = 0

theorem Bin49Certificate.no_survive_fallback (c : Bin49Certificate) :
    c.survive = 0 ∧ c.fallback = 0 :=
  ⟨c.survive_eq, c.fallback_eq⟩

theorem Bin49Certificate.dio_pruned_le_total (c : Bin49Certificate) :
    c.dioPruned ≤ c.dioTotal := by
  rw [c.dioPruned_eq, c.dioTotal_eq]
  decide

theorem Bin49Certificate.dio_gap (c : Bin49Certificate) :
    c.dioTotal - c.dioPruned = 19156 := by
  rw [c.dioPruned_eq, c.dioTotal_eq]

theorem Bin49Certificate.selftest_clean (c : Bin49Certificate) :
    c.selftestFail = 0 :=
  c.selftestFail_eq

end Gap46Dio7bBin49
