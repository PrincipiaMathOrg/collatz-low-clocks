import Collatz.Community.Ledger.PureParitySuffixBounds

namespace CollatzConjecture.PureParityPrefixWindow
open PureParitySuffixBounds

def lowerIntercept (length odds : ℕ) : ℤ := 2^length - 2^odds
def upperIntercept (length odds : ℕ) : ℤ := 3^odds * (2^(length-odds)-1)

theorem oddsAppend (pre suf : List Bool) : oddCount (pre ++ suf) = oddCount pre + oddCount suf := by
  induction pre with
  | nil => simp [oddCount]
  | cons bit pre ih =>
    cases bit <;> simp only [List.cons_append,oddCount,ih] <;> omega

theorem interceptAppend (pre suf : List Bool) :
    intercept (pre ++ suf) = 3^oddCount suf * intercept pre + 2^pre.length * intercept suf := by
  induction pre with
  | nil => simp [intercept]
  | cons bit pre ih =>
    cases bit
    · simp only [List.cons_append,intercept,List.length_cons]
      rw [oddsAppend,ih,pow_add,pow_succ]
      ring
    · simp only [List.cons_append,intercept,List.length_cons]
      rw [ih,pow_succ]
      ring

def window (depth length op od : ℕ) (jp jd : ℤ) : Prop :=
    (2:ℤ)^depth * (lowerIntercept length op - upperIntercept length od) ≤
      (3:ℤ)^od * jd - (3:ℤ)^op * jp ∧
    (3:ℤ)^od * jd - (3:ℤ)^op * jp ≤
      (2:ℤ)^depth * (upperIntercept length op - lowerIntercept length od)

instance (depth length op od : ℕ) (jp jd : ℤ) : Decidable (window depth length op od jp jd) := by
  unfold window; infer_instance

theorem windowNecessary (pp dp ps ds : List Bool) (preLen : pp.length = dp.length)
    (suffix : ps.length = ds.length) (contact : intercept (pp ++ ps) = intercept (dp ++ ds)) :
    window pp.length ps.length (oddCount ps) (oddCount ds) (intercept pp : ℤ) (intercept dp : ℤ) := by
  have eq : (3:ℤ)^oddCount ps * (intercept pp:ℤ) + (2:ℤ)^pp.length * (intercept ps:ℤ) =
      (3:ℤ)^oddCount ds * (intercept dp:ℤ) + (2:ℤ)^dp.length * (intercept ds:ℤ) := by
    simp only [interceptAppend] at contact
    exact_mod_cast contact
  rw [←preLen] at eq
  have delta : (2:ℤ)^pp.length * ((intercept ps:ℤ) - (intercept ds:ℤ)) =
      (3:ℤ)^oddCount ds * (intercept dp:ℤ) - (3:ℤ)^oddCount ps * (intercept pp:ℤ) := by
    rw [mul_sub]
    omega
  obtain ⟨low,high⟩ := differenceBounds ps ds
  rw [←suffix] at low high
  push_cast at low high
  have lo : lowerIntercept ps.length (oddCount ps) - upperIntercept ps.length (oddCount ds) ≤
      (intercept ps:ℤ) - (intercept ds:ℤ) := by
    unfold lowerIntercept upperIntercept
    exact low
  have hi : (intercept ps:ℤ) - (intercept ds:ℤ) ≤
      upperIntercept ps.length (oddCount ps) - lowerIntercept ps.length (oddCount ds) := by
    unfold lowerIntercept upperIntercept
    omega
  unfold window
  rw [←delta]
  exact ⟨mul_le_mul_of_nonneg_left lo (by positivity),mul_le_mul_of_nonneg_left hi (by positivity)⟩

/-- Is any suffix odd count compatible with the signed intercept window? -/
def possible (depth length gap op od : ℕ) (jp jd : ℤ) : Bool :=
  (List.range (length+1)).any fun q =>
    let qd := op + q + gap - od
    decide (od + qd = op + q + gap ∧ qd ≤ length ∧ window depth length q qd jp jd)

theorem possibleNecessary (pp dp ps ds : List Bool) (gap : ℕ)
    (preLen : pp.length = dp.length) (suffix : ps.length = ds.length)
    (slope : oddCount (dp ++ ds) = oddCount (pp ++ ps) + gap)
    (contact : intercept (pp ++ ps) = intercept (dp ++ ds)) :
    possible pp.length ps.length gap (oddCount pp) (oddCount dp) (intercept pp : ℤ) (intercept dp : ℤ) = true := by
  simp only [oddsAppend] at slope
  have qd : oddCount pp + oddCount ps + gap - oddCount dp = oddCount ds := by omega
  unfold possible
  apply List.any_eq_true.mpr
  refine ⟨oddCount ps,List.mem_range.mpr (Nat.lt_succ_of_le (oddCount_le ps)),?_⟩
  dsimp only
  rw [qd, decide_eq_true_eq]
  exact ⟨slope, by simpa only [suffix] using oddCount_le ds,
    windowNecessary pp dp ps ds preLen suffix contact⟩

#print axioms interceptAppend
#print axioms windowNecessary
#print axioms possibleNecessary
end CollatzConjecture.PureParityPrefixWindow
