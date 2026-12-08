import Collatz.Ledger.MinimumScorePhaseArithmetic

/-! # Odd inverse division optimality for isolated exponent twos -/

namespace CollatzConjecture

open Function Erdos1135.Tao

/-- The coefficient in the bound for the additive discrepancy, indexed by
the previous exponent of the reference path. -/
def oddDivisionDiscrepancyLimit (last : ℕ) : ℕ := if last = 2 then 7 else 5

/-- At excess division count `q`, the alternative label differs from the
reference label multiplied by `2^q` by a bounded additive discrepancy. -/
def OddDivisionComparison (last q u v : ℕ) : Prop :=
  ∃ B : ℕ, v = 2 ^ q * u + B ∧ B + 3 ≤ oddDivisionDiscrepancyLimit last * 2 ^ q ∧
    (q = 0 → B = 0) ∧ (q = 1 → B ≠ 3)

private theorem oddDivision_discrepancy_odd {q u v B : ℕ} (hq : 0 < q) (hv : Odd v)
    (h : v = 2 ^ q * u + B) : Odd B := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
  rw [show 2 ^ (r + 1) * u = 2 * (2 ^ r * u) by rw [pow_succ]; ring] at h
  have hvmod := Nat.odd_iff.mp hv
  exact Nat.odd_iff.mpr (by omega)

/-- A legal inverse step preserves the comparison invariant. Excess zero
can be reached only from excess zero and equal exponents. -/
theorem oddDivisionComparison_step {last q u v e f x y : ℕ}
    (hlast : last = 1 ∨ last = 2) (he : e = 1 ∨ e = 2) (hiso : last = 2 → e = 1)
    (hf : 0 < f) (hv : Odd v) (href : 3 * x + 1 = 2 ^ e * u)
    (halt : 3 * y + 1 = 2 ^ f * v) (h : OddDivisionComparison last q u v) :
    ∃ r, q + f = e + r ∧ OddDivisionComparison e r x y ∧ (r = 0 → q = 0 ∧ e = f) := by
  obtain ⟨B, hvB, hcap, hzero, hno3⟩ := h
  have hle : e ≤ q + f := by
    by_contra! hlt
    have hq0 : q = 0 := by omega
    have he2 : e = 2 := by omega
    have hf1 : f = 1 := by omega
    have hvu : v = u := by simpa [hq0, hzero hq0] using hvB
    rw [he2] at href
    rw [hf1, hvu] at halt
    norm_num at href halt
    omega
  let r := q + f - e
  have hr : q + f = e + r := by dsimp [r]; omega
  have hpow (a : ℕ) : 2 ^ f * (2 ^ q * a) = 2 ^ r * (2 ^ e * a) := by
    rw [← mul_assoc, ← pow_add, ← mul_assoc, ← pow_add, show f + q = r + e by omega]
  have haff : 3 * y + 1 = 3 * (2 ^ r * x) + (2 ^ f * B + 2 ^ r) := by
    rw [halt, hvB, mul_add, hpow, ← href, mul_add, mul_one]
    ring
  have hrpow : 0 < (2 : ℕ) ^ r := by positivity
  have hxy : 2 ^ r * x ≤ y := by omega
  let C := y - 2 ^ r * x
  have hyC : y = 2 ^ r * x + C := by dsimp [C]; omega
  have hrec : 3 * C + 1 = 2 ^ f * B + 2 ^ r := by omega
  have hswitch : 2 ^ e * oddDivisionDiscrepancyLimit last + 1 ≤
      3 * oddDivisionDiscrepancyLimit e := by
    rcases hlast with (rfl | rfl) <;> rcases he with (rfl | rfl)
    · decide
    · decide
    · decide
    · have hbad := hiso rfl
      omega
  have hscale : 2 ^ f * B + 3 * 2 ^ f ≤ (2 ^ e * oddDivisionDiscrepancyLimit last) * 2 ^ r := calc
    _ = 2 ^ f * (B + 3) := by ring
    _ ≤ 2 ^ f * (oddDivisionDiscrepancyLimit last * 2 ^ q) := Nat.mul_le_mul_left _ hcap
    _ = 2 ^ f * (2 ^ q * oddDivisionDiscrepancyLimit last) := by ring
    _ = 2 ^ r * (2 ^ e * oddDivisionDiscrepancyLimit last) := hpow _
    _ = _ := by ring
  have hs : (2 ^ e * oddDivisionDiscrepancyLimit last) * 2 ^ r + 2 ^ r ≤
      3 * (oddDivisionDiscrepancyLimit e * 2 ^ r) := by
    simpa only [add_mul, one_mul, mul_assoc] using Nat.mul_le_mul_right (2 ^ r) hswitch
  have hf2 : 2 ≤ (2 : ℕ) ^ f := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hf
  have hcapC : C + 3 ≤ oddDivisionDiscrepancyLimit e * 2 ^ r := by omega
  have hzeroC (hr0 : r = 0) : q = 0 ∧ e = f ∧ C = 0 := by
    by_cases hq0 : q = 0
    · have hB0 := hzero hq0
      simp [hr0, hB0] at hrec
      exact ⟨hq0, by omega, by omega⟩
    · have hq1 : q = 1 := by omega
      have he2 : e = 2 := by omega
      have hf1 : f = 1 := by omega
      have hl1 : last = 1 := by
        rcases hlast with h1 | h2
        · exact h1
        · have hbad := hiso h2
          omega
      have hB7 : B ≤ 7 := by
        norm_num [oddDivisionDiscrepancyLimit, hl1, hq1] at hcap
        omega
      have hBodd := Nat.odd_iff.mp (oddDivision_discrepancy_odd (by omega : 0 < q) hv hvB)
      norm_num [hr0, hf1] at hrec
      have hB3 : B = 3 := by omega
      exact (hno3 hq1 hB3).elim
  have hno3C (hr1 : r = 1) : C ≠ 3 := by
    intro hC
    have hprod : 2 ^ f * B = 8 := by norm_num [hr1, hC] at hrec; omega
    have hqpos : 0 < q := by
      by_contra! hq0
      have hB0 := hzero (by omega)
      simp [hB0] at hprod
    have hBodd := Nat.odd_iff.mp (oddDivision_discrepancy_odd hqpos hv hvB)
    have hfle : f ≤ 3 := by omega
    interval_cases f <;> norm_num at hprod <;> omega
  exact ⟨r, hr, ⟨C, hyC, hcapC, fun hr0 => (hzeroC hr0).2.2, hno3C⟩,
    fun hr0 => ⟨(hzeroC hr0).1, (hzeroC hr0).2.1⟩⟩

/-- Legal odd inverse paths are listed in backward order from the terminal
label. Each step uses a positive exponent and an actual odd predecessor. -/
def OddInverseDivisionPath : ℕ → List ℕ → ℕ → Prop
  | z, [], x => x = z ∧ Odd z
  | z, e :: es, x => 0 < e ∧ Odd z ∧
      ∃ p, Odd p ∧ 3 * p + 1 = 2 ^ e * z ∧ OddInverseDivisionPath p es x

/-- A word of ones and twos with no two immediately after another two. -/
def IsolatedTwoDivisionWord : ℕ → List ℕ → Prop
  | _, [] => True
  | last, e :: es => (e = 1 ∨ e = 2) ∧ (last = 2 → e = 1) ∧ IsolatedTwoDivisionWord e es

private theorem oddInverseDivisionPath_compare_from_state
    {last q u v x y : ℕ} {as bs : List ℕ}
    (hlast : last = 1 ∨ last = 2) (hcomp : OddDivisionComparison last q u v)
    (hword : IsolatedTwoDivisionWord last as) (hlen : as.length = bs.length)
    (ha : OddInverseDivisionPath u as x) (hb : OddInverseDivisionPath v bs y) :
    ∃ r, q + bs.sum = as.sum + r ∧ (r = 0 → q = 0 ∧ as = bs ∧ x = y) := by
  induction as generalizing last q u v bs with
  | nil =>
    have hnil : bs = [] := List.length_eq_zero_iff.mp (by simpa using hlen.symm)
    subst bs
    obtain ⟨hx, _⟩ := ha
    obtain ⟨hy, _⟩ := hb
    refine ⟨q, by simp, ?_⟩
    intro hq
    obtain ⟨B, hB, _, hzero, _⟩ := hcomp
    have hvu : v = u := by simpa [hq, hzero hq] using hB
    exact ⟨hq, rfl, hx.trans (hvu.symm.trans hy.symm)⟩
  | cons e as ih =>
    cases bs with
    | nil => simp at hlen
    | cons f bs =>
      obtain ⟨he, hiso, htail⟩ := hword
      obtain ⟨_, _, x', _, hxa, ha'⟩ := ha
      obtain ⟨hf, hv, y', _, hyb, hb'⟩ := hb
      obtain ⟨r, hclock, hstep, htie⟩ := oddDivisionComparison_step
        hlast he hiso hf hv hxa hyb hcomp
      obtain ⟨p, hp, hpTie⟩ := ih he hstep htail (by simpa using hlen) ha' hb'
      refine ⟨p, ?_, ?_⟩
      · simp only [List.sum_cons]
        omega
      · intro hp0
        obtain ⟨hr0, hwords, horigin⟩ := hpTie hp0
        obtain ⟨hq0, hh⟩ := htie hr0
        exact ⟨hq0, by rw [hh, hwords], horigin⟩

/-- A legal odd path with isolated twos uniquely minimizes the division
count at its fixed inverse depth and terminal label. -/
theorem oddInverseDivisionPath_optimal_of_isolated_twos {z x y : ℕ} {as bs : List ℕ}
    (hword : IsolatedTwoDivisionWord 1 as) (hlen : as.length = bs.length)
    (ha : OddInverseDivisionPath z as x) (hb : OddInverseDivisionPath z bs y) :
    as.sum ≤ bs.sum ∧ (as.sum = bs.sum → as = bs ∧ x = y) := by
  have hbase : OddDivisionComparison 1 0 z z :=
    ⟨0, by simp, by decide, fun _ => rfl, by decide⟩
  obtain ⟨r, hr, htie⟩ := oddInverseDivisionPath_compare_from_state
    (Or.inl rfl) hbase hword hlen ha hb
  exact ⟨by omega, fun heq => (htie (by omega)).2⟩

private theorem oddInverseDivisionPath_snoc {z u v e : ℕ} {as : List ℕ}
    (ha : OddInverseDivisionPath z as u) (hv : Odd v) (he : 0 < e)
    (haff : 3 * v + 1 = 2 ^ e * u) : OddInverseDivisionPath z (as ++ [e]) v := by
  induction as generalizing z with
  | nil =>
    obtain ⟨rfl, hodd⟩ := ha
    exact ⟨he, hodd, v, hv, haff, rfl, hv⟩
  | cons f as ih =>
    obtain ⟨hf, hz, p, hp, hstep, htail⟩ := ha
    exact ⟨hf, hz, p, hp, hstep, ih htail⟩

/-- The existing Syracuse valuation word, listed backward from the actual
terminal odd label. -/
def syracuseInverseDivisionWord (k n : ℕ) (hn : Odd n) : List ℕ :=
  ((syracuseValuationPNatList k n hn).map fun e : ℕ+ => (e : ℕ)).reverse

private theorem syracuseInverseDivisionWord_succ {n : ℕ} (hn : Odd n) (k : ℕ) :
    syracuseInverseDivisionWord (k + 1) n hn =
      syracuseInverseDivisionWord k (syracuse n) (syracuse_odd n) ++ [syracuseExponent n] := by
  let e : ℕ+ := ⟨syracuseExponent n, syracuseExponent_pos_of_odd hn⟩
  change ((e :: syracuseValuationPNatList k (syracuse n) (syracuse_odd n)).map
    (fun a : ℕ+ => (a : ℕ))).reverse = _
  rw [List.map_cons, List.reverse_cons]
  rfl

private theorem syracuseInverseDivisionWord_length {n : ℕ} (hn : Odd n) (k : ℕ) :
    (syracuseInverseDivisionWord k n hn).length = k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [syracuseInverseDivisionWord_succ, List.length_append, ih, List.length_singleton]

private theorem syracuseInverseDivisionWord_sum {n : ℕ} (hn : Odd n) (k : ℕ) :
    (syracuseInverseDivisionWord k n hn).sum = taoTupleWeight (syracuseValuationPNatList k n hn) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [syracuseInverseDivisionWord_succ, List.sum_append, List.sum_singleton, ih]
    change taoTupleWeight (syracuseValuationPNatList k (syracuse n) (syracuse_odd n)) + syracuseExponent n =
      syracuseExponent n + taoTupleWeight (syracuseValuationPNatList k (syracuse n) (syracuse_odd n))
    rw [Nat.add_comm]

/-- The actual Syracuse valuation word is a legal positive inverse path. -/
theorem syracuseInverseDivisionWord_legal {n : ℕ} (hn : Odd n) (k : ℕ) :
    OddInverseDivisionPath (syracuse^[k] n) (syracuseInverseDivisionWord k n hn) n := by
  induction k generalizing n with
  | zero => exact ⟨rfl, hn⟩
  | succ k ih =>
    rw [iterate_succ_apply, syracuseInverseDivisionWord_succ]
    exact oddInverseDivisionPath_snoc (ih (syracuse_odd n)) hn
      (syracuseExponent_pos_of_odd hn) (two_pow_syracuseExponent_mul_syracuse n).symm

/-- Among actual paths to a common odd state at the same odd depth, an
isolated-two word has least total divisions. Equality fixes the start. -/
theorem syracuse_odd_divisions_optimal_of_isolated_twos {n m k : ℕ} (hn : Odd n) (hm : Odd m)
    (hword : IsolatedTwoDivisionWord 1 (syracuseInverseDivisionWord k n hn))
    (hhit : syracuse^[k] n = syracuse^[k] m) :
    taoTupleWeight (syracuseValuationPNatList k n hn) ≤
      taoTupleWeight (syracuseValuationPNatList k m hm) ∧
    (taoTupleWeight (syracuseValuationPNatList k n hn) =
      taoTupleWeight (syracuseValuationPNatList k m hm) → n = m) := by
  have hnp := syracuseInverseDivisionWord_legal hn k
  have hmp := syracuseInverseDivisionWord_legal hm k
  rw [← hhit] at hmp
  have hc := oddInverseDivisionPath_optimal_of_isolated_twos hword
    ((syracuseInverseDivisionWord_length hn k).trans (syracuseInverseDivisionWord_length hm k).symm)
    hnp hmp
  rw [syracuseInverseDivisionWord_sum hn k, syracuseInverseDivisionWord_sum hm k] at hc
  exact ⟨hc.1, fun heq => (hc.2 heq).2⟩

end CollatzConjecture
