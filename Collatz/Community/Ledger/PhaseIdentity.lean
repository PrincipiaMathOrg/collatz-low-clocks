import Mathlib

/-!
Phase identity + |g| stay1 congruence (lean-7c29ef73b413, source
n-e7035ee591).  Self-contained.  The stay1 |g| mod32 table itself
landed externally in ClassZeroMod32 (lean-dc8d83cdd22d, done by
uimspeedrun) and is NOT re-proved here; this file adds only the
ModEq form (1) and the abstract phase identity (2).

(1) stay1 producing class e = 11*(3^|g|-1) mod 16, |g| mod4 table
0,1,2,3 -> 0,6,8,14 (not g mod4, not inverse-power form).
(2) Abstract phase identity: landing share into the boundary cell is
0 on non-omin-step T, and a common up-probability factor cancels in
the landing producing rate, leaving the pool producing share
conditioned on the e=1 mod4 subclass.  Abstract finite-sum form with
explicit hypotheses; census values are inputs, not asserted.
-/

namespace PhaseIdentity

open Finset

/-- (1) stay1 congruence in ModEq form: 16 | 3e+1-3^|g| iff
e = 11*(3^|g|-1) mod 16 (11 is the inverse of 3 mod 16).  The
equivalent |g| mod4 table 0,1,2,3 -> 0,6,8,14 is in the landed
ClassZeroMod32 and is not duplicated here. -/
theorem stay1_modeq (g e : ℤ) :
    (16 : ℤ) ∣ 3 * e + 1 - 3 ^ g.natAbs ↔
      e ≡ 11 * (3 ^ g.natAbs - 1) [ZMOD 16] := by
  unfold Int.ModEq
  omega

/-- (2a) Landing share is 0 unless omin(T+1) = omin(T)+1.  The share
is modelled as an arbitrary value x gated by the omin-step condition;
the route identification of x with the up-(ksrc+1,g3) landing share
is the consumer's hypothesis, not asserted here. -/
theorem landing_share_zero_of_not_omin_step (omin : ℕ → ℕ) (T : ℕ) (x : ℝ)
    (h : omin (T + 1) ≠ omin T + 1) :
    (if omin (T + 1) = omin T + 1 then x else 0) = 0 := by
  rw [if_neg h]

/-- (2b) Common-factor cancellation: if landing producing mass and
landing total mass are a common factor c times the pool masses of
the (E and P) and E subclasses respectively (E = e=1 mod4 subclass,
P = producing), then the landing producing rate equals the pool
producing share conditioned on E.  Requires c ≠ 0; no sign or
nonvanishing assumption on the masses (both sides are 0 if the
denominator mass is 0, by real division convention). -/
theorem landing_rate_eq_conditional_share {ι : Type*} (s : Finset ι)
    (w : ι → ℝ) (E P : ι → Prop) [DecidablePred E] [DecidablePred P]
    (c : ℝ) (hc : c ≠ 0) :
    (∑ i ∈ s.filter (fun i => E i ∧ P i), c * w i) /
        (∑ i ∈ s.filter E, c * w i) =
      (∑ i ∈ s.filter (fun i => E i ∧ P i), w i) /
        (∑ i ∈ s.filter E, w i) := by
  rw [← Finset.mul_sum, ← Finset.mul_sum, mul_div_mul_left _ _ hc]

/-- (2c) Conditional share in [0,1] form: with nonnegative weights
and positive E-mass, the conditioned producing share lies in [0,1],
so the landing rate of (2b) does too. -/
theorem conditional_share_mem_Icc {ι : Type*} (s : Finset ι)
    (w : ι → ℝ) (E P : ι → Prop) [DecidablePred E] [DecidablePred P]
    (hw : ∀ i ∈ s, 0 ≤ w i)
    (hpos : 0 < ∑ i ∈ s.filter E, w i) :
    (∑ i ∈ s.filter (fun i => E i ∧ P i), w i) /
        (∑ i ∈ s.filter E, w i) ∈ Set.Icc (0 : ℝ) 1 := by
  have hsub : s.filter (fun i => E i ∧ P i) ⊆ s.filter E := by
    intro i hi
    simp only [Finset.mem_filter] at hi ⊢
    exact ⟨hi.1, hi.2.1⟩
  have hnn : 0 ≤ ∑ i ∈ s.filter (fun i => E i ∧ P i), w i :=
    Finset.sum_nonneg (fun i hi => hw i (Finset.mem_of_mem_filter i hi))
  have hle : (∑ i ∈ s.filter (fun i => E i ∧ P i), w i) ≤
      ∑ i ∈ s.filter E, w i :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun i hi _ => hw i (Finset.mem_of_mem_filter i hi))
  constructor
  · exact div_nonneg hnn hpos.le
  · exact (div_le_one hpos).mpr hle

end PhaseIdentity
