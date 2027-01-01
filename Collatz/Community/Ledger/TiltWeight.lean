import Mathlib

/-!
# Hellinger tilt weight factorization for coupled parity words

Finite core of the generic-slope assembly (`n-6d21bfbde3` sec. 1, audit
`n-137bfcf8f4`) and of the merging pair-weight factorization
(`n-42ecd3a96d` sec. 1); the same tilt engine underlies the bulk
delay-merge ratio bound (`n-6940420991`).

For a parameter `p` and coupled Bool words `w, w'` of equal length,
`mu p w` is the Bernoulli(`p`) weight of `w`, `pairProb p w w'` is the
probability of the coupled path under the pair process (at an agreement
position the common bit is Bernoulli(`p`); at a disagreement position
each orientation has probability `1/2`), `mismatch w w'` is the number
of disagreement positions, and `R = 2 * sqrt (p * (1 - p))`.  Then

  `sqrt (mu p w * mu p w') = pairProb p w w' * R ^ mismatch w w'`,

every prescribed next bit has pair-process probability at most `p`
when `1/2 ≤ p` (so `pairProb p w w' ≤ p ^ w.length`), `R < 1` for
`p ∈ (0,1)`, `p ≠ 1/2`, and the finite-sum split

  `∑ sqrt (mu * mu') ≤ R^m * ∑_{M ≥ m} pairProb + ∑_{M < m} pairProb`

is the `E[R^M] ≤ R^m + P(M < m)` assembly step.  The identification of
coupled Collatz parity words with this abstract pair process (agreement
positions are exactly where the two children agree, via odd endpoint
coefficients) is the deterministic input already landed in
`AgreementRunValuation` / `EndpointAgreement`; no callback is
discharged here and Collatz is not proved.
-/

namespace TiltWeight

/-- Bernoulli(`p`) weight of a Bool word. -/
def mu (p : ℝ) (w : List Bool) : ℝ :=
  (w.map fun b => if b then p else 1 - p).prod

/-- Pair-process probability of a coupled pair of Bool words:
agreement positions contribute the common-bit Bernoulli(`p`) weight,
disagreement positions contribute `1/2`. -/
noncomputable def pairProb (p : ℝ) (w w' : List Bool) : ℝ :=
  ((w.zip w').map fun q =>
    if q.1 = q.2 then (if q.1 then p else 1 - p) else 1 / 2).prod

/-- Number of disagreement positions of two Bool words. -/
def mismatch (w w' : List Bool) : ℕ :=
  ((w.zip w').filter fun q => q.1 ≠ q.2).length

/-- The Hellinger factor `R = 2 * sqrt (p * (1 - p))`. -/
noncomputable def R (p : ℝ) : ℝ := 2 * Real.sqrt (p * (1 - p))

theorem mu_nil (p : ℝ) : mu p [] = 1 := rfl

theorem mu_cons (p : ℝ) (b : Bool) (w : List Bool) :
    mu p (b :: w) = (if b then p else 1 - p) * mu p w := rfl

theorem pairProb_nil_left (p : ℝ) (w' : List Bool) :
    pairProb p [] w' = 1 := rfl

theorem pairProb_cons_cons (p : ℝ) (a b : Bool) (w w' : List Bool) :
    pairProb p (a :: w) (b :: w') =
      (if a = b then (if a then p else 1 - p) else 1 / 2) *
        pairProb p w w' := rfl

theorem mismatch_nil_left (w' : List Bool) : mismatch [] w' = 0 := rfl

theorem mismatch_cons_cons (a b : Bool) (w w' : List Bool) :
    mismatch (a :: w) (b :: w') =
      (if a ≠ b then 1 else 0) + mismatch w w' := by
  unfold mismatch
  simp only [List.zip_cons_cons, List.filter_cons]
  by_cases h : a = b <;> simp [h] <;> omega

theorem mu_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (w : List Bool) :
    0 ≤ mu p w := by
  unfold mu
  apply List.prod_nonneg
  intro x hx
  obtain ⟨b, -, rfl⟩ := List.mem_map.mp hx
  by_cases hb : b <;> simp [hb, hp0, sub_nonneg.mpr hp1]

theorem pairProb_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (w w' : List Bool) : 0 ≤ pairProb p w w' := by
  unfold pairProb
  apply List.prod_nonneg
  intro x hx
  obtain ⟨q, -, rfl⟩ := List.mem_map.mp hx
  by_cases hq : q.1 = q.2
  · simp only [hq, if_true]
    split_ifs <;> linarith
  · simp [hq]

/-- Squared form of the tilt factorization, the induction core:
`mu p w * mu p w' = pairProb p w w' ^ 2 * (4 * p * (1 - p)) ^ M`. -/
theorem mu_mul_eq (p : ℝ) :
    ∀ (w w' : List Bool), w.length = w'.length →
      mu p w * mu p w' =
        pairProb p w w' ^ 2 * (4 * p * (1 - p)) ^ mismatch w w' := by
  intro w
  induction w with
  | nil =>
      intro w' hlen
      cases w' with
      | nil => simp [mu, pairProb, mismatch]
      | cons b w' => simp at hlen
  | cons a w ih =>
      intro w' hlen
      cases w' with
      | nil => simp at hlen
      | cons b w' =>
          have hlen' : w.length = w'.length := by
            simpa using hlen
          have ih' := ih w' hlen'
          calc mu p (a :: w) * mu p (b :: w')
              = ((if a then p else 1 - p) * (if b then p else 1 - p)) *
                  (mu p w * mu p w') := by
                rw [mu_cons, mu_cons]; ring
            _ = pairProb p (a :: w) (b :: w') ^ 2 *
                  (4 * p * (1 - p)) ^ mismatch (a :: w) (b :: w') := by
                rw [ih', pairProb_cons_cons, mismatch_cons_cons]
                cases a <;> cases b <;> simp <;> ring

theorem R_nonneg {p : ℝ} : 0 ≤ R p := by
  unfold R
  positivity

theorem R_sq {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    R p ^ 2 = 4 * p * (1 - p) := by
  unfold R
  rw [mul_pow, Real.sq_sqrt (mul_nonneg hp0 (sub_nonneg.mpr hp1))]
  ring

theorem R_le_one {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : R p ≤ 1 := by
  have hsq : R p ^ 2 ≤ 1 := by
    rw [R_sq hp0 hp1]
    nlinarith [sq_nonneg (2 * p - 1)]
  have h := abs_le_of_sq_le_sq (by simpa using hsq) (by norm_num : (0:ℝ) ≤ 1)
  exact le_trans (le_abs_self _) h

theorem R_lt_one {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hp2 : p ≠ 1 / 2) :
    R p < 1 := by
  have hsq : R p ^ 2 < 1 := by
    rw [R_sq hp0.le hp1.le]
    have h : (0:ℝ) < (2 * p - 1) ^ 2 := by
      apply sq_pos_of_ne_zero
      intro hc
      apply hp2
      linarith
    nlinarith [h]
  have h := abs_lt_of_sq_lt_sq (by simpa using hsq) (by norm_num : (0:ℝ) ≤ 1)
  exact lt_of_le_of_lt (le_abs_self _) h

/-- Hellinger tilt factorization:
`sqrt (mu p w * mu p w') = pairProb p w w' * R p ^ mismatch w w'`. -/
theorem sqrt_mu_mul {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {w w' : List Bool} (hlen : w.length = w'.length) :
    Real.sqrt (mu p w * mu p w') =
      pairProb p w w' * R p ^ mismatch w w' := by
  rw [mu_mul_eq p w w' hlen]
  have hR : (R p ^ mismatch w w') ^ 2 =
      (4 * p * (1 - p)) ^ mismatch w w' := by
    rw [← pow_mul, mul_comm (mismatch w w') 2, pow_mul, R_sq hp0 hp1]
  have hsqrt : Real.sqrt ((4 * p * (1 - p)) ^ mismatch w w') =
      R p ^ mismatch w w' := by
    rw [← hR, Real.sqrt_sq (pow_nonneg R_nonneg _)]
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (pairProb_nonneg hp0 hp1 w w'),
    hsqrt]

/-- Every prescribed coupled word has pair-process probability at most
`p ^ length` when `1/2 ≤ p`: each factor (agreement bit `p` or
`1 - p`, disagreement `1/2`) is at most `p`.  This is the
prescribed-bits bound used after an agreement run prescribes
`ell - v` parities. -/
theorem pairProb_le_pow {p : ℝ} (hp : 1 / 2 ≤ p) (hp1 : p ≤ 1) :
    ∀ (w w' : List Bool), w.length = w'.length →
      pairProb p w w' ≤ p ^ w.length := by
  intro w
  induction w with
  | nil =>
      intro w' _
      simp [pairProb_nil_left]
  | cons a w ih =>
      intro w' hlen
      cases w' with
      | nil => simp at hlen
      | cons b w' =>
          have hlen' : w.length = w'.length := by simpa using hlen
          rw [pairProb_cons_cons, List.length_cons, pow_succ]
          have hfactor :
              (if a = b then (if a then p else 1 - p) else 1 / 2) ≤ p := by
            cases a <;> cases b <;> simp <;> linarith
          have hfactor_nonneg :
              (0:ℝ) ≤ if a = b then (if a then p else 1 - p) else 1 / 2 := by
            cases a <;> cases b <;> simp <;> linarith
          calc (if a = b then (if a then p else 1 - p) else 1 / 2) *
                  pairProb p w w'
              ≤ p * p ^ w.length :=
                mul_le_mul hfactor (ih w' hlen')
                  (pairProb_nonneg (by linarith) hp1 w w') (by linarith)
            _ = p ^ w.length * p := by ring

/-- Finite-sum split, the `E[R^M] ≤ R^m + P(M < m)` assembly step:
the total Hellinger weight of a finite family of coupled words is at
most `R^m` times the pair-process mass of the many-mismatch part plus
the pair-process mass of the few-mismatch part. -/
theorem sum_sqrt_mu_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (S : Finset (List Bool × List Bool))
    (hlen : ∀ q ∈ S, q.1.length = q.2.length) (m : ℕ) :
    (∑ q ∈ S, Real.sqrt (mu p q.1 * mu p q.2)) ≤
      R p ^ m * (∑ q ∈ S.filter (fun q => m ≤ mismatch q.1 q.2),
        pairProb p q.1 q.2) +
      (∑ q ∈ S.filter (fun q => ¬ m ≤ mismatch q.1 q.2),
        pairProb p q.1 q.2) := by
  have hsplit := Finset.sum_filter_add_sum_filter_not S
    (fun q => m ≤ mismatch q.1 q.2)
    (fun q => Real.sqrt (mu p q.1 * mu p q.2))
  rw [← hsplit]
  apply add_le_add
  · rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro q hq
    obtain ⟨hqS, hqm⟩ := Finset.mem_filter.mp hq
    rw [sqrt_mu_mul hp0 hp1 (hlen q hqS)]
    have hpow : R p ^ mismatch q.1 q.2 ≤ R p ^ m :=
      pow_le_pow_of_le_one R_nonneg (R_le_one hp0 hp1) hqm
    calc pairProb p q.1 q.2 * R p ^ mismatch q.1 q.2
        ≤ pairProb p q.1 q.2 * R p ^ m :=
          mul_le_mul_of_nonneg_left hpow (pairProb_nonneg hp0 hp1 q.1 q.2)
      _ = R p ^ m * pairProb p q.1 q.2 := by ring
  · apply Finset.sum_le_sum
    intro q hq
    obtain ⟨hqS, -⟩ := Finset.mem_filter.mp hq
    rw [sqrt_mu_mul hp0 hp1 (hlen q hqS)]
    have hpow : R p ^ mismatch q.1 q.2 ≤ 1 :=
      pow_le_one₀ R_nonneg (R_le_one hp0 hp1)
    calc pairProb p q.1 q.2 * R p ^ mismatch q.1 q.2
        ≤ pairProb p q.1 q.2 * 1 :=
          mul_le_mul_of_nonneg_left hpow (pairProb_nonneg hp0 hp1 q.1 q.2)
      _ = pairProb p q.1 q.2 := by ring

/-- Corollary in the form used in the assembly: if the total
pair-process mass of the family is at most `1`, the total Hellinger
weight is at most `R^m` plus the few-mismatch mass. -/
theorem sum_sqrt_mu_le_of_mass_le_one {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (S : Finset (List Bool × List Bool))
    (hlen : ∀ q ∈ S, q.1.length = q.2.length) (m : ℕ)
    (hmass : (∑ q ∈ S, pairProb p q.1 q.2) ≤ 1) :
    (∑ q ∈ S, Real.sqrt (mu p q.1 * mu p q.2)) ≤
      R p ^ m +
      (∑ q ∈ S.filter (fun q => ¬ m ≤ mismatch q.1 q.2),
        pairProb p q.1 q.2) := by
  have h := sum_sqrt_mu_le hp0 hp1 S hlen m
  have hsub : (∑ q ∈ S.filter (fun q => m ≤ mismatch q.1 q.2),
        pairProb p q.1 q.2) ≤ 1 := by
    refine le_trans ?_ hmass
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    intro q _ _
    exact pairProb_nonneg hp0 hp1 q.1 q.2
  have hR : (0:ℝ) ≤ R p ^ m := pow_nonneg R_nonneg m
  have : R p ^ m * (∑ q ∈ S.filter (fun q => m ≤ mismatch q.1 q.2),
        pairProb p q.1 q.2) ≤ R p ^ m := by
    calc R p ^ m * (∑ q ∈ S.filter (fun q => m ≤ mismatch q.1 q.2),
            pairProb p q.1 q.2)
        ≤ R p ^ m * 1 := mul_le_mul_of_nonneg_left hsub hR
      _ = R p ^ m := by ring
  linarith [h, this]

end TiltWeight
