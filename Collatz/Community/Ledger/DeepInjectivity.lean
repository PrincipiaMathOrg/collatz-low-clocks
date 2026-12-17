import Mathlib

/-!
# Deep injectivity, polynomial counterexample, smoothing reduction

Standalone formalization of the proved mechanisms in think105
(`worker-w10a-think105/REPORT.md`, §§2, 3, 5), for Principia Collatz Lean
part `lean-409e6de9b3cd` "Formalize deep injectivity smoothing".
Goal as delegated: "R_p injectivity, polynomial counterexample", serving
`noDivergentOrbit` / `noNontrivialCycle` via the Row314 callbacks
(occupancy), with no callback claim made here.

What is proved:

* **Intercept injectivity (§3).** A word `p : List Bool` of length `t`
  (`true` = odd step) has intercept
  `R_p = bit_0 * 3^(o-1) + 2 * R_{p'}` (`p'` the suffix, `o` the number
  of odd steps), formalized as `wordIntercept`.  For fixed length and
  fixed odd count, `p ↦ R_p mod 2^t` is injective
  (`eq_of_wordIntercept_modEq`), hence so is `p ↦ R_p mod 2^(t+9)`
  (`eq_of_wordIntercept_modEq_t_add_nine`, `injOn_wordIntercept_mod`).
  Survival of the word is irrelevant, as in think105.
* **Deep pair count (§3).** If a finite set of word pairs `(p, q)`
  (lengths `t`, odd counts `o, o'`) satisfies a deep congruence in both
  directions, `R_q ≡ F p (mod 2^(t+9))` and `R_p ≡ G q (mod 2^(t+9))`
  for some functions `F, G` — think105's `512 ∣ E` condition has this
  form for both signs of `k` (for `k ≥ 0`,
  `R_q ≡ 3^k R_p - 3^(o+k) τ`; for `k < 0` one uses invertibility of
  `3` modulo `2^(t+9)`), the translation from `512 ∣ E` to this form
  being a delegation, not proved here — then the number of deep pairs
  is at most `min W W'` (`card_deep_pairs_le_min`), simultaneously over
  all deep `E` values.
* **Polynomial counterexample (§2, correction to think104).** Polynomial
  absolute decay does not imply exponential decay, and the block
  recursion alone does not fix this: with `D_j = 1/(j+1)`,
  `M_j = D_j / ε₀`, `0 < ε₀ < 1`, and any block factor `θ` with
  `θ ε₀ = 1` (think105: `θ(ε) = 0.9331 + 0.3080 ε`,
  `ε₀ = ε_needed ≈ 0.2172`), one has `D_j / M_j = ε₀`,
  `θ(D_j/M_j) * M_j = M_j`, `D_j ≤ M_j`, yet `M_j` admits no bound
  `M_j ≤ C exp(-η j)` with `η > 0` (`polynomial_tracking_counterexample`).
  So `D_t ≤ C(τ) t^(-A)` cannot be restated as sufficient for the
  exponential (ABS) / PAIR-lite rate; exponential `D_t` decay or a
  relative `p00_9` bound is genuinely needed.  (The `A = 1` instance
  already refutes the implication as stated; the same tracking
  construction works for every `A`.)
* **Smoothing reduction (§5).** The triangle-inequality core of the
  smoothing lemma: if the deep indicator is dominated pointwise by the
  real part of a Fourier expansion
  `a * ∑_{j ∈ J} ĝ_j exp(2πi j E_i / 512)` (think105: `a = s/512`,
  `J = ℤ`, Poisson summation; that identity and the domination
  `1_{512 ∣ E} ≤ w_s(E)` are delegations, not proved here), then the
  `Ψ`-weighted deep mass is at most
  `a * ∑_j ‖ĝ_j‖ ‖S_j‖` with `S_j` the twisted mass
  (`deep_mass_le_smoothing`), and if moreover `‖S_j‖ ≤ Φ_j M` with
  `a * ∑_j ‖ĝ_j‖ Φ_j ≤ ε'` then the deep mass is at most `ε' M`
  (`deep_mass_le_of_twisted_bound`, the conditional theorem of §5
  without the min-σ split, which is not formalized here).

What is NOT proved: the `512 ∣ E` ⟺ congruence translation with the
exact `E` formula, equidistribution
`N_deep ≤ exp(0.03t) W W' / 2^(t+9) poly(t)`, the twisted bound
`|S_t^{>5}(j/512)| ≤ Φ_j M_t^{>5}`, averaged `p00_9 ≤ 0.10`,
exponential `D_t` decay, Poisson summation, and the downstream
block-contraction / PAIR-lite / StepOnS links.  Neither
`noDivergentOrbit` nor `noNontrivialCycle` is discharged.  No callback
claim is made.
-/

namespace CollatzConjecture.DeepInjectivity

open Finset Filter Topology

/-! ## 1. Words, odd count, intercept, injectivity modulo `2^t` -/

/-- Number of odd steps (`true` entries) in a word. -/
def oddCount : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b then 1 else 0) + oddCount bs

/-- The intercept `R_p` of a word: `R_{b :: p'} = bit_0 * 3^(o-1) + 2 R_{p'}`
where `o` is the total odd count, so the head term is `3^(oddCount p')`
when `b = true` and `0` otherwise. -/
def wordIntercept : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b then 3 ^ oddCount bs else 0) + 2 * wordIntercept bs

theorem wordIntercept_cons_mod_two (b : Bool) (bs : List Bool) :
    wordIntercept (b :: bs) % 2 = if b then 1 else 0 := by
  cases b with
  | false => simp [wordIntercept]
  | true =>
    have hodd : Odd (3 ^ oddCount bs) := Odd.pow (by decide)
    obtain ⟨k, hk⟩ := hodd
    simp only [wordIntercept, ite_true]
    omega

/-- **Injectivity of the intercept modulo `2^t`** (think105 §3).
Words of the same length `t` and same odd count with
`R_p ≡ R_q (mod 2^t)` are equal: the parity of `R_p` recovers the first
bit (the head term is odd iff the first step is odd), the head terms
then agree since the odd counts agree, and dividing the remaining
congruence by `2` gives the statement for the suffixes modulo
`2^(t-1)`. -/
theorem eq_of_wordIntercept_modEq :
    ∀ {p q : List Bool}, p.length = q.length → oddCount p = oddCount q →
      wordIntercept p ≡ wordIntercept q [MOD 2 ^ p.length] → p = q := by
  intro p
  induction p with
  | nil =>
    intro q hlen _ _
    cases q with
    | nil => rfl
    | cons c cs => simp at hlen
  | cons b bs ih =>
    intro q hlen hcount hmod
    cases q with
    | nil => simp at hlen
    | cons c cs =>
      simp only [List.length_cons] at hlen hmod
      have hlen' : bs.length = cs.length := by omega
      -- Parity recovers the first bit.
      have h2 : wordIntercept (b :: bs) ≡ wordIntercept (c :: cs) [MOD 2] :=
        hmod.of_dvd (dvd_pow_self 2 (by omega))
      rw [Nat.ModEq, wordIntercept_cons_mod_two, wordIntercept_cons_mod_two] at h2
      have hbc : b = c := by cases b <;> cases c <;> simp_all
      subst hbc
      -- Odd counts of the suffixes agree.
      have hcount' : oddCount bs = oddCount cs := by
        simp only [oddCount] at hcount
        cases b <;> simp at hcount <;> omega
      -- Cancel the (common) head term.
      have hmod' : 2 * wordIntercept bs ≡ 2 * wordIntercept cs
          [MOD 2 ^ (bs.length + 1)] := by
        apply Nat.ModEq.add_left_cancel' (if b then 3 ^ oddCount bs else 0)
        simp only [wordIntercept] at hmod ⊢
        rwa [← hcount'] at hmod
      -- Divide the congruence by `2`.
      have htail : wordIntercept bs ≡ wordIntercept cs [MOD 2 ^ bs.length] := by
        rw [Nat.ModEq] at hmod' ⊢
        have e : (2 : ℕ) ^ (bs.length + 1) = 2 * 2 ^ bs.length := by
          rw [pow_succ']
        rw [e, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left] at hmod'
        omega
      rw [ih hlen' hcount' htail]

/-- Injectivity modulo `2^(t+9)`, the modulus of think105 §3
(`512 ∣ E` is a congruence modulo `2^(t+9)` on the numerator). -/
theorem eq_of_wordIntercept_modEq_t_add_nine {p q : List Bool} {t : ℕ}
    (hp : p.length = t) (hq : q.length = t)
    (hcount : oddCount p = oddCount q)
    (hmod : wordIntercept p ≡ wordIntercept q [MOD 2 ^ (t + 9)]) : p = q := by
  apply eq_of_wordIntercept_modEq (by rw [hp, hq]) hcount
  rw [hp]
  exact hmod.of_dvd (pow_dvd_pow 2 (by omega))

/-- The residue map `p ↦ R_p mod 2^(t+9)` is injective on words of
length `t` with a fixed odd count `o` (survival irrelevant). -/
theorem injOn_wordIntercept_mod {t o : ℕ} :
    Set.InjOn (fun p => wordIntercept p % 2 ^ (t + 9))
      {p : List Bool | p.length = t ∧ oddCount p = o} := by
  intro p hp q hq h
  exact eq_of_wordIntercept_modEq_t_add_nine hp.1 hq.1 (by rw [hp.2, hq.2]) h

/-! ## 2. Deep pair count at most `min W W'` -/

/-- **Deep pair injectivity bound** (think105 §3).  A finite set of
pairs `(p, q)` of words of length `t` with odd counts `o, o'`
satisfying a deep congruence in both directions,
`R_q ≡ F p (mod 2^(t+9))` and `R_p ≡ G q (mod 2^(t+9))`, has at most
`min W W'` elements, where `W, W'` are the numbers of available words
on each side: for fixed `p` the congruence fixes `R_q mod 2^(t+9)`,
hence at most one `q` by injectivity, and symmetrically.  This bounds
all deep `E` values simultaneously. -/
theorem card_deep_pairs_le_min {P Q : Finset (List Bool)} {t o o' : ℕ}
    {F G : List Bool → ℕ}
    (hP : ∀ p ∈ P, p.length = t ∧ oddCount p = o)
    (hQ : ∀ q ∈ Q, q.length = t ∧ oddCount q = o')
    {pairs : Finset (List Bool × List Bool)}
    (hpairs : ∀ pq ∈ pairs, pq.1 ∈ P ∧ pq.2 ∈ Q)
    (hF : ∀ pq ∈ pairs, wordIntercept pq.2 ≡ F pq.1 [MOD 2 ^ (t + 9)])
    (hG : ∀ pq ∈ pairs, wordIntercept pq.1 ≡ G pq.2 [MOD 2 ^ (t + 9)]) :
    pairs.card ≤ min P.card Q.card := by
  apply le_min
  · apply Finset.card_le_card_of_injOn Prod.fst
    · intro pq hpq
      exact (hpairs pq hpq).1
    · intro pq hpq pq' hpq' hfst
      rw [Finset.mem_coe] at hpq hpq'
      have hq : pq.2 = pq'.2 := by
        apply eq_of_wordIntercept_modEq_t_add_nine
          (hQ pq.2 (hpairs pq hpq).2).1 (hQ pq'.2 (hpairs pq' hpq').2).1
          (by rw [(hQ pq.2 (hpairs pq hpq).2).2, (hQ pq'.2 (hpairs pq' hpq').2).2])
        exact (hF pq hpq).trans (by rw [hfst]; exact (hF pq' hpq').symm)
      exact Prod.ext hfst hq
  · apply Finset.card_le_card_of_injOn Prod.snd
    · intro pq hpq
      exact (hpairs pq hpq).2
    · intro pq hpq pq' hpq' hsnd
      rw [Finset.mem_coe] at hpq hpq'
      have hp : pq.1 = pq'.1 := by
        apply eq_of_wordIntercept_modEq_t_add_nine
          (hP pq.1 (hpairs pq hpq).1).1 (hP pq'.1 (hpairs pq' hpq').1).1
          (by rw [(hP pq.1 (hpairs pq hpq).1).2, (hP pq'.1 (hpairs pq' hpq').1).2])
        exact (hG pq hpq).trans (by rw [hsnd]; exact (hG pq' hpq').symm)
      exact Prod.ext hp hsnd

/-! ## 3. Polynomial absolute decay does not suffice (tracking counterexample) -/

/-- Polynomially decaying deep mass `D_j = 1/(j+1)` (block index `j`). -/
noncomputable def polyDeep (j : ℕ) : ℝ := 1 / (j + 1)

/-- **Polynomial tracking counterexample** (think105 §2).  With
`D_j = 1/(j+1)`, `M_j = D_j / ε₀`, `0 < ε₀ < 1`, and any block factor
`θ` with `θ ε₀ = 1`, the pair `(D_j, M_j)` satisfies the block
recursion with equality, `θ(D_j / M_j) * M_j = M_j`, and `D_j ≤ M_j`,
but `M_j` decays only polynomially: there are no `C` and `η > 0` with
`M_j ≤ C exp(-η j)` for all `j`.  Hence polynomial absolute decay of
`D_t` plus the block recursion alone cannot yield the exponential
(ABS) / PAIR-lite rate. -/
theorem polynomial_tracking_counterexample {θ : ℝ → ℝ} {ε₀ : ℝ}
    (hε₀ : 0 < ε₀) (hε₀1 : ε₀ < 1) (hθ : θ ε₀ = 1) :
    (∀ j : ℕ, polyDeep j / (polyDeep j / ε₀) = ε₀) ∧
    (∀ j : ℕ, θ (polyDeep j / (polyDeep j / ε₀)) * (polyDeep j / ε₀)
      = polyDeep j / ε₀) ∧
    (∀ j : ℕ, polyDeep j ≤ polyDeep j / ε₀) ∧
    ¬ ∃ C η : ℝ, 0 < η ∧ ∀ j : ℕ, polyDeep j / ε₀ ≤ C * Real.exp (-η * j) := by
  have hD : ∀ j : ℕ, 0 < polyDeep j := by
    intro j
    unfold polyDeep
    positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j
    field_simp
    exact div_self (ne_of_gt (hD j))
  · intro j
    rw [show polyDeep j / (polyDeep j / ε₀) = ε₀ from by
      field_simp
      exact div_self (ne_of_gt (hD j)), hθ, one_mul]
  · intro j
    rw [le_div_iff₀ hε₀]
    nlinarith [hD j]
  · rintro ⟨C, η, hη, hbound⟩
    -- Write the exponential bound with `r = exp (-η) ∈ (0, 1)`.
    set r : ℝ := Real.exp (-η) with hr
    have hr0 : 0 < r := Real.exp_pos _
    have hr1 : r < 1 := by
      rw [hr, Real.exp_lt_one_iff]
      linarith
    have hexp : ∀ j : ℕ, Real.exp (-η * j) = r ^ j := by
      intro j
      rw [hr, ← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    -- Then `1/ε₀ ≤ C * ((j+1) * r^j)` for every `j`.
    have hkey : ∀ j : ℕ, 1 / ε₀ ≤ C * ((j + 1 : ℝ) * r ^ j) := by
      intro j
      have hj : (0 : ℝ) < j + 1 := by positivity
      have hMj : (j + 1 : ℝ) * (polyDeep j / ε₀) = 1 / ε₀ := by
        unfold polyDeep
        field_simp
      have hle := mul_le_mul_of_nonneg_left (hbound j) (le_of_lt hj)
      rw [hexp j, hMj] at hle
      calc 1 / ε₀ ≤ (j + 1 : ℝ) * (C * r ^ j) := hle
        _ = C * ((j + 1 : ℝ) * r ^ j) := by ring
    -- But `(j+1) * r^j → 0`, contradiction.
    have htend : Tendsto (fun j : ℕ => C * ((j + 1 : ℝ) * r ^ j)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun j : ℕ => (j : ℝ) * r ^ j) atTop (𝓝 0) := by
        -- Squeeze: with `s = √r ∈ (0,1)` and `δ = 1/s - 1 > 0`,
        -- Bernoulli `j * δ ≤ (1/s)^j` gives `j * r^j ≤ δ⁻¹ * s^j`.
        set s : ℝ := Real.sqrt r with hs
        have hs0 : 0 < s := Real.sqrt_pos.mpr hr0
        have hs1 : s < 1 := by
          rw [hs, Real.sqrt_lt' one_pos]
          simpa using hr1
        have hs2 : s ^ 2 = r := Real.sq_sqrt (le_of_lt hr0)
        set δ : ℝ := 1 / s - 1 with hδdef
        have hδ : 0 < δ := by
          rw [hδdef, sub_pos, lt_div_iff₀ hs0]
          simpa using hs1
        have hbern : ∀ j : ℕ, (j : ℝ) * δ ≤ (1 / s) ^ j := by
          intro j
          induction j with
          | zero => simp
          | succ j ih =>
            have hq : (1 : ℝ) ≤ (1 / s) ^ j :=
              one_le_pow₀ (by rw [le_div_iff₀ hs0]; simpa using hs1.le)
            have hstep : (1 / s) ^ (j + 1) = (1 / s) ^ j + (1 / s) ^ j * δ := by
              rw [pow_succ, hδdef]
              field_simp
              ring
            rw [hstep]
            push_cast
            nlinarith [ih, hq, hδ]
        have hbound : ∀ j : ℕ, (j : ℝ) * r ^ j ≤ δ⁻¹ * s ^ j := by
          intro j
          have hsj : 0 < s ^ j := pow_pos hs0 j
          have hkey : (j : ℝ) * δ * s ^ j ≤ 1 := by
            have h := mul_le_mul_of_nonneg_right (hbern j) hsj.le
            rw [one_div, inv_pow, inv_mul_cancel₀ (ne_of_gt hsj)] at h
            exact h
          have hjs : (j : ℝ) * s ^ j ≤ δ⁻¹ := by
            rw [inv_eq_one_div, le_div_iff₀ hδ]
            have h := hkey
            ring_nf at h ⊢
            linarith
          calc (j : ℝ) * r ^ j = ((j : ℝ) * s ^ j) * s ^ j := by
                rw [← hs2, ← pow_mul, mul_comm 2 j, pow_mul]
                ring
            _ ≤ δ⁻¹ * s ^ j := mul_le_mul_of_nonneg_right hjs hsj.le
        exact squeeze_zero (fun j => by positivity) hbound
          (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hs0.le hs1).const_mul δ⁻¹)
      have h2 : Tendsto (fun j : ℕ => r ^ j) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (le_of_lt hr0) hr1
      have h3 : Tendsto (fun j : ℕ => (j + 1 : ℝ) * r ^ j) atTop (𝓝 0) := by
        have := h1.add h2
        simp only [zero_add] at this
        refine this.congr (fun j => ?_)
        push_cast
        ring
      simpa using h3.const_mul C
    have hev := htend.eventually_lt_const (show (0 : ℝ) < 1 / ε₀ by positivity)
    rw [eventually_atTop] at hev
    obtain ⟨N, hN⟩ := hev
    exact not_lt_of_ge (hkey N) (hN N le_rfl)

/-! ## 4. Smoothing reduction (triangle-inequality core) -/

/-- **Smoothing reduction** (think105 §5).  If the deep indicator of
each pair `i` is dominated by the real part of a Fourier expansion
`a * ∑_{j ∈ J} ĝ_j exp(2πi j E_i / 512)` (in think105 `a = s/512`,
`J = ℤ`, via Poisson summation applied to the smoothing kernel
`w_s`; that identity is a hypothesis here, not proved), then the
`Ψ`-weighted deep mass is bounded by `a * ∑_j ‖ĝ_j‖ ‖S_j‖`, where
`S_j = ∑_i Ψ_i exp(2πi j E_i / 512)` is the twisted mass. -/
theorem deep_mass_le_smoothing {ι : Type*} (s : Finset ι) (Ψ : ι → ℝ)
    (hΨ : ∀ i ∈ s, 0 ≤ Ψ i) (deep : ι → Prop) [DecidablePred deep]
    (J : Finset ℕ) (ĝ : ℕ → ℂ) (E : ι → ℝ) {a : ℝ} (ha : 0 ≤ a)
    (hw : ∀ i ∈ s, (if deep i then (1 : ℝ) else 0) ≤
      (a * ∑ j ∈ J, ĝ j *
        Complex.exp (2 * Real.pi * Complex.I * j * E i / 512)).re) :
    ∑ i ∈ s, Ψ i * (if deep i then (1 : ℝ) else 0) ≤
      a * ∑ j ∈ J, ‖ĝ j‖ *
        ‖∑ i ∈ s, (Ψ i : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * j * E i / 512)‖ := by
  calc ∑ i ∈ s, Ψ i * (if deep i then (1 : ℝ) else 0)
      ≤ ∑ i ∈ s, Ψ i *
          (a * ∑ j ∈ J, ĝ j *
            Complex.exp (2 * Real.pi * Complex.I * j * E i / 512)).re :=
        Finset.sum_le_sum fun i hi =>
          mul_le_mul_of_nonneg_left (hw i hi) (hΨ i hi)
    _ = (∑ i ∈ s, (Ψ i : ℂ) *
          (a * ∑ j ∈ J, ĝ j *
            Complex.exp (2 * Real.pi * Complex.I * j * E i / 512))).re := by
        rw [show (∑ i ∈ s, (Ψ i : ℂ) *
              (a * ∑ j ∈ J, ĝ j *
                Complex.exp (2 * Real.pi * Complex.I * j * E i / 512))).re
            = ∑ i ∈ s, ((Ψ i : ℂ) *
              (a * ∑ j ∈ J, ĝ j *
                Complex.exp (2 * Real.pi * Complex.I * j * E i / 512))).re from
          map_sum Complex.reAddGroupHom _ _]
        apply Finset.sum_congr rfl
        intro i _
        simp
    _ = (a * ∑ j ∈ J, ĝ j * ∑ i ∈ s, (Ψ i : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * j * E i / 512)).re := by
        congr 1
        calc ∑ i ∈ s, (Ψ i : ℂ) *
                (a * ∑ j ∈ J, ĝ j *
                  Complex.exp (2 * Real.pi * Complex.I * j * E i / 512))
            = ∑ i ∈ s, ∑ j ∈ J, a * (ĝ j * ((Ψ i : ℂ) *
                  Complex.exp (2 * Real.pi * Complex.I * j * E i / 512))) := by
              apply Finset.sum_congr rfl
              intro i _
              rw [Finset.mul_sum, Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro j _
              ring
          _ = ∑ j ∈ J, ∑ i ∈ s, a * (ĝ j * ((Ψ i : ℂ) *
                  Complex.exp (2 * Real.pi * Complex.I * j * E i / 512))) :=
              Finset.sum_comm
          _ = ∑ j ∈ J, a * (ĝ j * ∑ i ∈ s, (Ψ i : ℂ) *
                  Complex.exp (2 * Real.pi * Complex.I * j * E i / 512)) := by
              apply Finset.sum_congr rfl
              intro j _
              rw [Finset.mul_sum, Finset.mul_sum]
          _ = a * ∑ j ∈ J, ĝ j * ∑ i ∈ s, (Ψ i : ℂ) *
                  Complex.exp (2 * Real.pi * Complex.I * j * E i / 512) :=
              (Finset.mul_sum ..).symm
    _ ≤ ‖a * ∑ j ∈ J, ĝ j * ∑ i ∈ s, (Ψ i : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * j * E i / 512)‖ :=
        Complex.re_le_norm _
    _ ≤ a * ∑ j ∈ J, ‖ĝ j‖ *
          ‖∑ i ∈ s, (Ψ i : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * j * E i / 512)‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha]
        apply mul_le_mul_of_nonneg_left _ ha
        calc ‖∑ j ∈ J, ĝ j * ∑ i ∈ s, (Ψ i : ℂ) *
                Complex.exp (2 * Real.pi * Complex.I * j * E i / 512)‖
            ≤ ∑ j ∈ J, ‖ĝ j * ∑ i ∈ s, (Ψ i : ℂ) *
                Complex.exp (2 * Real.pi * Complex.I * j * E i / 512)‖ :=
              norm_sum_le _ _
          _ = ∑ j ∈ J, ‖ĝ j‖ *
                ‖∑ i ∈ s, (Ψ i : ℂ) *
                  Complex.exp (2 * Real.pi * Complex.I * j * E i / 512)‖ :=
              Finset.sum_congr rfl fun j _ => norm_mul _ _

/-- **Conditional smoothing bound** (think105 §5).  If moreover the
twisted masses satisfy `‖S_j‖ ≤ Φ_j * M` and the Fourier coefficients
are summable against `Φ` in the sense `a * ∑_j ‖ĝ_j‖ Φ_j ≤ ε'`, then
the deep mass is at most `ε' * M`.  (Think105 applies this with
`M = M_t^{min-σ>5}` and adds the min-σ ≤ 5 piece separately; neither
the `Φ_j` bound nor the σ-split is proved here.) -/
theorem deep_mass_le_of_twisted_bound {ι : Type*} (s : Finset ι) (Ψ : ι → ℝ)
    (hΨ : ∀ i ∈ s, 0 ≤ Ψ i) (deep : ι → Prop) [DecidablePred deep]
    (J : Finset ℕ) (ĝ : ℕ → ℂ) (E : ι → ℝ) {a : ℝ} (ha : 0 ≤ a)
    (hw : ∀ i ∈ s, (if deep i then (1 : ℝ) else 0) ≤
      (a * ∑ j ∈ J, ĝ j *
        Complex.exp (2 * Real.pi * Complex.I * j * E i / 512)).re)
    {Φ : ℕ → ℝ} {M ε' : ℝ} (hM : 0 ≤ M)
    (hS : ∀ j ∈ J, ‖∑ i ∈ s, (Ψ i : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * j * E i / 512)‖ ≤ Φ j * M)
    (hΦ : a * ∑ j ∈ J, ‖ĝ j‖ * Φ j ≤ ε') :
    ∑ i ∈ s, Ψ i * (if deep i then (1 : ℝ) else 0) ≤ ε' * M := by
  calc ∑ i ∈ s, Ψ i * (if deep i then (1 : ℝ) else 0)
      ≤ a * ∑ j ∈ J, ‖ĝ j‖ *
          ‖∑ i ∈ s, (Ψ i : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * j * E i / 512)‖ :=
        deep_mass_le_smoothing s Ψ hΨ deep J ĝ E ha hw
    _ ≤ a * ∑ j ∈ J, ‖ĝ j‖ * (Φ j * M) :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun j hj =>
            mul_le_mul_of_nonneg_left (hS j hj) (norm_nonneg _)) ha
    _ = (a * ∑ j ∈ J, ‖ĝ j‖ * Φ j) * M := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro j _
        ring
    _ ≤ ε' * M := mul_le_mul_of_nonneg_right hΦ hM

end CollatzConjecture.DeepInjectivity

#print axioms CollatzConjecture.DeepInjectivity.eq_of_wordIntercept_modEq
#print axioms CollatzConjecture.DeepInjectivity.card_deep_pairs_le_min
#print axioms CollatzConjecture.DeepInjectivity.polynomial_tracking_counterexample
#print axioms CollatzConjecture.DeepInjectivity.deep_mass_le_smoothing
#print axioms CollatzConjecture.DeepInjectivity.deep_mass_le_of_twisted_bound
