import Mathlib.Tactic

namespace CollatzConjecture.CdeaWInclusion

/-- Letters, applied to a starting value `0` in block order left to right.
Counts at `sig` are `E = sig`, `A = r - sig`, `D = k - sig`,
`C = sig + delta`, where `r = s + a` and `k = s + d`.
Identification with concrete Q(B) pricing data is a caller hypothesis. -/
noncomputable def Aop (x : ℝ) : ℝ := (x - 2) / 2
noncomputable def Cop (c x : ℝ) : ℝ := (x + c) / 2
noncomputable def Dop (c x : ℝ) : ℝ := (3 * x + c) / 2
noncomputable def Eop (x : ℝ) : ℝ := (3 * x - 2) / 2

noncomputable def betaCDEA (c : ℝ) (s a d delta sig : ℕ) : ℝ :=
  Aop^[s + a - sig] (Eop^[sig] ((Dop c)^[s + d - sig] ((Cop c)^[sig + delta] 0)))
noncomputable def betaDEAC (c : ℝ) (s a d delta sig : ℕ) : ℝ :=
  (Cop c)^[sig + delta] (Aop^[s + a - sig] (Eop^[sig] ((Dop c)^[s + d - sig] 0)))
noncomputable def betaACDE (c : ℝ) (s a d delta sig : ℕ) : ℝ :=
  Eop^[sig] ((Dop c)^[s + d - sig] ((Cop c)^[sig + delta] (Aop^[s + a - sig] 0)))
noncomputable def betaEACD (c : ℝ) (s a d delta sig : ℕ) : ℝ :=
  (Dop c)^[s + d - sig] ((Cop c)^[sig + delta] (Aop^[s + a - sig] (Eop^[sig] 0)))

/-- `v_s = D^(k-s) E^s A^(r-s)` applied left to right starting at `c`. -/
noncomputable def vs (c : ℝ) (s a d : ℕ) : ℝ :=
  Aop^[a] (Eop^[s] ((Dop c)^[d] c))

theorem Aop_iter (n : ℕ) (x : ℝ) :
    Aop^[n] x = -2 + (1 / 2 : ℝ) ^ n * (x + 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    unfold Aop
    rw [pow_succ]
    ring

theorem Cop_iter (c : ℝ) (n : ℕ) (x : ℝ) :
    (Cop c)^[n] x = c + (1 / 2 : ℝ) ^ n * (x - c) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    unfold Cop
    rw [pow_succ]
    ring

theorem Dop_iter (c : ℝ) (n : ℕ) (x : ℝ) :
    (Dop c)^[n] x = -c + (3 / 2 : ℝ) ^ n * (x + c) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    unfold Dop
    rw [pow_succ]
    ring

theorem Eop_iter (n : ℕ) (x : ℝ) :
    Eop^[n] x = 2 + (3 / 2 : ℝ) ^ n * (x - 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    unfold Eop
    rw [pow_succ]
    ring

/-- Closed form, factored so the `w * u` product is explicit. -/
theorem betaCDEA_eq {c : ℝ} {s a d delta sig : ℕ}
    (hsig : sig ≤ s + d) :
    betaCDEA c s a d delta sig =
      -2 + (1 / 2 : ℝ) ^ (s + a - sig) *
          (4 + (3 / 2 : ℝ) ^ sig * (-c - 2) + 2 * c * (3 / 2 : ℝ) ^ (s + d))
        - c * (3 / 2 : ℝ) ^ (s + d) *
          ((1 / 2 : ℝ) ^ (s + a - sig) * (1 / 2 : ℝ) ^ (sig + delta)) := by
  unfold betaCDEA
  rw [Cop_iter, Dop_iter, Eop_iter, Aop_iter]
  have hq : (3 / 2 : ℝ) ^ sig * (3 / 2 : ℝ) ^ (s + d - sig)
      = (3 / 2 : ℝ) ^ (s + d) := by
    rw [← pow_add]
    congr 1
    omega
  have hq' : (3 / 2 : ℝ) ^ (s + d - sig) = (3 / 2 : ℝ) ^ (s + d) / (3 / 2 : ℝ) ^ sig := by
    rw [eq_div_iff (by positivity)]
    rw [← hq]
    ring
  rw [hq']
  field_simp
  ring

theorem betaDEAC_eq (c : ℝ) (s a d delta sig : ℕ)
    (hsig : sig ≤ s + d) :
    betaDEAC c s a d delta sig =
      c * (1 - (1 / 2 : ℝ) ^ (sig + delta))
        + (1 / 2 : ℝ) ^ (sig + delta) *
          (-2 + (1 / 2 : ℝ) ^ (s + a - sig) *
            (4 + (3 / 2 : ℝ) ^ sig * (-c - 2)
              + c * (3 / 2 : ℝ) ^ (s + d))) := by
  unfold betaDEAC
  rw [Dop_iter, Eop_iter, Aop_iter, Cop_iter]
  have hq : (3 / 2 : ℝ) ^ sig * (3 / 2 : ℝ) ^ (s + d - sig)
      = (3 / 2 : ℝ) ^ (s + d) := by
    rw [← pow_add]
    congr 1
    omega
  have hq' : (3 / 2 : ℝ) ^ (s + d - sig) = (3 / 2 : ℝ) ^ (s + d) / (3 / 2 : ℝ) ^ sig := by
    rw [eq_div_iff (by positivity)]
    rw [← hq]
    ring
  rw [hq']
  field_simp
  ring

theorem vs_eq (c : ℝ) (s a d : ℕ) :
    vs c s a d =
      -2 + (1 / 2 : ℝ) ^ a *
        (4 + (3 / 2 : ℝ) ^ s * (-c - 2) + 2 * c * (3 / 2 : ℝ) ^ (s + d)) := by
  unfold vs
  rw [Dop_iter, Eop_iter, Aop_iter, pow_add]
  ring

/-- (i) The DEAC convex-combination identity. -/
theorem deac_identity {c : ℝ} {s a d delta sig : ℕ}
    (hsigr : sig ≤ s + a) (hsigk : sig ≤ s + d) :
    betaDEAC c s a d delta sig - betaCDEA c s a d delta s =
      (1 - (1 / 2 : ℝ) ^ (sig + delta)) * (c - vs c s a d)
        + (1 / 2 : ℝ) ^ (sig + delta) *
          (betaCDEA c s a d delta sig - betaCDEA c s a d delta s) := by
  rw [betaDEAC_eq c s a d delta sig hsigk,
    betaCDEA_eq (s := s) (a := a) (d := d) (delta := delta) (sig := sig) hsigk,
    betaCDEA_eq (s := s) (a := a) (d := d) (delta := delta) (sig := s) (by omega),
    vs_eq]
  have h1 : s + a - s = a := by omega
  have hprod : (1 / 2 : ℝ) ^ (s + a - sig) * (1 / 2 : ℝ) ^ (sig + delta)
      = (1 / 2 : ℝ) ^ a * (1 / 2 : ℝ) ^ (s + delta) := by
    rw [← pow_add, ← pow_add]
    congr 1
    omega
  have hrel : (1 / 2 : ℝ) ^ (s + a - sig) * (1 / 2 : ℝ) ^ sig
      = (1 / 2 : ℝ) ^ s * (1 / 2 : ℝ) ^ a := by
    rw [← pow_add, ← pow_add]
    congr 1
    omega
  rw [h1, hprod]
  linear_combination
    (-(c * (1 / 2 : ℝ) ^ delta * (3 / 2 : ℝ) ^ s * (3 / 2 : ℝ) ^ d)) * hrel

theorem betaACDE_eq {c : ℝ} {s a d delta sig : ℕ}
    (hsig : sig ≤ s + d) :
    betaACDE c s a d delta sig =
      2 + (3 / 2 : ℝ) ^ sig * (-c - 2) + 2 * c * (3 / 2 : ℝ) ^ (s + d)
        + (3 / 2 : ℝ) ^ (s + d) * (1 / 2 : ℝ) ^ (sig + delta) *
          (-2 - c + 2 * (1 / 2 : ℝ) ^ (s + a - sig)) := by
  unfold betaACDE
  rw [Aop_iter, Cop_iter, Dop_iter, Eop_iter]
  have hq : (3 / 2 : ℝ) ^ sig * (3 / 2 : ℝ) ^ (s + d - sig)
      = (3 / 2 : ℝ) ^ (s + d) := by
    rw [← pow_add]
    congr 1
    omega
  have hq' : (3 / 2 : ℝ) ^ (s + d - sig) = (3 / 2 : ℝ) ^ (s + d) / (3 / 2 : ℝ) ^ sig := by
    rw [eq_div_iff (by positivity)]
    rw [← hq]
    ring
  rw [hq']
  field_simp
  ring

theorem betaEACD_eq (c : ℝ) (s a d delta sig : ℕ) :
    betaEACD c s a d delta sig =
      -c + 2 * c * (3 / 2 : ℝ) ^ (s + d - sig)
        + (3 / 2 : ℝ) ^ (s + d - sig) * (1 / 2 : ℝ) ^ (sig + delta) *
          (-2 - c + (1 / 2 : ℝ) ^ (s + a - sig) *
            (4 - 2 * (3 / 2 : ℝ) ^ sig)) := by
  unfold betaEACD
  rw [Eop_iter, Aop_iter, Cop_iter, Dop_iter]
  ring

/-- Increment of the CDEA value at the base index `s` in `delta`. -/
theorem cdea_base_succ_sub (c : ℝ) (s a d delta : ℕ) :
    betaCDEA c s a d (delta + 1) s - betaCDEA c s a d delta s =
      c * (3 / 2 : ℝ) ^ (s + d) * (1 / 2 : ℝ) ^ (s + a + delta) / 2 := by
  rw [betaCDEA_eq (s := s) (a := a) (d := d) (delta := delta + 1) (sig := s) (by omega),
    betaCDEA_eq (s := s) (a := a) (d := d) (delta := delta) (sig := s) (by omega)]
  have h1 : s + a - s = a := by omega
  have h2 : (1 / 2 : ℝ) ^ a * (1 / 2 : ℝ) ^ (s + (delta + 1))
      = (1 / 2 : ℝ) ^ (s + a + delta) / 2 := by
    rw [← pow_add]
    have : a + (s + (delta + 1)) = (s + a + delta) + 1 := by omega
    rw [this, pow_succ]
    ring
  have h3 : (1 / 2 : ℝ) ^ a * (1 / 2 : ℝ) ^ (s + delta)
      = (1 / 2 : ℝ) ^ (s + a + delta) := by
    rw [← pow_add]
    congr 1
    omega
  rw [h1, h2, h3]
  ring

theorem acde_diff_succ_sub {c : ℝ} {s a d delta sig : ℕ}
    (hsigr : sig ≤ s + a) (hsigk : sig ≤ s + d) :
    (betaACDE c s a d (delta + 1) sig - betaCDEA c s a d (delta + 1) s)
      - (betaACDE c s a d delta sig - betaCDEA c s a d delta s) =
      (3 / 2 : ℝ) ^ (s + d) * (1 / 2 : ℝ) ^ (sig + delta) / 2 *
        ((2 + c) * (1 - (1 / 2 : ℝ) ^ (s + a - sig))) := by
  rw [betaACDE_eq (s := s) (a := a) (d := d) (delta := delta + 1) (sig := sig) hsigk,
    betaACDE_eq (s := s) (a := a) (d := d) (delta := delta) (sig := sig) hsigk]
  have hbase := cdea_base_succ_sub c s a d delta
  have hpow : (1 / 2 : ℝ) ^ (sig + (delta + 1))
      = (1 / 2 : ℝ) ^ (sig + delta) / 2 := by
    have : sig + (delta + 1) = (sig + delta) + 1 := by omega
    rw [this, pow_succ]
    ring
  have hprod : (1 / 2 : ℝ) ^ (s + a + delta)
      = (1 / 2 : ℝ) ^ (sig + delta) * (1 / 2 : ℝ) ^ (s + a - sig) := by
    rw [← pow_add]
    congr 1
    omega
  rw [hpow]
  rw [hprod] at hbase
  linarith [hbase]

theorem eacd_diff_succ_sub {c : ℝ} {s a d delta sig : ℕ}
    (hsigr : sig ≤ s + a) (hsigk : sig ≤ s + d) :
    (betaEACD c s a d (delta + 1) sig - betaCDEA c s a d (delta + 1) s)
      - (betaEACD c s a d delta sig - betaCDEA c s a d delta s) =
      (3 / 2 : ℝ) ^ (s + d - sig) * (1 / 2 : ℝ) ^ (sig + delta) / 2 *
        (c + 2 - (1 / 2 : ℝ) ^ (s + a - sig) *
          (4 + (c - 2) * (3 / 2 : ℝ) ^ sig)) := by
  rw [betaEACD_eq c s a d (delta + 1) sig, betaEACD_eq c s a d delta sig]
  have hbase := cdea_base_succ_sub c s a d delta
  have hpow : (1 / 2 : ℝ) ^ (sig + (delta + 1))
      = (1 / 2 : ℝ) ^ (sig + delta) / 2 := by
    have : sig + (delta + 1) = (sig + delta) + 1 := by omega
    rw [this, pow_succ]
    ring
  have hprod : (1 / 2 : ℝ) ^ (s + a + delta)
      = (1 / 2 : ℝ) ^ (sig + delta) * (1 / 2 : ℝ) ^ (s + a - sig) := by
    rw [← pow_add]
    congr 1
    omega
  have hq : (3 / 2 : ℝ) ^ (s + d)
      = (3 / 2 : ℝ) ^ (s + d - sig) * (3 / 2 : ℝ) ^ sig := by
    rw [← pow_add]
    congr 1
    omega
  rw [hpow]
  rw [hprod, hq] at hbase
  linarith [hbase]

/-- (ii) ACDE difference is non-decreasing in `delta` for `0 < c < 2`. -/
theorem acde_diff_mono {c : ℝ} (hc0 : 0 < c) (hc2 : c < 2)
    {s a d sig : ℕ} (hsigr : sig ≤ s + a) (hsigk : sig ≤ s + d) :
    Monotone fun delta =>
      betaACDE c s a d delta sig - betaCDEA c s a d delta s := by
  apply monotone_nat_of_le_succ
  intro delta
  have h := acde_diff_succ_sub (c := c) (s := s) (a := a) (d := d)
    (delta := delta) (sig := sig) hsigr hsigk
  have hnonneg : 0 ≤ (3 / 2 : ℝ) ^ (s + d) * (1 / 2 : ℝ) ^ (sig + delta) / 2 *
      ((2 + c) * (1 - (1 / 2 : ℝ) ^ (s + a - sig))) := by
    apply mul_nonneg
    · positivity
    · apply mul_nonneg (by linarith)
      have : (1 / 2 : ℝ) ^ (s + a - sig) ≤ 1 :=
        pow_le_one₀ (by norm_num) (by norm_num)
      linarith
  linarith

/-- (ii) EACD difference is non-decreasing in `delta` for `0 < c < 2`. -/
theorem eacd_diff_mono {c : ℝ} (hc0 : 0 < c) (hc2 : c < 2)
    {s a d sig : ℕ} (hsigr : sig ≤ s + a) (hsigk : sig ≤ s + d) :
    Monotone fun delta =>
      betaEACD c s a d delta sig - betaCDEA c s a d delta s := by
  apply monotone_nat_of_le_succ
  intro delta
  have h := eacd_diff_succ_sub (c := c) (s := s) (a := a) (d := d)
    (delta := delta) (sig := sig) hsigr hsigk
  have hbracket : 0 ≤ c + 2 - (1 / 2 : ℝ) ^ (s + a - sig) *
      (4 + (c - 2) * (3 / 2 : ℝ) ^ sig) := by
    set p : ℝ := (1 / 2 : ℝ) ^ (s + a - sig) with hp
    set q : ℝ := (3 / 2 : ℝ) ^ sig with hq
    have hp0 : 0 < p := by positivity
    have hp1 : p ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hq1 : 1 ≤ q := one_le_pow₀ (by norm_num)
    by_cases hinner : 4 + (c - 2) * q ≤ 0
    · nlinarith [mul_nonneg hp0.le (neg_nonneg.mpr hinner)]
    · push_neg at hinner
      have hle : 4 + (c - 2) * q ≤ c + 2 := by
        nlinarith [mul_le_mul_of_nonpos_left hq1 (by linarith : c - 2 ≤ 0)]
      nlinarith [mul_le_mul_of_nonneg_right hp1 hinner.le]
  have hnonneg : 0 ≤ (3 / 2 : ℝ) ^ (s + d - sig) *
      (1 / 2 : ℝ) ^ (sig + delta) / 2 *
        (c + 2 - (1 / 2 : ℝ) ^ (s + a - sig) *
          (4 + (c - 2) * (3 / 2 : ℝ) ^ sig)) :=
    mul_nonneg (by positivity) hbracket
  linarith

/-- Winning at a given `delta`: some base index `t` whose CDEA value
strictly beats every ACDE/DEAC/EACD partner at every `sig`. -/
def Wins (c : ℝ) (s a d delta : ℕ) : Prop :=
  ∃ t : ℕ, t ≤ min (s + a) (s + d) ∧
    ∀ sig : ℕ, sig ≤ min (s + a) (s + d) →
      betaACDE c s a d delta sig < betaCDEA c s a d delta t ∧
      betaDEAC c s a d delta sig < betaCDEA c s a d delta t ∧
      betaEACD c s a d delta sig < betaCDEA c s a d delta t

/-- (iii) W inclusion: a strict win at `delta + 1` with base `s`
gives a win at `delta` (for `delta ≥ 1`, `0 < c < 2`), via the
argmax base index at `delta`. -/
theorem wins_of_wins_succ {c : ℝ} (hc0 : 0 < c) (hc2 : c < 2)
    {s a d delta : ℕ} (hdelta : 1 ≤ delta)
    (hwin : ∀ sig : ℕ, sig ≤ min (s + a) (s + d) →
      betaACDE c s a d (delta + 1) sig < betaCDEA c s a d (delta + 1) s ∧
      betaDEAC c s a d (delta + 1) sig < betaCDEA c s a d (delta + 1) s ∧
      betaEACD c s a d (delta + 1) sig < betaCDEA c s a d (delta + 1) s) :
    Wins c s a d delta := by
  set m := min (s + a) (s + d) with hm
  have hsle : s ≤ m := by
    rw [hm]
    exact le_min (by omega) (by omega)
  -- Argmax of the CDEA values at `delta` over `sig ≤ m`.
  obtain ⟨t, htmem, htmax⟩ := Finset.exists_max_image (Finset.range (m + 1))
    (fun sig => betaCDEA c s a d delta sig) ⟨s, Finset.mem_range.mpr (by omega)⟩
  have ht : t ≤ m := Nat.lt_succ.mp (Finset.mem_range.mp htmem)
  have hmax : ∀ sig : ℕ, sig ≤ m →
      betaCDEA c s a d delta sig ≤ betaCDEA c s a d delta t := by
    intro sig hsig
    exact htmax sig (Finset.mem_range.mpr (by omega))
  -- Sign of `c - vs c` from the DEAC identity at `delta + 1`, `sig = s`.
  have hsign : c - vs c s a d < 0 := by
    have hid := deac_identity (c := c) (s := s) (a := a) (d := d)
      (delta := delta + 1) (sig := s) (by omega) (by omega)
    have hlt := (hwin s hsle).2.1
    have hcoeff : 0 < 1 - (1 / 2 : ℝ) ^ (s + (delta + 1)) := by
      have h1 : (1 / 2 : ℝ) ^ (s + (delta + 1)) ≤ 1 / 2 := by
        have h2 : (1 / 2 : ℝ) ^ (s + (delta + 1))
            ≤ (1 / 2 : ℝ) ^ 1 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        simpa using h2
      linarith
    simp only [sub_self, mul_zero, add_zero] at hid
    nlinarith [hid, hlt, hcoeff]
  refine ⟨t, ht, fun sig hsig => ?_⟩
  have hsigr : sig ≤ s + a := le_trans hsig (min_le_left _ _)
  have hsigk : sig ≤ s + d := le_trans hsig (min_le_right _ _)
  have hbase_le : betaCDEA c s a d delta s ≤ betaCDEA c s a d delta t :=
    hmax s hsle
  refine ⟨?_, ?_, ?_⟩
  · -- ACDE via monotonicity in delta.
    have hmono := acde_diff_mono hc0 hc2 hsigr hsigk (Nat.le_succ delta)
    have hlt := (hwin sig hsig).1
    simp only [] at hmono
    linarith
  · -- DEAC via the convex-combination identity.
    have hid := deac_identity (c := c) (s := s) (a := a) (d := d)
      (delta := delta) (sig := sig) hsigr hsigk
    have hcoeff_nonneg : 0 ≤ 1 - (1 / 2 : ℝ) ^ (sig + delta) := by
      have : (1 / 2 : ℝ) ^ (sig + delta) ≤ 1 :=
        pow_le_one₀ (by norm_num) (by norm_num)
      linarith
    have hfirst : (1 - (1 / 2 : ℝ) ^ (sig + delta)) * (c - vs c s a d) < 0 := by
      have hpos : 0 < 1 - (1 / 2 : ℝ) ^ (sig + delta) := by
        have h1 : (1 / 2 : ℝ) ^ (sig + delta) ≤ 1 / 2 := by
          have h2 : (1 / 2 : ℝ) ^ (sig + delta) ≤ (1 / 2 : ℝ) ^ 1 :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
          simpa using h2
        linarith
      exact mul_neg_of_pos_of_neg hpos hsign
    have hple : (1 / 2 : ℝ) ^ (sig + delta) ≤ 1 :=
      pow_le_one₀ (by norm_num) (by norm_num)
    have hp0 : 0 ≤ (1 / 2 : ℝ) ^ (sig + delta) := by positivity
    have hsecond : (1 / 2 : ℝ) ^ (sig + delta) *
        (betaCDEA c s a d delta sig - betaCDEA c s a d delta s)
        ≤ betaCDEA c s a d delta t - betaCDEA c s a d delta s := by
      have hdiff : betaCDEA c s a d delta sig - betaCDEA c s a d delta s
          ≤ betaCDEA c s a d delta t - betaCDEA c s a d delta s := by
        have := hmax sig hsig
        linarith
      calc (1 / 2 : ℝ) ^ (sig + delta) *
            (betaCDEA c s a d delta sig - betaCDEA c s a d delta s)
          ≤ (1 / 2 : ℝ) ^ (sig + delta) *
            (betaCDEA c s a d delta t - betaCDEA c s a d delta s) :=
            mul_le_mul_of_nonneg_left hdiff hp0
        _ ≤ betaCDEA c s a d delta t - betaCDEA c s a d delta s := by
            have hnn : 0 ≤ betaCDEA c s a d delta t - betaCDEA c s a d delta s := by
              linarith [hbase_le]
            nlinarith [mul_le_mul_of_nonneg_right hple hnn]
    linarith [hid, hfirst, hsecond]
  · -- EACD via monotonicity in delta.
    have hmono := eacd_diff_mono hc0 hc2 hsigr hsigk (Nat.le_succ delta)
    have hlt := (hwin sig hsig).2.2
    simp only [] at hmono
    linarith

end CollatzConjecture.CdeaWInclusion
