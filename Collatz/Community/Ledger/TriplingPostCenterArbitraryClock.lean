import Collatz.Community.Ledger.TriplingPostCenterLeadingConstant

/-!
# Physical comparison at an arbitrary clock

Part lean-98818c6f28f8. Generalizes `TriplingPostCenterLeadingConstant.physical_comparison`
(fixed clock bracket `[3/2, 9/2]`) to any clock.

* `lower_at`, `upper_at`: the one-sided comparisons at clocks `a > 0`, `b ≥ 0`.
* `physical_limit`: if the raw clock is `≥ α τ` for all `α < c` and `≤ β τ` for all `β > c`
  (tails up to `o(n^{-1/2})`), then `√n q_n → √c · √(2/π) · A`. With `c = 2` this turns the
  equidistribution hypothesis (EQ) of n-1d82a7f9cf into the exact constant `2A/√π`.
* `physical_upper`: with only the upper comparison for `β > b`, every `c' > √b √(2/π) A`
  eventually exceeds `√n q_n`; with `b = 4` this is the form of the paper bound
  `limsup √n q_n < 46.47` of n-1d82a7f9cf (given its clock hypotheses and `A < 29.116`).
* `physical_lower`: the matching lower one-sided version.

The random-walk and clock estimates enter only as explicit hypotheses, as in the parent file.
-/

namespace CollatzConjecture.TriplingPostCenterArbitraryClock
open Filter Topology Finset TriplingPostCenterLeadingConstant

/-- Lower comparison at an arbitrary clock `a > 0`: if the raw tail dominates the mismatch
tail at `⌈n/α⌉` up to `o(n^{-1/2})` for every `α < a`, then every constant below `√a·L`
is eventually below `√n q_n`. -/
theorem lower_at {q u : ℕ → ℝ} {L a : ℝ} (ha : 0 < a)
    (hu : Tendsto (fun m : ℕ => √(m : ℝ) * u m) atTop (𝓝 L))
    (hlow : ∀ α : ℝ, 0 < α → α < a → ∃ err : ℕ → ℝ,
      Tendsto (fun n : ℕ => √(n : ℝ) * err n) atTop (𝓝 0) ∧
      ∀ᶠ n : ℕ in atTop, u ⌈(n : ℝ) / α⌉₊ - err n ≤ q n)
    {c : ℝ} (hc : c < √a * L) :
    ∀ᶠ n : ℕ in atTop, c < √(n : ℝ) * q n := by
  have hcont : Tendsto (fun α : ℝ => √α * L) (𝓝[<] a) (𝓝 (√a * L)) :=
    ((Real.continuous_sqrt.tendsto _).mul tendsto_const_nhds).mono_left nhdsWithin_le_nhds
  have hpos : ∀ᶠ α in 𝓝[<] a, 0 < α :=
    (lt_mem_nhds ha).filter_mono nhdsWithin_le_nhds
  have hlt : ∀ᶠ α in 𝓝[<] a, α < a := self_mem_nhdsWithin
  obtain ⟨α, hcα, hα0, hα1⟩ := ((hcont.eventually (lt_mem_nhds hc)).and (hpos.and hlt)).exists
  obtain ⟨err, herr, hq⟩ := hlow α hα0 hα1
  have hx : Tendsto (fun n : ℕ => (n : ℝ) / α) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_div_const hα0
  have hlim : Tendsto (fun n : ℕ => √(n : ℝ) * u ⌈(n : ℝ) / α⌉₊ - √(n : ℝ) * err n) atTop
      (𝓝 (√α * L - 0)) :=
    (tendsto_sqrt_mul_comp hu (tendsto_nat_ceil_atTop.comp hx) (tendsto_div_ceil hα0)).sub herr
  rw [sub_zero] at hlim
  filter_upwards [hlim.eventually (lt_mem_nhds hcα), hq] with n h1 h2
  have h3 : √(n : ℝ) * (u ⌈(n : ℝ) / α⌉₊ - err n) ≤ √(n : ℝ) * q n :=
    mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _)
  rw [mul_sub] at h3
  linarith

/-- Upper comparison at an arbitrary clock `b ≥ 0`: if the raw tail is dominated by the
mismatch tail at `⌊n/β⌋` up to `o(n^{-1/2})` for every `β > b`, then every constant above
`√b·L` is eventually above `√n q_n`. -/
theorem upper_at {q u : ℕ → ℝ} {L b : ℝ} (hb : 0 ≤ b)
    (hu : Tendsto (fun m : ℕ => √(m : ℝ) * u m) atTop (𝓝 L))
    (hup : ∀ β : ℝ, b < β → ∃ err : ℕ → ℝ,
      Tendsto (fun n : ℕ => √(n : ℝ) * err n) atTop (𝓝 0) ∧
      ∀ᶠ n : ℕ in atTop, q n ≤ u ⌊(n : ℝ) / β⌋₊ + err n)
    {c : ℝ} (hc : √b * L < c) :
    ∀ᶠ n : ℕ in atTop, √(n : ℝ) * q n < c := by
  have hcont : Tendsto (fun β : ℝ => √β * L) (𝓝[>] b) (𝓝 (√b * L)) :=
    ((Real.continuous_sqrt.tendsto _).mul tendsto_const_nhds).mono_left nhdsWithin_le_nhds
  have hgt : ∀ᶠ β in 𝓝[>] b, b < β := self_mem_nhdsWithin
  obtain ⟨β, hcβ, hβ⟩ := ((hcont.eventually (gt_mem_nhds hc)).and hgt).exists
  have hβ0 : 0 < β := by linarith
  obtain ⟨err, herr, hq⟩ := hup β hβ
  have hx : Tendsto (fun n : ℕ => (n : ℝ) / β) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_div_const hβ0
  have hlim : Tendsto (fun n : ℕ => √(n : ℝ) * u ⌊(n : ℝ) / β⌋₊ + √(n : ℝ) * err n) atTop
      (𝓝 (√β * L + 0)) :=
    (tendsto_sqrt_mul_comp hu (tendsto_nat_floor_atTop.comp hx) (tendsto_div_floor hβ0)).add herr
  rw [add_zero] at hlim
  filter_upwards [hlim.eventually (gt_mem_nhds hcβ), hq] with n h1 h2
  have h3 : √(n : ℝ) * q n ≤ √(n : ℝ) * (u ⌊(n : ℝ) / β⌋₊ + err n) :=
    mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _)
  rw [mul_add] at h3
  linarith

/-- **Physical comparison at an arbitrary clock `c > 0`.** If the raw clock is, up to tail
errors `o(n^{-1/2})`, at least `α·τ` for every `α < c` and at most `β·τ` for every `β > c`,
then `√n q_n → √c · √(2/π) · A`. -/
theorem physical_limit {q u : ℕ → ℝ} {A c : ℝ} (hc : 0 < c) (hu : Antitone u)
    (hu0 : ∀ m, 0 ≤ u m)
    (hsum : Tendsto (fun M : ℕ => (∑ j ∈ range M, u j) / √(M : ℝ)) atTop
      (𝓝 (2 * (√(2 / Real.pi) * A))))
    (hlow : ∀ α : ℝ, 0 < α → α < c → ∃ err : ℕ → ℝ,
      Tendsto (fun n : ℕ => √(n : ℝ) * err n) atTop (𝓝 0) ∧
      ∀ᶠ n : ℕ in atTop, u ⌈(n : ℝ) / α⌉₊ - err n ≤ q n)
    (hup : ∀ β : ℝ, c < β → ∃ err : ℕ → ℝ,
      Tendsto (fun n : ℕ => √(n : ℝ) * err n) atTop (𝓝 0) ∧
      ∀ᶠ n : ℕ in atTop, q n ≤ u ⌊(n : ℝ) / β⌋₊ + err n) :
    Tendsto (fun n : ℕ => √(n : ℝ) * q n) atTop (𝓝 (√c * (√(2 / Real.pi) * A))) := by
  have hL := embedded_constant hu hu0 hsum
  exact tendsto_order.2 ⟨fun x hx => lower_at hc hL hlow hx,
    fun y hy => upper_at hc.le hL hup hy⟩

/-- **One-sided version.** With only the upper clock comparison for `β > b`:
every `c' > √b · √(2/π) · A` eventually exceeds `√n q_n` (i.e. `limsup √n q_n ≤ √b √(2/π) A`).
With `b = 4` this is the form of the paper bound `limsup < 46.47` of n-1d82a7f9cf. -/
theorem physical_upper {q u : ℕ → ℝ} {A b : ℝ} (hb : 0 ≤ b) (hu : Antitone u)
    (hu0 : ∀ m, 0 ≤ u m)
    (hsum : Tendsto (fun M : ℕ => (∑ j ∈ range M, u j) / √(M : ℝ)) atTop
      (𝓝 (2 * (√(2 / Real.pi) * A))))
    (hup : ∀ β : ℝ, b < β → ∃ err : ℕ → ℝ,
      Tendsto (fun n : ℕ => √(n : ℝ) * err n) atTop (𝓝 0) ∧
      ∀ᶠ n : ℕ in atTop, q n ≤ u ⌊(n : ℝ) / β⌋₊ + err n) :
    ∀ c' > √b * (√(2 / Real.pi) * A), ∀ᶠ n : ℕ in atTop, √(n : ℝ) * q n < c' :=
  fun _ hc' => upper_at hb (embedded_constant hu hu0 hsum) hup hc'

/-- One-sided lower version: with only the lower clock comparison for `α < a`, every
`c' < √a · √(2/π) · A` is eventually below `√n q_n`. -/
theorem physical_lower {q u : ℕ → ℝ} {A a : ℝ} (ha : 0 < a) (hu : Antitone u)
    (hu0 : ∀ m, 0 ≤ u m)
    (hsum : Tendsto (fun M : ℕ => (∑ j ∈ range M, u j) / √(M : ℝ)) atTop
      (𝓝 (2 * (√(2 / Real.pi) * A))))
    (hlow : ∀ α : ℝ, 0 < α → α < a → ∃ err : ℕ → ℝ,
      Tendsto (fun n : ℕ => √(n : ℝ) * err n) atTop (𝓝 0) ∧
      ∀ᶠ n : ℕ in atTop, u ⌈(n : ℝ) / α⌉₊ - err n ≤ q n) :
    ∀ c' < √a * (√(2 / Real.pi) * A), ∀ᶠ n : ℕ in atTop, c' < √(n : ℝ) * q n :=
  fun _ hc' => lower_at ha (embedded_constant hu hu0 hsum) hlow hc'
#print axioms lower_at
#print axioms upper_at
#print axioms physical_limit
#print axioms physical_upper
#print axioms physical_lower
end CollatzConjecture.TriplingPostCenterArbitraryClock
