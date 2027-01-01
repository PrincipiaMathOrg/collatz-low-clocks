import Mathlib.Tactic

/-!
# Covering density / Markov bound (abstract finite version)

Part `lean-a882267887e3`.

If a finite family of helper sets covers every `w` in a finite
window `W`, then the sum of their cardinalities is at least `|W|`,
so the sum of their densities in `W` is at least `1`.  In
particular, if each helper density is at most `c i` (for instance
`c i = gcd(Y, β i) / β i` in the residue-class application), then
`1 ≤ ∑ i, c i`: a helper covered at every `w` needs total density
at least one.  This is the finite expectation/Markov step.
-/

namespace CollatzConjecture.CoveringDensityMarkov

open Finset

variable {α ι : Type*} [DecidableEq α]

/-- Cardinality form: a finite cover has total size at least the
window. -/
theorem card_le_sum_card {W : Finset α} {s : Finset ι}
    {A : ι → Finset α}
    (hcover : ∀ w ∈ W, ∃ i ∈ s, w ∈ A i) :
    W.card ≤ ∑ i ∈ s, (A i ∩ W).card := by
  have hsub : W ⊆ s.biUnion (fun i => A i ∩ W) := by
    intro w hw
    obtain ⟨i, hi, hwi⟩ := hcover w hw
    exact mem_biUnion.mpr ⟨i, hi, mem_inter.mpr ⟨hwi, hw⟩⟩
  calc W.card ≤ (s.biUnion (fun i => A i ∩ W)).card :=
        card_le_card hsub
    _ ≤ ∑ i ∈ s, (A i ∩ W).card := card_biUnion_le

/-- Density form: densities of a finite cover sum to at least `1`. -/
theorem one_le_sum_density {W : Finset α} {s : Finset ι}
    {A : ι → Finset α} (hW : 0 < W.card)
    (hcover : ∀ w ∈ W, ∃ i ∈ s, w ∈ A i) :
    (1 : ℚ) ≤ ∑ i ∈ s, ((A i ∩ W).card : ℚ) / (W.card : ℚ) := by
  have h := card_le_sum_card hcover
  have hW' : (0 : ℚ) < W.card := by exact_mod_cast hW
  rw [← Finset.sum_div]
  rw [le_div_iff₀ hW']
  have h' : (W.card : ℚ) ≤ ∑ i ∈ s, ((A i ∩ W).card : ℚ) := by
    exact_mod_cast h
  simpa using h'

/-- Markov/expectation corollary: if each helper density is at most
`c i`, then `1 ≤ ∑ i, c i`.  With `c i = gcd(Y, β i) / β i` this is
the stated necessary condition. -/
theorem one_le_sum_of_density_le {W : Finset α} {s : Finset ι}
    {A : ι → Finset α} {c : ι → ℚ} (hW : 0 < W.card)
    (hcover : ∀ w ∈ W, ∃ i ∈ s, w ∈ A i)
    (hdens : ∀ i ∈ s, ((A i ∩ W).card : ℚ) / W.card ≤ c i) :
    (1 : ℚ) ≤ ∑ i ∈ s, c i :=
  le_trans (one_le_sum_density hW hcover)
    (Finset.sum_le_sum hdens)

/-- Expectation form: if every `w ∈ W` has total weight at least
`1` from the helpers, the average total weight is at least `1`. -/
theorem one_le_average {W : Finset α} {s : Finset ι}
    {f : ι → α → ℚ} (hW : 0 < W.card)
    (hf : ∀ i w, 0 ≤ f i w)
    (hcover : ∀ w ∈ W, (1 : ℚ) ≤ ∑ i ∈ s, f i w) :
    (1 : ℚ) ≤ (∑ i ∈ s, ∑ w ∈ W, f i w) / W.card := by
  have hW' : (0 : ℚ) < W.card := by exact_mod_cast hW
  rw [le_div_iff₀ hW']
  have h1 : (W.card : ℚ) = ∑ _w ∈ W, (1 : ℚ) := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [h1, Finset.sum_comm]
  simpa using Finset.sum_le_sum hcover

#print axioms card_le_sum_card
#print axioms one_le_sum_density
#print axioms one_le_sum_of_density_le
#print axioms one_le_average

end CollatzConjecture.CoveringDensityMarkov
