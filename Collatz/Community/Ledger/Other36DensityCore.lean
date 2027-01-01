import Collatz.Community.Ledger.Other36TransportCore

/- Other36 off-ray table (lean-613c470554b2), staged fourth slice.
   Density/open-count layer over the landed 36-ray transport core:
   a uniform per-ray mass bound gives average density at least that
   bound; open rays count as 36 minus certified rays; a CheapSix
   intersection has at most six rays; per-ray-and-point certificates
   transport pointwise. NOT established here: the concrete
   chart/price table, Shield/CheapSix intersections in situ,
   transported premises, or certified mass per ray.
   Collatz is not proved. -/

namespace CollatzConjecture.Other36DensityCore

open CollatzConjecture.Other36TransportCore

/-- Average certified density over the 36 rays. -/
theorem density_ge {mass : ℕ → ℚ} {m : ℚ}
    (h : ∀ r ∈ rays36, m ≤ mass r) :
    m ≤ (∑ r ∈ rays36, mass r) / 36 := by
  have h36 := mass_lower h
  rw [le_div_iff₀ (by norm_num : (0 : ℚ) < 36)]
  linarith

/-- Open rays are exactly the complement count. -/
theorem open_card {Cert : ℕ → Prop} [DecidablePred Cert] :
    (rays36.filter (fun r => ¬ Cert r)).card +
      (rays36.filter Cert).card = 36 := by
  have h := Finset.card_filter_add_card_filter_not (s := rays36) (p := Cert)
  rw [rays36_card] at h
  omega

/-- A CheapSix intersection contains at most six rays. -/
theorem cheapSix_inter_card_le {shield cheap : Finset ℕ}
    (hcheap : cheap.card ≤ 6) : (shield ∩ cheap).card ≤ 6 :=
  le_trans (Finset.card_le_card Finset.inter_subset_right) hcheap

/-- Per-ray-and-point certificates transport pointwise. -/
theorem transport_points {Cert : ℕ → ℕ → Prop} {transport : ℕ → ℕ}
    {points : ℕ → Finset ℕ}
    (hpres : ∀ r p, Cert r p → Cert (transport r) p)
    (hcert : ∀ r ∈ rays36, ∀ p ∈ points r, Cert r p) :
    ∀ r ∈ rays36, ∀ p ∈ points r, Cert (transport r) p :=
  fun r hr p hp => hpres r p (hcert r hr p hp)

/-- Total points over the table bound the certified point count:
    if every ray has at most `k` points there are at most `36k`. -/
theorem total_points_le {points : ℕ → Finset ℕ} {k : ℕ}
    (h : ∀ r ∈ rays36, (points r).card ≤ k) :
    ∑ r ∈ rays36, (points r).card ≤ 36 * k := by
  calc ∑ r ∈ rays36, (points r).card
      ≤ ∑ _r ∈ rays36, k := Finset.sum_le_sum h
    _ = 36 * k := by simp [rays36]

end CollatzConjecture.Other36DensityCore
