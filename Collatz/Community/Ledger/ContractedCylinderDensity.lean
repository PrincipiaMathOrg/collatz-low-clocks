import Collatz.Community.Ledger.Row314SeedContraction
import Mathlib.Tactic

set_option maxHeartbeats 1000000

/- Density bound for Contracted seed cylinders.

For a seed `a` and clocks `j k`, the Contracted cylinder is the residue
class `h ≡ a [MOD 2^(j+k)]` (landed `Row314SeedContraction.Contracted`
witnesses have the form `h = a + 2^(j+k) * t`). Its density is exactly
`2^-(j+k)` on complete blocks of length `2^(j+k)`, and at most
`N / 2^(j+k) + 1` elements lie below any `N`. Extra Loop and price
side conditions in `Contracted` only shrink the set, so the same bound
covers every Contracted seed cylinder. -/
namespace CollatzConjecture.ContractedCylinderDensity

open CollatzConjecture.Row314SeedContraction

/-- Every Contracted `h` lies in the seed cylinder of its witness:
`h = a + 2^(j+k) * t`, in particular `h ≡ a [MOD 2^(j+k)]`. -/
theorem contracted_subset_cylinder {W : ℕ → ℕ} {h : ℕ}
    (hc : Contracted W h) :
    ∃ a j k t : ℕ, h = a + 2 ^ (j + k) * t ∧ h % 2 ^ (j + k) = a % 2 ^ (j + k) := by
  obtain ⟨a, j, k, o, t, hh, -, -, -⟩ := hc
  refine ⟨a, j, k, t, hh, ?_⟩
  rw [hh]
  exact Nat.add_mul_mod_self_left a (2 ^ (j + k)) t

/-- The residue class `r` modulo `M` below `q * M` is exactly the image
of `range q` under `t ↦ r + M * t`, when `r < M`. -/
theorem cylinder_eq_image {M r q : ℕ} (hM : 0 < M) (hr : r < M) :
    Finset.filter (fun h => h % M = r) (Finset.range (q * M)) =
      (Finset.range q).image (fun t => r + M * t) := by
  ext h
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
  constructor
  · rintro ⟨hh, hmod⟩
    refine ⟨h / M, ?_, ?_⟩
    · exact (Nat.div_lt_iff_lt_mul hM).mpr hh
    · have hdecomp := (Nat.div_add_mod h M).symm
      rw [hmod] at hdecomp
      omega
  · rintro ⟨t, ht, rfl⟩
    constructor
    · have h3 : M + M * t ≤ q * M := by
        have hle : M * (t + 1) ≤ M * q := Nat.mul_le_mul_left M ht
        calc M + M * t = M * (t + 1) := by ring
          _ ≤ M * q := hle
          _ = q * M := Nat.mul_comm M q
      have h4 : r + M * t < M + M * t := Nat.add_lt_add_right hr _
      exact lt_of_lt_of_le h4 h3
    · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]

/-- Exact count on complete blocks: the cylinder `r mod M` meets
`range (q * M)` in exactly `q` points, so its density there is
`1 / M` (here `M = 2^(j+k)`, density `2^-(j+k)`). -/
theorem cylinder_count_blocks {M r q : ℕ} (hM : 0 < M) (hr : r < M) :
    (Finset.filter (fun h => h % M = r) (Finset.range (q * M))).card = q := by
  rw [cylinder_eq_image hM hr]
  have hinj : Function.Injective (fun t => r + M * t) := by
    intro s t hst
    have hst' : r + M * s = r + M * t := hst
    have h2 : M * s = M * t := by omega
    exact Nat.mul_left_cancel hM h2
  rw [Finset.card_image_of_injective _ hinj, Finset.card_range]

/-- General bound below any `N`: at most `N / M + 1` points of the
residue class `r mod M` lie in `range N`. -/
theorem cylinder_count_le {M r N : ℕ} (hM : 0 < M) (hr : r < M) :
    (Finset.filter (fun h => h % M = r) (Finset.range N)).card ≤ N / M + 1 := by
  have hsub : Finset.filter (fun h => h % M = r) (Finset.range N) ⊆
      (Finset.range (N / M + 1)).image (fun t => r + M * t) := by
    intro h hh
    simp only [Finset.mem_filter, Finset.mem_range] at hh
    simp only [Finset.mem_image, Finset.mem_range]
    refine ⟨h / M, ?_, ?_⟩
    · have hle : h / M ≤ N / M := Nat.div_le_div_right (le_of_lt hh.1)
      omega
    · have hdecomp := (Nat.div_add_mod h M).symm
      rw [hh.2] at hdecomp
      omega
  calc (Finset.filter (fun h => h % M = r) (Finset.range N)).card
      ≤ ((Finset.range (N / M + 1)).image (fun t => r + M * t)).card :=
        Finset.card_le_card hsub
    _ ≤ (Finset.range (N / M + 1)).card := Finset.card_image_le
    _ = N / M + 1 := Finset.card_range _

/-- The density bound, in rational form on complete blocks: for
`q > 0`, the proportion of the Contracted seed cylinder
`a mod 2^(j+k)` inside `range (q * 2^(j+k))` is at most `2^-(j+k)`
(in fact exactly equal). -/
theorem contracted_cylinder_density_le (a j k q : ℕ) (hq : 0 < q) :
    ((Finset.filter (fun h => h % 2 ^ (j + k) = a % 2 ^ (j + k))
      (Finset.range (q * 2 ^ (j + k)))).card : ℚ) / (q * 2 ^ (j + k) : ℚ)
      ≤ 1 / (2 ^ (j + k) : ℚ) := by
  have hM : (0 : ℕ) < 2 ^ (j + k) := by positivity
  have hr : a % 2 ^ (j + k) < 2 ^ (j + k) := Nat.mod_lt _ hM
  rw [cylinder_count_blocks hM hr]
  have hq' : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hq)
  have h2 : (2 : ℚ) ^ (j + k) ≠ 0 := pow_ne_zero _ two_ne_zero
  have heq : (q : ℚ) / ((q : ℚ) * 2 ^ (j + k)) = 1 / ((2 : ℚ) ^ (j + k)) := by
    field_simp [hq', h2]
  exact le_of_eq heq

/-- Integer form valid below every `N`: the number of points of the
Contracted seed cylinder `a mod 2^(j+k)` below `N` satisfies
`count * 2^(j+k) ≤ N + 2^(j+k)`, i.e. density at most
`2^-(j+k) + 1/N` in the usual finite-range sense. -/
theorem contracted_cylinder_count_mul_le (a j k N : ℕ) :
    (Finset.filter (fun h => h % 2 ^ (j + k) = a % 2 ^ (j + k))
      (Finset.range N)).card * 2 ^ (j + k) ≤ N + 2 ^ (j + k) := by
  have hM : (0 : ℕ) < 2 ^ (j + k) := by positivity
  have hr : a % 2 ^ (j + k) < 2 ^ (j + k) := Nat.mod_lt _ hM
  have hle : (Finset.filter (fun h => h % 2 ^ (j + k) = a % 2 ^ (j + k))
      (Finset.range N)).card ≤ N / 2 ^ (j + k) + 1 :=
    cylinder_count_le hM hr
  have hmul : (Finset.filter (fun h => h % 2 ^ (j + k) = a % 2 ^ (j + k))
      (Finset.range N)).card * 2 ^ (j + k)
      ≤ (N / 2 ^ (j + k) + 1) * 2 ^ (j + k) :=
    Nat.mul_le_mul_right (2 ^ (j + k)) hle
  -- (N / M + 1) * M ≤ N + M
  have hdiv : (N / 2 ^ (j + k) + 1) * 2 ^ (j + k) ≤ N + 2 ^ (j + k) := by
    have h1 : N / 2 ^ (j + k) * 2 ^ (j + k) ≤ N := Nat.div_mul_le_self N _
    calc (N / 2 ^ (j + k) + 1) * 2 ^ (j + k)
        = N / 2 ^ (j + k) * 2 ^ (j + k) + 2 ^ (j + k) := by ring
      _ ≤ N + 2 ^ (j + k) := Nat.add_le_add_right h1 _
  exact le_trans hmul hdiv

end CollatzConjecture.ContractedCylinderDensity
