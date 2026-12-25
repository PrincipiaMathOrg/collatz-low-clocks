import Collatz.Community.Ledger.Row314SmallerPaths
import Mathlib.Tactic

set_option maxHeartbeats 400000

/- Gate density of the two_gate family.

The landed theorem `Row314SmallerPaths.two_gate` says every
`h = 4370 + 8192 * t` is `Covered` (paid through the SmallerPaths Book
with the two-gate certificate at clocks 11 and 15).  The family is the
single residue class `4370` modulo `8192`, so its density in `h` is
exactly `1 / 8192`: on every complete block of length `q * 8192` there
are exactly `q` members, and below any `N` there are at most
`N / 8192 + 1`.  This is the `two_gate` density input recorded in the
gate-coverage census (`n-f003ad7c79`, `n-6015fd662a`) for the Row314
residual; it does not by itself discharge the residual. -/
namespace CollatzConjecture.GateDensityTwoGate

/-- The two_gate members are exactly the residue class `4370` modulo
`8192`. -/
theorem mem_two_gate_iff {h : ℕ} :
    h % 8192 = 4370 ↔ ∃ t, h = 4370 + 8192 * t := by
  constructor
  · intro hm
    refine ⟨h / 8192, ?_⟩
    have hdecomp := (Nat.div_add_mod h 8192).symm
    rw [hm] at hdecomp
    omega
  · rintro ⟨t, rfl⟩
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by norm_num : 4370 < 8192)]

/-- Every member of the two_gate residue class is `Covered`, by the
landed `Row314SmallerPaths.two_gate`. -/
theorem covered_of_mem {h : ℕ} (hm : h % 8192 = 4370) :
    Row314SmallerPaths.Covered h := by
  obtain ⟨t, ht⟩ := mem_two_gate_iff.mp hm
  rw [ht]
  exact Row314SmallerPaths.two_gate t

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

/-- Exact count on complete blocks: the class `r mod M` meets
`range (q * M)` in exactly `q` points. -/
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

/-- The two_gate family has density exactly `1 / 8192`: on a complete
block of length `q * 8192` (`q > 0`) it has exactly `q` members. -/
theorem two_gate_count_blocks (q : ℕ) :
    (Finset.filter (fun h => h % 8192 = 4370) (Finset.range (q * 8192))).card = q :=
  cylinder_count_blocks (by norm_num) (by norm_num)

/-- Density form: the proportion of two_gate members inside
`range (q * 8192)` is exactly `1 / 8192`. -/
theorem two_gate_density (q : ℕ) (hq : 0 < q) :
    ((Finset.filter (fun h => h % 8192 = 4370)
      (Finset.range (q * 8192))).card : ℚ) / (q * 8192 : ℚ) = 1 / 8192 := by
  rw [two_gate_count_blocks q]
  have hq' : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hq)
  field_simp [hq']

/-- Integer form below every `N`: the number of two_gate members below
`N` is at most `N / 8192 + 1`. -/
theorem two_gate_count_le (N : ℕ) :
    (Finset.filter (fun h => h % 8192 = 4370) (Finset.range N)).card
      ≤ N / 8192 + 1 :=
  cylinder_count_le (by norm_num) (by norm_num)

/-- Integer form: `count * 8192 ≤ N + 8192` below every `N`. -/
theorem two_gate_count_mul_le (N : ℕ) :
    (Finset.filter (fun h => h % 8192 = 4370) (Finset.range N)).card * 8192
      ≤ N + 8192 := by
  have hle : (Finset.filter (fun h => h % 8192 = 4370) (Finset.range N)).card
      ≤ N / 8192 + 1 := two_gate_count_le N
  have hmul : (Finset.filter (fun h => h % 8192 = 4370) (Finset.range N)).card * 8192
      ≤ (N / 8192 + 1) * 8192 := Nat.mul_le_mul_right 8192 hle
  have hdiv : (N / 8192 + 1) * 8192 ≤ N + 8192 := by
    have h1 : N / 8192 * 8192 ≤ N := Nat.div_mul_le_self N _
    calc (N / 8192 + 1) * 8192
        = N / 8192 * 8192 + 8192 := by ring
      _ ≤ N + 8192 := Nat.add_le_add_right h1 _
  exact le_trans hmul hdiv

end CollatzConjecture.GateDensityTwoGate
