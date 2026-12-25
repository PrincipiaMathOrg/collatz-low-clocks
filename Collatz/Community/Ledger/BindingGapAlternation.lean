import Mathlib.Tactic

set_option maxRecDepth 10000

/-!
# Binding gap-alternation / cumsum / A-strata / recip-width / cover

Abstract finite algebra for `c(s,A) = 25*A - 549*s/100`, `s in [8,25]`,
`A in [0,s]`, `R = 1049/40`, binding `|c| <= R` (38 pairs).
Integer-scaled exact computations; covering numbers are for intervals
of length L (scaled by 800) covering the scaled binding values, proved
by explicit greedy witnesses (upper) and separated-witness injection
(lower). Coverage/persistence/Gamma NOT established; consumer
lean-647421c29819.
-/

namespace BindingGapAlternation

@[reducible] def c100 (p : ℕ × ℕ) : ℤ := 2500 * p.2 - 549 * p.1

@[reducible] def allPairs : List (ℕ × ℕ) :=
  (List.range 18).flatMap fun i =>
    let s := i + 8
    (List.range (s + 1)).map fun A => (s, A)

@[reducible] def bindingPairs : List (ℕ × ℕ) :=
  allPairs.filter fun p => |c100 p| ≤ 2622

theorem binding_length : bindingPairs.length = 38 := by decide

/-- Binding pairs sorted by c value. -/
@[reducible] def sortedPairs : List (ℕ × ℕ) := [(9, 1), (18, 3), (13, 2), (22, 4), (8, 1), (17, 3), (12, 2), (21, 4), (16, 3), (25, 5), (11, 2), (20, 4), (15, 3), (24, 5), (10, 2), (19, 4), (14, 3), (23, 5), (9, 2), (18, 4), (13, 3), (22, 5), (8, 2), (17, 4), (12, 3), (21, 5), (16, 4), (25, 6), (11, 3), (20, 5), (15, 4), (24, 6), (10, 3), (19, 5), (14, 4), (23, 6), (9, 3), (18, 5)]
@[reducible] def sortedC100 : List ℤ := [-2441, -2382, -2137, -2078, -1892, -1833, -1588, -1529, -1284, -1225, -1039, -980, -735, -676, -490, -431, -186, -127, 59, 118, 363, 422, 608, 667, 912, 971, 1216, 1275, 1461, 1520, 1765, 1824, 2010, 2069, 2314, 2373, 2559, 2618]

theorem sortedPairs_perm : sortedPairs.Perm bindingPairs := by decide
theorem sortedC100_eq : sortedPairs.map c100 = sortedC100 := by decide
theorem sortedC100_sorted : sortedC100.Pairwise (· ≤ ·) := by decide

@[reducible] def gaps100 : List ℤ :=
  (sortedC100.zip sortedC100.tail).map fun q => q.2 - q.1

/-- Gaps strictly alternate: even-position gaps all 59 (=59/100),
odd-position gaps 245 (=49/20) x10 and 186 (=93/50) x8. -/
theorem gap_alternation :
    ∀ i ∈ List.range 37,
      (i % 2 = 0 → gaps100[i]? = some 59)
        ∧ (i % 2 = 1 → gaps100[i]? = some 245 ∨ gaps100[i]? = some 186) := by
  decide

theorem gap_counts :
    (gaps100.filter (· = 59)).length = 19
      ∧ (gaps100.filter (· = 245)).length = 10
      ∧ (gaps100.filter (· = 186)).length = 8 := by decide

/-- Sorted consecutive pairs (C[2k], C[2k+1]) have (ds, dA) = (9, 2). -/
theorem pair_steps :
    ∀ k ∈ List.range 19,
      sortedPairs[2 * k]? = some (sortedPairs[2 * k]!.1, sortedPairs[2 * k]!.2)
        ∧ sortedPairs[2 * k + 1]!.1 = sortedPairs[2 * k]!.1 + 9
        ∧ sortedPairs[2 * k + 1]!.2 = sortedPairs[2 * k]!.2 + 2 := by
  decide

/-- Prefix sums of sorted c100. -/
@[reducible] def prefix100 : List ℤ := sortedC100.scanl (· + ·) 0 |>.tail

theorem cumsum_facts :
    prefix100.length = 38
      ∧ prefix100[17]? = some (-23053)
      ∧ (∀ x ∈ prefix100, -23053 ≤ x)
      ∧ (prefix100.filter (· < 0)).length = 36
      ∧ prefix100[36]? = some 1453
      ∧ prefix100[37]? = some 4071
      ∧ prefix100[18]? = some (-22994) := by decide

/-- A-strata A=1..6: counts, s-ranges (min/max), c100 sums
(means = sum/(100*count): -4333/200, -1529/200, 177/200, 59/50,
1393/200, 456/25), sign splits. -/
theorem a_strata :
    ∀ A ∈ [1, 2, 3, 4, 5, 6],
      ((bindingPairs.filter fun p => p.2 = A).length,
        ((bindingPairs.filter fun p => p.2 = A).map c100).sum,
        (bindingPairs.filter fun p => p.2 = A ∧ 0 < c100 p).length,
        (bindingPairs.filter fun p => p.2 = A ∧ c100 p < 0).length)
      ∈ [(2, -4333, 0, 2), (6, -4587, 2, 4), (10, 885, 5, 5),
         (9, 1062, 5, 4), (8, 5572, 5, 3), (3, 5472, 3, 0)] := by
  decide

theorem a_strata_ranges :
    (bindingPairs.filter fun p => p.2 = 1).map Prod.fst = [8, 9]
      ∧ (bindingPairs.filter fun p => p.2 = 2).map Prod.fst = [8, 9, 10, 11, 12, 13]
      ∧ (bindingPairs.filter fun p => p.2 = 3).map Prod.fst
          = [9, 10, 11, 12, 13, 14, 15, 16, 17, 18]
      ∧ (bindingPairs.filter fun p => p.2 = 4).map Prod.fst
          = [14, 15, 16, 17, 18, 19, 20, 21, 22]
      ∧ (bindingPairs.filter fun p => p.2 = 5).map Prod.fst
          = [18, 19, 20, 21, 22, 23, 24, 25]
      ∧ (bindingPairs.filter fun p => p.2 = 6).map Prod.fst = [23, 24, 25] := by
  decide

/-- Widths scaled by 200. -/
@[reducible] def wStart200 (p : ℕ × ℕ) : ℤ := min 5245 (5245 - 2 * c100 p)
@[reducible] def wLand200 (p : ℕ × ℕ) : ℤ := min 5245 (5245 + 2 * c100 p)

theorem recip_width_bounds :
    53 / 2 < (bindingPairs.map fun p => (200 : ℚ) / (wStart200 p : ℚ)).sum
      ∧ (bindingPairs.map fun p => (200 : ℚ) / (wStart200 p : ℚ)).sum < 133 / 5
      ∧ 31 / 10 < (bindingPairs.map fun p => (200 : ℚ) / (wLand200 p : ℚ)).sum
      ∧ (bindingPairs.map fun p => (200 : ℚ) / (wLand200 p : ℚ)).sum < 16 / 5 := by
  rw [show bindingPairs = [(8, 1), (8, 2), (9, 1), (9, 2), (9, 3), (10, 2), (10, 3), (11, 2), (11, 3), (12, 2), (12, 3), (13, 2), (13, 3), (14, 3), (14, 4), (15, 3), (15, 4), (16, 3), (16, 4), (17, 3), (17, 4), (18, 3), (18, 4), (18, 5), (19, 4), (19, 5), (20, 4), (20, 5), (21, 4), (21, 5), (22, 4), (22, 5), (23, 5), (23, 6), (24, 5), (24, 6), (25, 5), (25, 6)] from by decide]
  norm_num [wStart200, wLand200, c100]

theorem recip_max_term :
    (∀ x ∈ (bindingPairs.map fun p => (200 : ℚ) / (wStart200 p : ℚ)), x ≤ 200 / 9)
      ∧ (200 / 9 : ℚ) ∈ (bindingPairs.map fun p => (200 : ℚ) / (wStart200 p : ℚ))
      ∧ 5 / 6 < (200 / 9 : ℚ)
          / (bindingPairs.map fun p => (200 : ℚ) / (wStart200 p : ℚ)).sum := by
  refine ⟨?_, ?_, ?_⟩
  · rw [show bindingPairs = [(8, 1), (8, 2), (9, 1), (9, 2), (9, 3), (10, 2), (10, 3), (11, 2), (11, 3), (12, 2), (12, 3), (13, 2), (13, 3), (14, 3), (14, 4), (15, 3), (15, 4), (16, 3), (16, 4), (17, 3), (17, 4), (18, 3), (18, 4), (18, 5), (19, 4), (19, 5), (20, 4), (20, 5), (21, 4), (21, 5), (22, 4), (22, 5), (23, 5), (23, 6), (24, 5), (24, 6), (25, 5), (25, 6)] from by decide]
    norm_num [wStart200, c100]
  · rw [show bindingPairs = [(8, 1), (8, 2), (9, 1), (9, 2), (9, 3), (10, 2), (10, 3), (11, 2), (11, 3), (12, 2), (12, 3), (13, 2), (13, 3), (14, 3), (14, 4), (15, 3), (15, 4), (16, 3), (16, 4), (17, 3), (17, 4), (18, 3), (18, 4), (18, 5), (19, 4), (19, 5), (20, 4), (20, 5), (21, 4), (21, 5), (22, 4), (22, 5), (23, 5), (23, 6), (24, 5), (24, 6), (25, 5), (25, 6)] from by decide]
    norm_num [wStart200, c100]
  · have hlt := recip_width_bounds.2.1
    have hpos : (0:ℚ) < (bindingPairs.map fun p => (200 : ℚ) / (wStart200 p : ℚ)).sum := by
      linarith [recip_width_bounds.1]
    rw [lt_div_iff₀ hpos]
    linarith

/-- Harmonic means of widths: start < 3/2, landing > 12. -/
theorem harmonic_means :
    38 / (bindingPairs.map fun p => (200 : ℚ) / (wStart200 p : ℚ)).sum < 3 / 2
      ∧ 12 < 38 / (bindingPairs.map fun p => (200 : ℚ) / (wLand200 p : ℚ)).sum := by
  constructor
  · have h := recip_width_bounds.1
    have hpos : (0:ℚ) < (bindingPairs.map fun p => (200 : ℚ) / (wStart200 p : ℚ)).sum := by
      linarith
    rw [div_lt_iff₀ hpos]; linarith
  · have hlt : (bindingPairs.map fun p => (200 : ℚ) / (wLand200 p : ℚ)).sum < 19 / 6 := by
      rw [show bindingPairs = [(8, 1), (8, 2), (9, 1), (9, 2), (9, 3), (10, 2), (10, 3), (11, 2), (11, 3), (12, 2), (12, 3), (13, 2), (13, 3), (14, 3), (14, 4), (15, 3), (15, 4), (16, 3), (16, 4), (17, 3), (17, 4), (18, 3), (18, 4), (18, 5), (19, 4), (19, 5), (20, 4), (20, 5), (21, 4), (21, 5), (22, 4), (22, 5), (23, 5), (23, 6), (24, 5), (24, 6), (25, 5), (25, 6)] from by decide]
      norm_num [wLand200, c100]
    have hpos : (0:ℚ) < (bindingPairs.map fun p => (200 : ℚ) / (wLand200 p : ℚ)).sum := by
      linarith [recip_width_bounds.2.2.1]
    rw [lt_div_iff₀ hpos]; linarith

/-- Scaled binding values (x800) for covering. -/
@[reducible] def sortedC800 : List ℤ := [-19528, -19056, -17096, -16624, -15136, -14664, -12704, -12232, -10272, -9800, -8312, -7840, -5880, -5408, -3920, -3448, -1488, -1016, 472, 944, 2904, 3376, 4864, 5336, 7296, 7768, 9728, 10200, 11688, 12160, 14120, 14592, 16080, 16552, 18512, 18984, 20472, 20944]

/-- `IsCover L n`: n intervals of length L (left endpoints a i) cover
all scaled binding values. -/
def IsCover (L : ℤ) (n : ℕ) : Prop :=
  ∃ a : Fin n → ℤ, ∀ c ∈ sortedC800, ∃ i, a i ≤ c ∧ c ≤ a i + L

/-- Covering number from a separated witness list W: W intervals cover
(upper), and any cover needs at least |W| intervals (injection: one
interval contains at most one separated witness). -/
theorem cover_eq_of_witness (L : ℤ) (W : List ℤ)
    (hsub : ∀ w ∈ W, w ∈ sortedC800)
    (hsep : ∀ x ∈ W, ∀ y ∈ W, x < y → L < y - x)
    (hcov : ∀ c ∈ sortedC800, ∃ w ∈ W, w ≤ c ∧ c ≤ w + L)
    (hnd : W.Nodup) :
    IsCover L W.length ∧ ∀ m, IsCover L m → W.length ≤ m := by
  constructor
  · refine ⟨fun i => W.get i, fun c hc => ?_⟩
    obtain ⟨w, hw, h1, h2⟩ := hcov c hc
    obtain ⟨i, hi⟩ := List.get_of_mem hw
    exact ⟨i, by show W.get i ≤ c; rw [hi]; exact h1, by show c ≤ W.get i + L; rw [hi]; exact h2⟩
  · intro m ⟨a, ha⟩
    have key : ∀ w ∈ W, ∃ i : Fin m, a i ≤ w ∧ w ≤ a i + L :=
      fun w hw => ha w (hsub w hw)
    choose f hf1 hf2 using key
    have hinj : Function.Injective (fun w : {w // w ∈ W} => f w.1 w.2) := by
      intro x y hxy
      by_contra hne
      have hxy' : x.1 ≠ y.1 := fun h => hne (Subtype.ext h)
      rcases lt_or_gt_of_ne hxy' with hlt | hgt
      · have hsep' := hsep x.1 x.2 y.1 y.2 hlt
        have hx := hf1 x.1 x.2
        have hy := hf2 y.1 y.2
        have hxy2 : f x.1 x.2 = f y.1 y.2 := hxy
        rw [hxy2] at hx
        linarith
      · have hsep' := hsep y.1 y.2 x.1 x.2 hgt
        have hy := hf1 y.1 y.2
        have hx := hf2 x.1 x.2
        have hxy2 : f x.1 x.2 = f y.1 y.2 := hxy
        rw [← hxy2] at hy
        linarith
    have hcard := Fintype.card_le_of_injective _ hinj
    rw [Fintype.card_fin] at hcard
    have hlen : Fintype.card {w // w ∈ W} = W.length := by
      have e : {w // w ∈ W} ≃ {w // w ∈ W.toFinset} :=
        Equiv.subtypeEquivRight (fun w : ℤ => (List.mem_toFinset (a := w) (l := W)).symm)
      rw [Fintype.card_congr e]
      simpa [List.toFinset_card_of_nodup hnd] using Fintype.card_coe W.toFinset
    omega

/-- Covering numbers for L = 1/2, 59/100, 1, 2, 49/20, 3, 5, R/2, R
(scaled by 800: 400, 472, 800, 1600, 1960, 2400, 4000, 10490, 20980):
38, 19, 19, 19, 15, 15, 10, 4, 2. -/
theorem cover_0 : IsCover 400 38 ∧ ∀ m, IsCover 400 m → 38 ≤ m :=
  cover_eq_of_witness 400 [-19528, -19056, -17096, -16624, -15136, -14664, -12704, -12232, -10272, -9800, -8312, -7840, -5880, -5408, -3920, -3448, -1488, -1016, 472, 944, 2904, 3376, 4864, 5336, 7296, 7768, 9728, 10200, 11688, 12160, 14120, 14592, 16080, 16552, 18512, 18984, 20472, 20944] (by decide) (by decide) (by decide) (by decide)
theorem cover_1 : IsCover 472 19 ∧ ∀ m, IsCover 472 m → 19 ≤ m :=
  cover_eq_of_witness 472 [-19528, -17096, -15136, -12704, -10272, -8312, -5880, -3920, -1488, 472, 2904, 4864, 7296, 9728, 11688, 14120, 16080, 18512, 20472] (by decide) (by decide) (by decide) (by decide)
theorem cover_2 : IsCover 800 19 ∧ ∀ m, IsCover 800 m → 19 ≤ m :=
  cover_eq_of_witness 800 [-19528, -17096, -15136, -12704, -10272, -8312, -5880, -3920, -1488, 472, 2904, 4864, 7296, 9728, 11688, 14120, 16080, 18512, 20472] (by decide) (by decide) (by decide) (by decide)
theorem cover_3 : IsCover 1600 19 ∧ ∀ m, IsCover 1600 m → 19 ≤ m :=
  cover_eq_of_witness 1600 [-19528, -17096, -15136, -12704, -10272, -8312, -5880, -3920, -1488, 472, 2904, 4864, 7296, 9728, 11688, 14120, 16080, 18512, 20472] (by decide) (by decide) (by decide) (by decide)
theorem cover_4 : IsCover 1960 15 ∧ ∀ m, IsCover 1960 m → 15 ≤ m :=
  cover_eq_of_witness 1960 [-19528, -17096, -14664, -12232, -9800, -5880, -3448, -1016, 2904, 5336, 7768, 10200, 14120, 16552, 18984] (by decide) (by decide) (by decide) (by decide)
theorem cover_5 : IsCover 2400 15 ∧ ∀ m, IsCover 2400 m → 15 ≤ m :=
  cover_eq_of_witness 2400 [-19528, -17096, -14664, -12232, -9800, -5880, -3448, -1016, 2904, 5336, 7768, 10200, 14120, 16552, 18984] (by decide) (by decide) (by decide) (by decide)
theorem cover_6 : IsCover 4000 10 ∧ ∀ m, IsCover 4000 m → 10 ≤ m :=
  cover_eq_of_witness 4000 [-19528, -15136, -10272, -5880, -1488, 2904, 7296, 11688, 16080, 20472] (by decide) (by decide) (by decide) (by decide)
theorem cover_7 : IsCover 10490 4 ∧ ∀ m, IsCover 10490 m → 4 ≤ m :=
  cover_eq_of_witness 10490 [-19528, -8312, 2904, 14120] (by decide) (by decide) (by decide) (by decide)
theorem cover_8 : IsCover 20980 2 ∧ ∀ m, IsCover 20980 m → 2 ≤ m :=
  cover_eq_of_witness 20980 [-19528, 2904] (by decide) (by decide) (by decide) (by decide)

/-- Max points in any length-2 window is 2; length-5 window is 4
(scaled: 1600 / 4000, windows anchored at binding values). -/
theorem max_window_counts :
    (sortedC800.map fun x => (sortedC800.filter fun y => x ≤ y ∧ y ≤ x + 1600).length).foldr max 0 = 2
      ∧ (sortedC800.map fun x => (sortedC800.filter fun y => x ≤ y ∧ y ≤ x + 4000).length).foldr max 0 = 4 := by
  decide

/-- False forms flagged: gaps do not all equal 59/100, recip sums differ. -/
theorem false_forms :
    ¬ (∀ g ∈ gaps100, g = 59)
      ∧ (bindingPairs.map fun p => (200 : ℚ) / (wStart200 p : ℚ)).sum
        ≠ (bindingPairs.map fun p => (200 : ℚ) / (wLand200 p : ℚ)).sum := by
  constructor
  · decide
  · have h1 := recip_width_bounds.1
    have h2 := recip_width_bounds.2.2.2
    intro h; rw [h] at h1; linarith


end BindingGapAlternation
