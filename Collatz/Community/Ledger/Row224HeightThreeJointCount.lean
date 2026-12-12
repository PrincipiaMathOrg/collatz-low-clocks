import Collatz.Community.Ledger.Row224HeightThreeMerged

/-!
# Exact Joint Height-3 Residue Count for `t % 27 = 20` and `Row224HeightThreeMerged.mergedLeaves`

For `M = 27 * 65536 = 1769472` and
`D t = Row224HeightThreeMerged.mergedLeaves.any (fun l => decide (t % 2 ^ l.m = l.t0))`:
1. `D_periodic` & `D_mod`: `D (t + 65536) = D t` and `D (t % 65536) = D t`.
2. `mergedLeaves_card_65536`: via pairwise dyadic prefix disjointness of `mergedLeaves`
   and the leaf-width sum `∑ l ∈ mergedLeaves, 2 ^ (16 - l.m) = 423`, proves
   `((Finset.range 65536).filter (fun t => D t = true)).card = 423` without enumerating 65,536 terms.
3. Via the CRT bijection `t ↦ (t % 27, t % 65536)` on `Finset.range M ↔ Finset.range 27 ×ˢ Finset.range 65536`
   (avoiding reduction of `M` terms):
   - `count_D_mod_M`: `((Finset.range M).filter (fun t => D t = true)).card = 11421` (`= 27 * 423`),
   - `count_twenty_mod_M`: `((Finset.range M).filter (fun t => t % 27 = 20)).card = 65536`,
   - `count_inter_mod_M`: `((Finset.range M).filter (fun t => D t = true ∧ t % 27 = 20)).card = 423`,
   - `count_union_mod_M`: `((Finset.range M).filter (fun t => D t = true ∨ t % 27 = 20)).card = 76534`.
4. `twenty_mod_27_iff`: `(244 + 576 * t) % 15552 = 11764 ↔ t % 27 = 20`.
-/

namespace CollatzConjecture.Row224HeightThreeJointCount

open Row224HeightThreeMerged (MergedLeaf mergedLeaves)

set_option maxRecDepth 40000
set_option maxHeartbeats 8000000

/-- Joint modulus `M = 27 * 65536 = 1769472`. -/
abbrev M : ℕ := 27 * 65536

/-- Decidable membership in `Row224HeightThreeMerged.mergedLeaves`. -/
def D (t : ℕ) : Bool :=
  mergedLeaves.any (fun l => decide (t % 2 ^ l.m = l.t0))

/-- Pairwise dyadic prefix disjointness check on two `MergedLeaf` entries. -/
def leavesDisjoint (a b : MergedLeaf) : Bool :=
  decide (a.t0 % 2 ^ (min a.m b.m) ≠ b.t0 % 2 ^ (min a.m b.m))

/-- Pairwise dyadic prefix disjointness across a list of leaves. -/
def pairwiseDisjoint : List MergedLeaf → Bool
  | [] => true
  | l :: ls => ls.all (leavesDisjoint l) && pairwiseDisjoint ls

private theorem leaves_bounds :
    mergedLeaves.all (fun l => decide (l.m ≤ 16 ∧ l.t0 < 2 ^ l.m)) = true := by
  decide +kernel

private theorem leaves_disjoint : pairwiseDisjoint mergedLeaves = true := by
  decide +kernel

/-- Exact sum of leaf widths `2 ^ (16 - l.m)` across all 154 leaves in `mergedLeaves`. -/
theorem mergedLeaves_width_sum :
    (mergedLeaves.map (fun l => 2 ^ (16 - l.m))).sum = 423 := by
  decide +kernel

theorem D_mod (t : ℕ) : D (t % 65536) = D t := by
  have hiff : D (t % 65536) = true ↔ D t = true := by
    simp only [D, List.any_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨l, hl, hmod⟩
      have hm : l.m ≤ 16 := (of_decide_eq_true (List.all_eq_true.mp leaves_bounds l hl)).1
      have hdvd : 2 ^ l.m ∣ 65536 := by
        have : 2 ^ l.m ∣ 2 ^ 16 := Nat.pow_dvd_pow 2 hm
        simpa using this
      rw [Nat.mod_mod_of_dvd t hdvd] at hmod
      exact ⟨l, hl, hmod⟩
    · rintro ⟨l, hl, hmod⟩
      have hm : l.m ≤ 16 := (of_decide_eq_true (List.all_eq_true.mp leaves_bounds l hl)).1
      have hdvd : 2 ^ l.m ∣ 65536 := by
        have : 2 ^ l.m ∣ 2 ^ 16 := Nat.pow_dvd_pow 2 hm
        simpa using this
      refine ⟨l, hl, ?_⟩
      rwa [Nat.mod_mod_of_dvd t hdvd]
  cases h1 : D (t % 65536) <;> cases h2 : D t <;> simp_all

/-- Periodicity of `D` with period `65536 = 2 ^ 16`. -/
theorem D_periodic (t : ℕ) : D (t + 65536) = D t := by
  rw [← D_mod (t + 65536), Nat.add_mod_right, D_mod]

/-- Residue class of a single leaf inside `Finset.range 65536`. -/
private def leafSet (l : MergedLeaf) : Finset ℕ :=
  (Finset.range 65536).filter (fun t => t % 2 ^ l.m = l.t0)

private theorem leafSet_card {l : MergedLeaf} (hm : l.m ≤ 16) (ht : l.t0 < 2 ^ l.m) :
    (leafSet l).card = 2 ^ (16 - l.m) := by
  have hpow : 2 ^ l.m * 2 ^ (16 - l.m) = 65536 := by
    rw [← pow_add, show l.m + (16 - l.m) = 16 by omega]
    decide
  have hpos : 0 < 2 ^ l.m := Nat.two_pow_pos l.m
  have heq : leafSet l = (Finset.range (2 ^ (16 - l.m))).image (fun k => l.t0 + 2 ^ l.m * k) := by
    ext x
    simp only [leafSet, Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hx, hmod⟩
      refine ⟨x / 2 ^ l.m, ?_, ?_⟩
      · have hle : 2 ^ l.m * (x / 2 ^ l.m) ≤ x := Nat.mul_div_le x (2 ^ l.m)
        exact Nat.lt_of_mul_lt_mul_left (hle.trans_lt (hpow ▸ hx))
      · rw [← hmod, add_comm]
        exact Nat.div_add_mod x (2 ^ l.m)
    · rintro ⟨k, hk, rfl⟩
      refine ⟨?_, ?_⟩
      · have hlt : l.t0 + 2 ^ l.m * k < 2 ^ l.m + 2 ^ l.m * k := Nat.add_lt_add_right ht _
        have heq2 : 2 ^ l.m + 2 ^ l.m * k = 2 ^ l.m * (k + 1) := by ring
        have hle2 : 2 ^ l.m * (k + 1) ≤ 65536 := by
          rw [← hpow]
          exact Nat.mul_le_mul_left _ hk
        exact hlt.trans_le (heq2.le.trans hle2)
      · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ht]
  have hinj : Set.InjOn (fun k => l.t0 + 2 ^ l.m * k) (Finset.range (2 ^ (16 - l.m))) := by
    intro k1 _ k2 _ h
    dsimp only at h
    have hmul : 2 ^ l.m * k1 = 2 ^ l.m * k2 := Nat.add_left_cancel h
    exact Nat.eq_of_mul_eq_mul_left hpos hmul
  rw [heq, Finset.card_image_of_injOn hinj, Finset.card_range]

private theorem disjoint_of_leavesDisjoint {a b : MergedLeaf} (hd : leavesDisjoint a b = true)
    {t : ℕ} (ha : t % 2 ^ a.m = a.t0) (hb : t % 2 ^ b.m = b.t0) : False := by
  have hne : a.t0 % 2 ^ min a.m b.m ≠ b.t0 % 2 ^ min a.m b.m := of_decide_eq_true hd
  have hda : 2 ^ min a.m b.m ∣ 2 ^ a.m := Nat.pow_dvd_pow 2 (Nat.min_le_left a.m b.m)
  have hdb : 2 ^ min a.m b.m ∣ 2 ^ b.m := Nat.pow_dvd_pow 2 (Nat.min_le_right a.m b.m)
  have h1 : a.t0 % 2 ^ min a.m b.m = t % 2 ^ min a.m b.m := by
    rw [← ha, Nat.mod_mod_of_dvd t hda]
  have h2 : b.t0 % 2 ^ min a.m b.m = t % 2 ^ min a.m b.m := by
    rw [← hb, Nat.mod_mod_of_dvd t hdb]
  exact hne (h1.trans h2.symm)

private theorem list_filter_card_eq_sum :
    ∀ ls : List MergedLeaf,
      ls.all (fun l => decide (l.m ≤ 16 ∧ l.t0 < 2 ^ l.m)) = true →
      pairwiseDisjoint ls = true →
      ((Finset.range 65536).filter
        (fun t => ls.any (fun l => decide (t % 2 ^ l.m = l.t0)) = true)).card =
      (ls.map (fun l => 2 ^ (16 - l.m))).sum
  | [], _, _ => by simp
  | l :: ls, hbounds, hdisj => by
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hbounds
    simp only [pairwiseDisjoint, Bool.and_eq_true] at hdisj
    have hsplit :
        (Finset.range 65536).filter
          (fun t => (l :: ls).any (fun x => decide (t % 2 ^ x.m = x.t0)) = true) =
        leafSet l ∪ (Finset.range 65536).filter
          (fun t => ls.any (fun x => decide (t % 2 ^ x.m = x.t0)) = true) := by
      ext t
      simp only [leafSet, Finset.mem_union, Finset.mem_filter, List.any_cons, Bool.or_eq_true,
        decide_eq_true_eq]
      constructor
      · rintro ⟨ht, h1 | h2⟩
        · exact Or.inl ⟨ht, h1⟩
        · exact Or.inr ⟨ht, h2⟩
      · rintro (⟨ht, h1⟩ | ⟨ht, h2⟩)
        · exact ⟨ht, Or.inl h1⟩
        · exact ⟨ht, Or.inr h2⟩
    have hdj : Disjoint (leafSet l)
        ((Finset.range 65536).filter
          (fun t => ls.any (fun x => decide (t % 2 ^ x.m = x.t0)) = true)) := by
      rw [Finset.disjoint_left]
      intro t ht1 ht2
      simp only [leafSet, Finset.mem_filter, List.any_eq_true, decide_eq_true_eq] at ht1 ht2
      rcases ht2.2 with ⟨l', hl', hmod'⟩
      have hd := List.all_eq_true.mp hdisj.1 l' hl'
      exact disjoint_of_leavesDisjoint hd ht1.2 hmod'
    rw [hsplit, Finset.card_union_of_disjoint hdj,
      leafSet_card hbounds.1.1 hbounds.1.2,
      list_filter_card_eq_sum ls hbounds.2 hdisj.2]
    simp

/-- Exact count of `t < 65536` satisfying `D t = true`: `423`. -/
theorem mergedLeaves_card_65536 :
    ((Finset.range 65536).filter (fun t => D t = true)).card = 423 := by
  unfold D
  rw [list_filter_card_eq_sum mergedLeaves leaves_bounds leaves_disjoint, mergedLeaves_width_sum]

private abbrev crtMap (t : ℕ) : ℕ × ℕ := (t % 27, t % 65536)

private theorem crtMap_injOn : Set.InjOn crtMap (Finset.range M) := by
  intro t1 ht1 t2 ht2 heq
  simp only [Finset.coe_range, Set.mem_Iio] at ht1 ht2
  simp only [crtMap, Prod.mk.injEq] at heq
  have hcop : Nat.Coprime 27 65536 := by decide
  rcases le_total t1 t2 with hle | hle
  · have hd27 : 27 ∣ t2 - t1 := by rw [Nat.dvd_iff_mod_eq_zero]; omega
    have hd65 : 65536 ∣ t2 - t1 := by rw [Nat.dvd_iff_mod_eq_zero]; omega
    have hdM : M ∣ t2 - t1 := hcop.mul_dvd_of_dvd_of_dvd hd27 hd65
    have hz : t2 - t1 = 0 := Nat.eq_zero_of_dvd_of_lt hdM (by omega)
    omega
  · have hd27 : 27 ∣ t1 - t2 := by rw [Nat.dvd_iff_mod_eq_zero]; omega
    have hd65 : 65536 ∣ t1 - t2 := by rw [Nat.dvd_iff_mod_eq_zero]; omega
    have hdM : M ∣ t1 - t2 := hcop.mul_dvd_of_dvd_of_dvd hd27 hd65
    have hz : t1 - t2 = 0 := Nat.eq_zero_of_dvd_of_lt hdM (by omega)
    omega

private theorem crtMap_image :
    (Finset.range M).image crtMap = Finset.range 27 ×ˢ Finset.range 65536 := by
  apply Finset.eq_of_subset_of_card_le
  · intro p hp
    simp only [Finset.mem_image, Finset.mem_range, Finset.mem_product] at hp ⊢
    rcases hp with ⟨t, _, rfl⟩
    exact ⟨Nat.mod_lt t (by decide), Nat.mod_lt t (by decide)⟩
  · rw [Finset.card_image_of_injOn crtMap_injOn, Finset.card_range, Finset.card_product,
      Finset.card_range, Finset.card_range]

/-- CRT cardinality transfer from `Finset.range M` to `Finset.range 27 ×ˢ Finset.range 65536`. -/
private theorem crt_filter_card (P : ℕ × ℕ → Prop) [DecidablePred P] :
    ((Finset.range M).filter (fun t => P (t % 27, t % 65536))).card =
    ((Finset.range 27 ×ˢ Finset.range 65536).filter P).card := by
  have himg : ((Finset.range M).filter (fun t => P (crtMap t))).image crtMap =
      (Finset.range 27 ×ˢ Finset.range 65536).filter P := by
    ext p
    rw [Finset.mem_image, Finset.mem_filter, ← crtMap_image, Finset.mem_image]
    constructor
    · rintro ⟨t, ht, rfl⟩
      rw [Finset.mem_filter] at ht
      exact ⟨⟨t, ht.1, rfl⟩, ht.2⟩
    · rintro ⟨⟨t, ht, rfl⟩, hp⟩
      exact ⟨t, Finset.mem_filter.mpr ⟨ht, hp⟩, rfl⟩
  rw [← himg, Finset.card_image_of_injOn (crtMap_injOn.mono (Finset.filter_subset _ _))]

/-- Exact count of `t < M` satisfying `D t = true`: `27 * 423 = 11421`. -/
theorem count_D_mod_M :
    ((Finset.range M).filter (fun t => D t = true)).card = 11421 := by
  have hrew : (Finset.range M).filter (fun t => D t = true) =
      (Finset.range M).filter (fun t => D (t % 65536) = true) := by
    ext t
    simp [D_mod]
  rw [hrew, crt_filter_card (fun p => D p.2 = true)]
  have hprod : (Finset.range 27 ×ˢ Finset.range 65536).filter (fun p => D p.2 = true) =
      Finset.range 27 ×ˢ ((Finset.range 65536).filter (fun b => D b = true)) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_product]
    constructor
    · rintro ⟨⟨h1, h2⟩, hD⟩; exact ⟨h1, h2, hD⟩
    · rintro ⟨h1, h2, hD⟩; exact ⟨⟨h1, h2⟩, hD⟩
  rw [hprod, Finset.card_product, Finset.card_range, mergedLeaves_card_65536]

/-- Exact count of `t < M` satisfying `t % 27 = 20`: `65536`. -/
theorem count_twenty_mod_M :
    ((Finset.range M).filter (fun t => t % 27 = 20)).card = 65536 := by
  rw [crt_filter_card (fun p => p.1 = 20)]
  have hprod : (Finset.range 27 ×ˢ Finset.range 65536).filter (fun p => p.1 = 20) =
      ({20} : Finset ℕ) ×ˢ Finset.range 65536 := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨_, hb⟩, ha⟩; exact ⟨ha, hb⟩
    · rintro ⟨ha, hb⟩; exact ⟨⟨by omega, hb⟩, ha⟩
  rw [hprod, Finset.card_product, Finset.card_singleton, Finset.card_range, one_mul]

/-- Exact intersection count of `t < M` satisfying `D t = true ∧ t % 27 = 20`: `423`. -/
theorem count_inter_mod_M :
    ((Finset.range M).filter (fun t => D t = true ∧ t % 27 = 20)).card = 423 := by
  have hrew : (Finset.range M).filter (fun t => D t = true ∧ t % 27 = 20) =
      (Finset.range M).filter (fun t => D (t % 65536) = true ∧ t % 27 = 20) := by
    ext t
    simp [D_mod]
  rw [hrew, crt_filter_card (fun p => D p.2 = true ∧ p.1 = 20)]
  have hprod : (Finset.range 27 ×ˢ Finset.range 65536).filter (fun p => D p.2 = true ∧ p.1 = 20) =
      ({20} : Finset ℕ) ×ˢ ((Finset.range 65536).filter (fun b => D b = true)) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨_, hb⟩, hD, ha⟩; exact ⟨ha, hb, hD⟩
    · rintro ⟨ha, hb, hD⟩; exact ⟨⟨by omega, hb⟩, hD, ha⟩
  rw [hprod, Finset.card_product, Finset.card_singleton, mergedLeaves_card_65536, one_mul]

/-- Exact joint cut count of `t < M` satisfying `D t = true ∨ t % 27 = 20`: `76534`. -/
theorem count_union_mod_M :
    ((Finset.range M).filter (fun t => D t = true ∨ t % 27 = 20)).card = 76534 := by
  let A := (Finset.range M).filter (fun t => D t = true)
  let B := (Finset.range M).filter (fun t => t % 27 = 20)
  have hu : (Finset.range M).filter (fun t => D t = true ∨ t % 27 = 20) = A ∪ B := by
    ext t
    simp only [A, B, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ⟨ht, h1 | h2⟩
      · exact Or.inl ⟨ht, h1⟩
      · exact Or.inr ⟨ht, h2⟩
    · rintro (⟨ht, h1⟩ | ⟨ht, h2⟩)
      · exact ⟨ht, Or.inl h1⟩
      · exact ⟨ht, Or.inr h2⟩
  have hi : A ∩ B = (Finset.range M).filter (fun t => D t = true ∧ t % 27 = 20) := by
    ext t
    simp only [A, B, Finset.mem_inter, Finset.mem_filter]
    constructor
    · rintro ⟨⟨ht, h1⟩, ⟨_, h2⟩⟩; exact ⟨ht, h1, h2⟩
    · rintro ⟨ht, h1, h2⟩; exact ⟨⟨ht, h1⟩, ⟨ht, h2⟩⟩
  have hinc := Finset.card_union_add_card_inter A B
  rw [← hu, hi, count_inter_mod_M] at hinc
  have hA : A.card = 11421 := count_D_mod_M
  have hB : B.card = 65536 := count_twenty_mod_M
  omega

/-- Exact congruence equivalence for the `20 mod 27` Height-3 cut:
    `(244 + 576 * t) % 15552 = 11764 ↔ t % 27 = 20`. -/
theorem twenty_mod_27_iff (t : ℕ) :
    (244 + 576 * t) % 15552 = 11764 ↔ t % 27 = 20 := by
  omega

#print axioms mergedLeaves_width_sum
#print axioms D_mod
#print axioms D_periodic
#print axioms mergedLeaves_card_65536
#print axioms count_D_mod_M
#print axioms count_twenty_mod_M
#print axioms count_inter_mod_M
#print axioms count_union_mod_M
#print axioms twenty_mod_27_iff

end CollatzConjecture.Row224HeightThreeJointCount
