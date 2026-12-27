import Collatz.Ledger.HLScopeScore
import Collatz.Ledger.ReturnFirstContact
import Collatz.Ledger.ShortcutOrbitCompression
import Collatz.Ledger.ShortcutOddCountMoment

/-!
# First-contact gains at every pair of clocks

The total relative gain of arrivals to an escaping orbit has a logarithmic
bound in the number of allowed sources per pair of clocks.  The sources
can be chosen independently at every pair. No landing floor is assumed.
-/

namespace CollatzConjecture.HLScopeBranches

open Function Finset

/-- The clock d is measured on the arriving path and i on the reference ray. -/
structure Batch {α : Type*} (S : Finset α) (m k : ℕ) (y d i : α → ℕ) : Prop where
  pos : ∀ a ∈ S, 0 < y a
  inj : Set.InjOn y S
  contact : ∀ a ∈ S, FirstShortcutContact m (y a) (d a) (i a)
  cap : ∀ u v : ℕ, (S.filter fun a => d a = u ∧ i a = v).card ≤ 2 ^ k

variable {α : Type*} {S : Finset α} {m k : ℕ} {y d i : α → ℕ}

theorem Batch.restrict (B : Batch S m k y d i) {U : Finset α} (sub : U ⊆ S) :
    Batch U m k y d i := by
  refine ⟨fun a ha => B.pos a (sub ha), B.inj.mono sub, fun a ha => B.contact a (sub ha), ?_⟩
  intro u v
  exact (card_le_card (filter_subset_filter _ sub)).trans (B.cap u v)

/-- Once the clock h and its image are fixed, the truncated contact
depth recovers both arrival clocks. -/
theorem clocks {a b p q t u h : ℕ} (hu : HasUnboundedOrbit m)
    (ha : FirstShortcutContact m a p t) (hb : FirstShortcutContact m b q u)
    (eq : shortcutStep^[h] a = shortcutStep^[h] b) (hc : min h p = min h q) :
    p = q ∧ t = u := by
  have same (j : ℕ) (hj : h ≤ j) : shortcutStep^[j] a = shortcutStep^[j] b := by
    simpa only [← iterate_add_apply, Nat.sub_add_cancel hj] using
      congrArg (shortcutStep^[j-h]) eq
  have pq : p = q := by
    rcases lt_trichotomy p q with lt|e|gt
    · exact (hb.2 p lt ⟨t,(same p (by omega)).symm.trans ha.1⟩).elim
    · exact e
    · exact (ha.2 q gt ⟨u,(same q (by omega)).trans hb.1⟩).elim
  subst q
  refine ⟨rfl,?_⟩
  have inj := injective_shortcutIterates_of_hasUnboundedOrbit hu
  rcases le_total h p with hp|ph
  · exact inj (ha.1.symm.trans ((same p hp).trans hb.1))
  have key : h-p+t = h-p+u := by
    apply inj
    dsimp only
    rw [iterate_add_apply, iterate_add_apply, ← ha.1, ← hb.1, ← iterate_add_apply,
      ← iterate_add_apply, Nat.sub_add_cancel ph, eq]
  omega

theorem Batch.fiber (B : Batch S m k y d i) (hu : HasUnboundedOrbit m) (h z : ℕ) :
    (S.filter fun a => shortcutStep^[h] (y a) = z).card ≤ (h+1) * 2^k := by
  let U := S.filter fun a => shortcutStep^[h] (y a) = z
  let f := fun a => min h (d a)
  have hp : Set.MapsTo f U (range (h+1)) := by
    intro a _
    exact mem_range.mpr (Nat.lt_succ_of_le (min_le_left _ _))
  change U.card ≤ _
  rw [card_eq_sum_card_fiberwise hp]
  calc
    _ ≤ ∑ _l ∈ range (h+1), 2^k := by
      apply sum_le_sum
      intro l _
      let V := U.filter fun a => f a = l
      change V.card ≤ _
      rcases V.eq_empty_or_nonempty with hh|⟨a,ha⟩
      · simp [hh]
      obtain ⟨haU,haL⟩ := mem_filter.mp ha
      obtain ⟨haS,haZ⟩ := mem_filter.mp haU
      refine (card_le_card ?_).trans (B.cap (d a) (i a))
      intro b hb
      obtain ⟨hbU,hbL⟩ := mem_filter.mp hb
      obtain ⟨hbS,hbZ⟩ := mem_filter.mp hbU
      exact mem_filter.mpr ⟨hbS, clocks hu (B.contact b hbS) (B.contact a haS)
        (hbZ.trans haZ.symm) (hbL.trans haL.symm)⟩
    _ = _ := by simp

private theorem growth (b : ℕ) :
    (5 * (b : ℝ) + 1) ≤ 150 * (31 / 30 : ℝ)^b := by
  induction b with
  | zero => norm_num
  | succ b ih =>
    have h : 1 ≤ (31 / 30 : ℝ)^b := one_le_pow₀ (by norm_num)
    rw [pow_succ, Nat.cast_succ]
    linarith

private theorem low_image {b a : ℕ} (ha : a < 2^(10*b)) (hc : shortcutOddCount (5*b) a ≤ 3*b) :
    (shortcutStep^[5*b] a : ℝ) + 1 ≤ (2 : ℝ)^(10*b) * (2 * (27/32 : ℝ)^b) := by
  have hs : (shortcutSlope (5*b) a : ℝ) ≤ (3:ℝ)^(3*b) := by
    rw [shortcutSlope_eq_three_pow, Nat.cast_pow, Nat.cast_ofNat]
    exact pow_le_pow_right₀ (by norm_num) hc
  have hax : (a : ℝ) ≤ 2^(10*b) := by exact_mod_cast ha.le
  calc
    _ ≤ (shortcutSlope (5*b) a : ℝ) / 2^(5*b) * a + (3/2 : ℝ)^(5*b) :=
      shortcutIterate_add_one_le_affine _ _
    _ ≤ (3:ℝ)^(3*b) / 2^(5*b) * 2^(10*b) + (3/2 : ℝ)^(5*b) := by gcongr
    _ = (2 : ℝ)^(10*b) * ((27/32 : ℝ)^b + (243/32768 : ℝ)^b) := by
      rw [pow_mul (3:ℝ) 3 b, pow_mul (2:ℝ) 5 b, ← div_pow, pow_mul (3/2:ℝ) 5 b,
        mul_add, mul_comm ((2:ℝ)^(10*b)) ((27/32 : ℝ)^b), pow_mul (2:ℝ) 10 b,
        ← mul_pow ((2:ℝ)^10) (243/32768 : ℝ) b]
      norm_num
    _ ≤ _ := by
      have hl : (243/32768 : ℝ)^b ≤ (27/32 : ℝ)^b :=
        pow_le_pow_left₀ (by norm_num) (by norm_num) b
      rw [two_mul]
      gcongr

/-- Compression on all selected labels, with a loss in the permitted
multiplicity per pair of clocks. -/
theorem Batch.count (B : Batch S m k y d i) (hu : HasUnboundedOrbit m)
    (b : ℕ) (hl : ∀ a ∈ S, y a < 2^(10*b)) :
    (S.card : ℝ) ≤ 301 * 2^k * (2 : ℝ)^(10*b) * (10/11 : ℝ)^b := by
  let G := S.filter fun a => ¬ (3*b < shortcutOddCount (5*b) (y a))
  let E := S.filter fun a => 3*b < shortcutOddCount (5*b) (y a)
  let V := (2 : ℝ)^(10*b) * (2 * (27/32 : ℝ)^b)
  have bad : (E.card : ℝ) ≤ 2^k * (2 : ℝ)^(10*b) * (10/11 : ℝ)^b := by
    have hc : E.card ≤ ((range (2^(10*b))).filter
        fun n => 3*b < shortcutOddCount (5*b) n).card := by
      refine card_le_card_of_injOn y ?_ (B.inj.mono (filter_subset _ _))
      intro a ha
      obtain ⟨haS,haC⟩ := mem_filter.mp ha
      exact mem_filter.mpr ⟨mem_range.mpr (hl a haS),haC⟩
    refine (Nat.cast_le.mpr hc).trans ((shortcutOddCount_high_card_le b).trans ?_)
    have hw : 1 ≤ (2:ℝ)^k := one_le_pow₀ (by norm_num)
    have hp : (3125/3456 : ℝ)^b ≤ (10/11 : ℝ)^b :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) b
    gcongr
    exact le_mul_of_one_le_left (by positivity) hw
  have good : (G.card : ℝ) ≤ 300 * 2^k * (2 : ℝ)^(10*b) * (10/11 : ℝ)^b := by
    let f := fun a => shortcutStep^[5*b] (y a)
    have hmap : Set.MapsTo f G (range ⌊V⌋₊) := by
      intro a ha
      obtain ⟨haS,haC⟩ := mem_filter.mp ha
      have hs : (f a : ℝ) + 1 ≤ V := low_image (hl a haS) (Nat.le_of_not_gt haC)
      exact mem_range.mpr (Nat.le_floor (show ((f a+1:ℕ) : ℝ) ≤ V by simpa using hs))
    have hcard : G.card ≤ ⌊V⌋₊ * ((5*b+1)*2^k) := by
      rw [card_eq_sum_card_fiberwise hmap]
      calc
        _ ≤ ∑ _z ∈ range ⌊V⌋₊, (5*b+1)*2^k := by
          apply sum_le_sum
          intro z _
          exact (B.restrict (U := G) (filter_subset _ _)).fiber hu (5*b) z
        _ = _ := by simp
    have hn := (Nat.cast_le (α:=ℝ)).mpr hcard
    push_cast at hn
    refine hn.trans ?_
    calc
      _ ≤ V * ((150 * (31/30 : ℝ)^b)*2^k) :=
        mul_le_mul (Nat.floor_le (by dsimp [V]; positivity))
          (mul_le_mul_of_nonneg_right (growth b) (by positivity)) (by positivity)
            (by dsimp [V]; positivity)
      _ = 300 * 2^k * (2 : ℝ)^(10*b) * ((27/32 : ℝ)*(31/30))^b := by
        unfold V
        rw [mul_pow]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by norm_num) (by norm_num) b) (by positivity)
  have sum : E.card + G.card = S.card := card_filter_add_card_filter_not _
  have sr : (E.card : ℝ) + (G.card : ℝ) = S.card := by exact_mod_cast sum
  linarith only [bad,good,sr]

private theorem shell (B : Batch S m k y d i) (hu : HasUnboundedOrbit m)
    (a : ℕ) (hl : ∀ x ∈ S, 2^(10*a) ≤ y x)
    (hh : ∀ x ∈ S, y x < 2^(10*(a+1))) :
    (∑ x ∈ S, 1 / (y x : ℝ)) ≤
      (if a < 16*k then 1024 else 0) + 310000 * (21/22 : ℝ)^a := by
  have basic : (∑ x ∈ S, 1 / (y x : ℝ)) ≤ (S.card : ℝ) / 2^(10*a) := by
    calc
      _ ≤ ∑ _x ∈ S, 1 / (2:ℝ)^(10*a) := by
        apply sum_le_sum
        intro x hx
        exact div_le_div_of_nonneg_left zero_le_one (by positivity)
          (by exact_mod_cast hl x hx)
      _ = _ := by simp [div_eq_mul_inv]
  refine basic.trans ?_
  have split : (2 : ℝ)^(10*(a+1)) = 2^(10*a) * 1024 := by
    rw [Nat.mul_add, pow_add]
    norm_num
  by_cases small : a < 16*k
  · rw [ite_eq_left small]
    refine le_add_of_le_of_nonneg ?_ (by positivity)
    apply (div_le_iff₀ (by positivity : (0:ℝ) < 2^(10*a))).mpr
    have hcard : S.card ≤ (range (2^(10*(a+1)))).card :=
      card_le_card_of_injOn y (fun x hx => mem_range.mpr (hh x hx)) B.inj
    rw [card_range] at hcard
    have hcast : (S.card : ℝ) ≤ 2^(10*(a+1)) := by exact_mod_cast hcard
    rwa [split,mul_comm] at hcast
  rw [ite_eq_right small, zero_add]
  have hk : (2 : ℝ)^k ≤ (21/20 : ℝ)^a := by
    calc
      _ ≤ ((21/20 : ℝ)^16)^k := pow_le_pow_left₀ (by norm_num) (by norm_num) k
      _ = (21/20 : ℝ)^(16*k) := (pow_mul _ _ _).symm
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (Nat.le_of_not_gt small)
  apply (div_le_iff₀ (by positivity : (0:ℝ) < 2^(10*a))).mpr
  calc
    _ ≤ _ := B.count hu (a+1) hh
    _ ≤ 301 * (21/20 : ℝ)^a * (2^(10*a) * 1024) * (10/11 : ℝ)^(a+1) := by
      rw [split]
      gcongr
    _ = (301 * 1024 * (10/11 : ℝ)) * ((21/20 : ℝ)*(10/11))^a * 2^(10*a) := by
      rw [pow_succ, mul_pow]
      ring
    _ ≤ _ := by
      rw [show (21/20 : ℝ)*(10/11) = 21/22 by norm_num]
      gcongr
      norm_num

/-- Every pair of clocks may have up to 2^k visitors. -/
theorem Batch.reciprocals (B : Batch S m k y d i) (hu : HasUnboundedOrbit m) :
    (∑ x ∈ S, 1 / (y x : ℝ)) ≤ 16384 * (k:ℝ) + 6820000 := by
  let bin := fun a => (y a).log2 / 10
  let bins := S.image bin
  have hb : ∀ a ∈ S, bin a ∈ bins := fun a ha => mem_image_of_mem bin ha
  rw [← sum_fiberwise_of_maps_to hb]
  have hs (b : ℕ) : (∑ x ∈ S.filter (fun x => bin x = b), 1 / (y x : ℝ)) ≤
      (if b < 16*k then 1024 else 0) + 310000 * (21/22 : ℝ)^b := by
    apply shell (B.restrict (filter_subset _ _)) hu b
    · intro x hx
      obtain ⟨hx,h⟩ := mem_filter.mp hx
      apply (Nat.le_log2 (B.pos x hx).ne').1
      dsimp only [bin] at h
      omega
    · intro x hx
      obtain ⟨hx,h⟩ := mem_filter.mp hx
      apply (Nat.log2_lt (B.pos x hx).ne').1
      dsimp only [bin] at h
      omega
  refine (sum_le_sum (fun b (_ : b ∈ bins) => hs b)).trans ?_
  rw [sum_add_distrib]
  apply add_le_add
  · rw [← sum_filter]
    have hsub : bins.filter (fun b => b < 16*k) ⊆ range (16*k) :=
      fun b hb => mem_range.mpr (mem_filter.mp hb).2
    refine (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => (by norm_num : (0:ℝ) ≤ 1024))).trans ?_
    simp
    linarith
  · have ht := summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 21/22)
        (by norm_num : (21/22 : ℝ) < 1)
    rw [← mul_sum]
    refine (mul_le_mul_of_nonneg_left (ht.sum_le_tsum bins (fun _ _ => by positivity))
      (by positivity : (0:ℝ) ≤ 310000)).trans ?_
    rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num

noncomputable def gain (t z : ℕ) : ℝ :=
  3^shortcutOddCount t z / 2^t

theorem gain_le {z p q : ℕ} (hm : 0 < m) (hu : HasUnboundedOrbit m)
    (hz : 0 < z) (hit : shortcutStep^[p] z = shortcutStep^[q] m) :
    gain p z / gain q m ≤ shortcutLimitScore m * (1 / (z:ℝ)) := by
  have he : HasUnboundedOrbit z := by
    apply (hasUnboundedOrbit_iff_not_hasBoundedOrbit z).mpr
    intro hb
    exact (hasUnboundedOrbit_iff_not_hasBoundedOrbit m).mp hu
      ((hasBoundedOrbit_iff_of_commonShortcutEndpoint hit).mp hb)
  have ge := shortcutLimitScore_ge_start hz he
  have identity : gain p z * shortcutLimitScore z = gain q m * shortcutLimitScore m := by
    unfold gain
    rw [← shortcutLimitScore_iterate_eq_gain_mul hz he,
      ← shortcutLimitScore_iterate_eq_gain_mul hm hu, hit]
  rw [← mul_div_assoc, mul_one]
  apply (div_le_div_iff₀ (by unfold gain; positivity : 0 < gain q m)
    (by positivity : (0:ℝ) < z)).mpr
  rw [mul_comm (shortcutLimitScore m), ← identity]
  exact mul_le_mul_of_nonneg_left ge (by unfold gain; positivity)

/-- The total relative gain bound is uniform in the number, depth,
and location of contacts. The only price is logarithmic in multiplicity. -/
theorem Batch.price (B : Batch S m k y d i) (hm : 0 < m) (hu : HasUnboundedOrbit m) :
    (∑ a ∈ S, gain (d a) (y a) / gain (i a) m) ≤
      shortcutLimitScore m * (16384 * (k:ℝ) + 6820000) := by
  have hp := (Nat.cast_nonneg m).trans (shortcutLimitScore_ge_start hm hu)
  calc
    _ ≤ ∑ a ∈ S, shortcutLimitScore m * (1 / (y a : ℝ)) := by
      apply sum_le_sum
      intro a ha
      exact gain_le hm hu (B.pos a ha) (B.contact a ha).1
    _ = _ := (mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (B.reciprocals hu) hp

#print axioms Batch.fiber
#print axioms Batch.count
#print axioms Batch.reciprocals
#print axioms Batch.price

end CollatzConjecture.HLScopeBranches
