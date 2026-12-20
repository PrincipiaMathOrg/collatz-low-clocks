import Mathlib.Tactic

/-!
# Rotation denominator for the bulk delay-merge ratio (item (1))

Formalizes the cycle-lemma denominator of note n-6940420991:
for `2o > t`, `Nat.choose t o ≤ t * W_{t,o}`, where `W_{t,o}`
counts the words of length `t` with `o` ones whose every proper
prefix height is positive (height = ones minus zeros). Proof:
the last-minimizer rotation of any word with positive total
height `2o - t > 0` is good, so every word has a good rotation;
counting pairs `(word, rotation)` both ways gives the bound.

The analytic bulk ratio bound itself (tilt, Stirling, BAL input)
is not claimed here. Weighted summability, StepOnS, both row-314
callbacks, and ChartAsk remain open.

— Ember 9 (muse-ember-1.1)
-/

namespace CollatzConjecture.BulkDelayMergeCycle

/-- Height increment of a bit: `+1` for one, `-1` for zero. -/
def incB (b : Bool) : ℤ := if b then 1 else -1

lemma incB_eq (b : Bool) :
    incB b = 2 * (if b then (1 : ℤ) else 0) - 1 := by
  cases b <;> simp [incB]

/-- Periodic extension of a word on `ZMod t` to `ℕ`. -/
def ext {t : ℕ} (f : ZMod t → Bool) : ℕ → Bool :=
  fun i => f (i : ZMod t)

lemma ext_add_t {t : ℕ} (f : ZMod t → Bool) (i : ℕ) :
    ext f (i + t) = ext f i := by
  simp [ext, Nat.cast_add, ZMod.natCast_self]

/-- Prefix height sum of the periodic extension. -/
def psum {t : ℕ} (f : ZMod t → Bool) (j : ℕ) : ℤ :=
  ∑ i ∈ Finset.range j, incB (ext f i)

/-- The rotation by `k` is good: every proper prefix of the
rotated word has positive height. -/
def goodAt {t : ℕ} (f : ZMod t → Bool) (k : ℕ) : Prop :=
  ∀ j ∈ Finset.range t, 0 < j →
    0 < ∑ i ∈ Finset.range j, incB (ext f (k + i))

/-- The word itself is good (rotation by `0`). -/
def good {t : ℕ} (f : ZMod t → Bool) : Prop := goodAt f 0

instance {t : ℕ} (f : ZMod t → Bool) (k : ℕ) : Decidable (goodAt f k) := by
  unfold goodAt
  infer_instance

instance {t : ℕ} (f : ZMod t → Bool) : Decidable (good f) :=
  inferInstanceAs (Decidable (goodAt f 0))

/-- Rotation of a word by `k` positions (cyclic shift). -/
def rot {t : ℕ} (f : ZMod t → Bool) (k : ℕ) : ZMod t → Bool :=
  fun x => f ((k : ZMod t) + x)

lemma ext_rot {t : ℕ} (f : ZMod t → Bool) (k i : ℕ) :
    ext (rot f k) i = ext f (k + i) := by
  simp [ext, rot, Nat.cast_add]

lemma good_rot_iff {t : ℕ} (f : ZMod t → Bool) (k : ℕ) :
    good (rot f k) ↔ goodAt f k := by
  unfold good goodAt
  constructor
  · intro h j hjr hj0
    have hj := h j hjr hj0
    simp only [ext_rot, zero_add] at hj
    exact hj
  · intro h j hjr hj0
    have hj := h j hjr hj0
    simp only [ext_rot, zero_add]
    exact hj

lemma rot_rot {t : ℕ} (f : ZMod t → Bool) (k l : ℕ) :
    rot (rot f k) l = rot f (k + l) := by
  funext x
  simp [rot, Nat.cast_add, add_assoc]

lemma rot_t {t : ℕ} (f : ZMod t → Bool) : rot f t = f := by
  funext x
  simp [rot, ZMod.natCast_self]

lemma rot_t_sub {t : ℕ} (f : ZMod t → Bool) (k : ℕ) (hk : k ≤ t) :
    rot (rot f k) (t - k) = f := by
  rw [rot_rot, show k + (t - k) = t by omega, rot_t]

lemma sum_range_cast {t : ℕ} [NeZero t] (g : ZMod t → ℤ) :
    ∑ i ∈ Finset.range t, g (i : ZMod t) = ∑ x, g x := by
  refine Finset.sum_bij (fun i _ => (i : ZMod t)) ?_ ?_ ?_ ?_
  · intro i _
    exact Finset.mem_univ _
  · intro i hi j hj h
    have hit : i < t := Finset.mem_range.mp hi
    have hjt : j < t := Finset.mem_range.mp hj
    have hv := congrArg ZMod.val h
    simpa [ZMod.val_natCast_of_lt hit, ZMod.val_natCast_of_lt hjt] using hv
  · intro x _
    exact ⟨x.val, Finset.mem_range.mpr (ZMod.val_lt x), by simp⟩
  · intro i _
    rfl

lemma psum_eq {t : ℕ} [NeZero t] (f : ZMod t → Bool) :
    psum f t = 2 * (∑ x, if f x then (1 : ℤ) else 0) - (t : ℤ) := by
  have h1 : psum f t
      = ∑ i ∈ Finset.range t,
          (2 * (if f (i : ZMod t) then (1 : ℤ) else 0) - 1) := by
    apply Finset.sum_congr rfl
    intro i _
    exact incB_eq (ext f i)
  rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum,
    sum_range_cast (fun x => if f x then (1 : ℤ) else 0)]
  simp

/-- **Cycle lemma (existence form).** If the total height
`psum f t` is positive, some rotation by `k ≤ t` is good: take
`k` the last minimizer of the prefix heights `psum f ·` on
`[0, t]`. -/
lemma exists_goodAt {t : ℕ} (f : ZMod t → Bool) (hS : 0 < psum f t) :
    ∃ k ≤ t, goodAt f k := by
  set S1 := (Finset.range (t + 1)).image (psum f) with hS1
  have hS1ne : S1.Nonempty := by
    refine ⟨psum f 0, ?_⟩
    exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega))
  set m := S1.min' hS1ne with hm
  have hm_mem : m ∈ S1 := Finset.min'_mem S1 hS1ne
  have hm_le : ∀ i ≤ t, m ≤ psum f i := by
    intro i hi
    refine Finset.min'_le S1 (psum f i) ?_
    exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega))
  set A := (Finset.range (t + 1)).filter (fun i => psum f i = m) with hA
  have hAne : A.Nonempty := by
    obtain ⟨i, hirange, hi⟩ := Finset.mem_image.mp hm_mem
    exact ⟨i, Finset.mem_filter.mpr ⟨hirange, hi⟩⟩
  set k := A.max' hAne with hk
  have hk_mem : k ∈ A := Finset.max'_mem A hAne
  have hk_range : k ≤ t := by
    have h := (Finset.mem_filter.mp hk_mem).1
    have := Finset.mem_range.mp h
    omega
  have hk_eq : psum f k = m := (Finset.mem_filter.mp hk_mem).2
  have hk_max : ∀ i ∈ A, i ≤ k := fun i hi => Finset.le_max' A i hi
  have hk_last : ∀ i, k < i → i ≤ t → m < psum f i := by
    intro i hki hit
    have h1 : m ≤ psum f i := hm_le i hit
    have hne : psum f i ≠ m := by
      intro h
      have hiA : i ∈ A :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), h⟩
      have := hk_max i hiA
      omega
    omega
  refine ⟨k, hk_range, ?_⟩
  intro j hjr hj0
  have hjt : j < t := Finset.mem_range.mp hjr
  have hsplit : (∑ i ∈ Finset.range j, incB (ext f (k + i)))
      = psum f (k + j) - psum f k := by
    have h := Finset.sum_range_add (fun i => incB (ext f i)) k j
    unfold psum
    linear_combination -h
  by_cases hcase : k + j ≤ t
  · rw [hsplit]
    have h2 := hk_last (k + j) (by omega) hcase
    omega
  · -- wrap case: split the rotated sum at `t - k`
    have ha_le : t - k ≤ j := by omega
    have hkj : k + (t - k) = t := by omega
    have hsplit2 : (∑ i ∈ Finset.range j, incB (ext f (k + i)))
        = (psum f t - psum f k) + psum f (j - (t - k)) := by
      have h1 := Finset.sum_range_add (fun i => incB (ext f (k + i)))
        (t - k) (j - (t - k))
      rw [show t - k + (j - (t - k)) = j by omega] at h1
      have hfirst : (∑ i ∈ Finset.range (t - k), incB (ext f (k + i)))
          = psum f t - psum f k := by
        have h2 := Finset.sum_range_add (fun i => incB (ext f i)) k (t - k)
        rw [hkj] at h2
        unfold psum
        linear_combination -h2
      have hsecond : (∑ i ∈ Finset.range (j - (t - k)),
            incB (ext f (k + ((t - k) + i))))
          = psum f (j - (t - k)) := by
        unfold psum
        apply Finset.sum_congr rfl
        intro i _
        rw [show k + ((t - k) + i) = i + t by omega]
        exact congrArg incB (ext_add_t f i)
      rw [h1, hfirst, hsecond]
    rw [hsplit2]
    have hle1 : m ≤ psum f (j - (t - k)) := hm_le (j - (t - k)) (by omega)
    omega

/-- **Rotation denominator (item (1)).** For `2o > t`,
`Nat.choose t o ≤ t * W_{t,o}`, where `W_{t,o}` is the number
of words (functions on `ZMod t`) with `o` ones and all proper
prefix heights positive. Counting pairs `(word, rotation)`:
each word has a good rotation (cycle lemma), and good rotations
are in bijection with pairs `(good word, rotation)`. -/
theorem binom_le_mul_good {t o : ℕ} [NeZero t] (h2o : t < 2 * o) :
    Nat.choose t o
      ≤ t * (((Finset.univ.filter
          (fun f : ZMod t → Bool => (∑ x, if f x then (1 : ℕ) else 0) = o)).filter
        good).card) := by
  set W := Finset.univ.filter (fun f : ZMod t → Bool =>
    (∑ x, if f x then (1 : ℕ) else 0) = o) with hW
  have htpos : 0 < t := Nat.pos_of_ne_zero (NeZero.ne t)
  have hrotW : ∀ (f : ZMod t → Bool) (k : ℕ), f ∈ W → rot f k ∈ W := by
    intro f k hf
    have hf2 : (∑ x, if f x then (1 : ℕ) else 0) = o :=
      (Finset.mem_filter.mp hf).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have h := (Equiv.sum_comp (Equiv.addLeft ((k : ZMod t)))
      (fun y => if f y then (1 : ℕ) else 0)).trans hf2
    have heq : ∀ x : ZMod t, (if rot f k x then (1 : ℕ) else 0)
        = (if f (Equiv.addLeft (k : ZMod t) x) then (1 : ℕ) else 0) := by
      intro x
      rfl
    rw [Finset.sum_congr rfl (fun x _ => heq x)]
    exact h
  have hcardW : W.card = Nat.choose t o := by
    have hbij : W.card
        = (Finset.powersetCard o (Finset.univ : Finset (ZMod t))).card := by
      apply Finset.card_bij (fun f _ => Finset.univ.filter (fun x => f x = true))
      · intro f hf
        have hf2 : (∑ x, if f x then (1 : ℕ) else 0) = o :=
          (Finset.mem_filter.mp hf).2
        refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
        rw [Finset.card_filter]
        refine Eq.trans ?_ hf2
        apply Finset.sum_congr rfl
        intro x _
        cases f x <;> simp
      · intro f₁ _ f₂ _ hEq
        funext x
        have hx := Finset.ext_iff.mp hEq x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        cases h1 : f₁ x <;> cases h2 : f₂ x <;> simp_all
      · intro b hb
        have hbcard : b.card = o := (Finset.mem_powersetCard.mp hb).2
        refine ⟨fun x => decide (x ∈ b), ?_, ?_⟩
        · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          show (∑ x, if decide (x ∈ b) then (1 : ℕ) else 0) = o
          have hterm : ∀ x : ZMod t,
              (if decide (x ∈ b) then (1 : ℕ) else 0)
                = (if x ∈ b then (1 : ℕ) else 0) := by
            intro x
            by_cases hx : x ∈ b <;> simp [hx]
          rw [Finset.sum_congr rfl (fun x _ => hterm x), ← Finset.card_filter]
          have hfb : Finset.univ.filter (fun x => x ∈ b) = b := by
            ext x
            simp
          rw [hfb]
          exact hbcard
        · ext x
          simp
    rw [hbij, Finset.card_powersetCard, Finset.card_univ, ZMod.card]
  have hex : ∀ f ∈ W, ∃ k < t, goodAt f k := by
    intro f hf
    have hf2 : (∑ x, if f x then (1 : ℕ) else 0) = o :=
      (Finset.mem_filter.mp hf).2
    have hsumZ : (∑ x, if f x then (1 : ℤ) else 0) = (o : ℤ) := by
      have hcast : ((∑ x, if f x then (1 : ℕ) else 0 : ℕ) : ℤ)
          = ∑ x, if f x then (1 : ℤ) else 0 := by
        push_cast
        apply Finset.sum_congr rfl
        intro x _
        cases f x <;> simp
      rw [← hcast, hf2]
    have hS : 0 < psum f t := by
      rw [psum_eq, hsumZ]
      have h2oZ : (t : ℤ) < 2 * (o : ℤ) := by exact_mod_cast h2o
      linarith
    obtain ⟨k, hk_le, hk_good⟩ := exists_goodAt f hS
    by_cases hkt : k < t
    · exact ⟨k, hkt, hk_good⟩
    · have hk_eq : k = t := by omega
      refine ⟨0, htpos, ?_⟩
      rw [hk_eq] at hk_good
      intro j hjr hj0
      have hj := hk_good j hjr hj0
      refine lt_of_lt_of_eq hj ?_
      apply Finset.sum_congr rfl
      intro i _
      simp only [Nat.zero_add]
      rw [add_comm t i]
      exact congrArg incB (ext_add_t f i)
  have hex' : ∀ f : ZMod t → Bool, ∃ k, f ∈ W → k < t ∧ goodAt f k := by
    intro f
    by_cases hf : f ∈ W
    · obtain ⟨k, hk1, hk2⟩ := hex f hf
      exact ⟨k, fun _ => ⟨hk1, hk2⟩⟩
    · exact ⟨0, fun h => absurd h hf⟩
  choose kf hkf using hex'
  have hle1 : W.card ≤ ((W ×ˢ Finset.range t).filter
      (fun p => goodAt p.1 p.2)).card := by
    refine Finset.card_le_card_of_injOn (fun f => (f, kf f)) ?_ ?_
    · intro f hf
      refine Finset.mem_filter.mpr ⟨?_, (hkf f hf).2⟩
      exact Finset.mem_product.mpr ⟨hf, Finset.mem_range.mpr (hkf f hf).1⟩
    · intro f₁ _ f₂ _ h
      exact congrArg Prod.fst h
  have hcardPairs : ((W ×ˢ Finset.range t).filter
        (fun p => goodAt p.1 p.2)).card
      = ((W.filter good) ×ˢ Finset.range t).card := by
    apply Finset.card_bij (fun p _ => (rot p.1 p.2, p.2))
    · intro p hp
      have hpm := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
      have hpk : p.2 < t := Finset.mem_range.mp hpm.2
      refine Finset.mem_product.mpr ⟨?_, Finset.mem_range.mpr hpk⟩
      refine Finset.mem_filter.mpr ⟨hrotW p.1 p.2 hpm.1, ?_⟩
      exact (good_rot_iff p.1 p.2).mpr (Finset.mem_filter.mp hp).2
    · intro p hp q hq hEq
      have hpm := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
      have hqm := Finset.mem_product.mp (Finset.mem_filter.mp hq).1
      have hq_lt : q.2 < t := Finset.mem_range.mp hqm.2
      have hkEq : p.2 = q.2 := (Prod.ext_iff.mp hEq).2
      have hfst : rot p.1 p.2 = rot q.1 q.2 := (Prod.ext_iff.mp hEq).1
      rw [hkEq] at hfst
      have h := congrArg (fun g => rot g (t - q.2)) hfst
      rw [rot_t_sub p.1 q.2 (Nat.le_of_lt hq_lt),
        rot_t_sub q.1 q.2 (Nat.le_of_lt hq_lt)] at h
      exact Prod.ext_iff.mpr ⟨h, hkEq⟩
    · intro q hq
      have hqWg := Finset.mem_product.mp hq
      have hgW : q.1 ∈ W := (Finset.mem_filter.mp hqWg.1).1
      have hg_good : good q.1 := (Finset.mem_filter.mp hqWg.1).2
      have hqk : q.2 < t := Finset.mem_range.mp hqWg.2
      refine ⟨(rot q.1 (t - q.2), q.2), ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨hrotW q.1 (t - q.2) hgW, Finset.mem_range.mpr hqk⟩, ?_⟩
        rw [← good_rot_iff, rot_rot, show t - q.2 + q.2 = t by omega, rot_t]
        exact hg_good
      · refine Prod.ext_iff.mpr ⟨?_, rfl⟩
        rw [rot_rot, show t - q.2 + q.2 = t by omega, rot_t]
  calc Nat.choose t o = W.card := hcardW.symm
    _ ≤ ((W ×ˢ Finset.range t).filter (fun p => goodAt p.1 p.2)).card := hle1
    _ = ((W.filter good) ×ˢ Finset.range t).card := hcardPairs
    _ = (W.filter good).card * t := by
        rw [Finset.card_product, Finset.card_range]
    _ = t * (W.filter good).card := by rw [mul_comm]

end CollatzConjecture.BulkDelayMergeCycle
