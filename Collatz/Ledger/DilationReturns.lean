import Collatz.Ledger.EndpointFractionalMoment

/-!
# Multiplicatively separated starts in one predecessor set

Parity cylinders are affine. Two affine families whose slopes have distinct
parts coprime to six can therefore have at most one collision
at a specified pair of clocks in each cylinder. A finite density argument
then selects many multiplicatively separated starts in the same predecessor
set whose initial trajectories are pairwise disjoint.
-/

namespace CollatzConjecture.DilationReturns

open Function
open scoped Classical

/-- The paths meet at some two shortcut clocks at most `h`. -/
def MeetsWithin (h x y : ℕ) : Prop :=
  ∃ i j : Fin (h + 1), shortcutStep^[i.val] x = shortcutStep^[j.val] y

instance (h x y : ℕ) : Decidable (MeetsWithin h x y) := by
  unfold MeetsWithin
  infer_instance

private theorem affine_on_cylinder {i h : ℕ} (hi : i ≤ h) (a b r t : ℕ) :
    shortcutStep^[i] (a * (r + 2 ^ h * t) + b) =
      shortcutStep^[i] (a * r + b) +
        (2 ^ (h - i) * shortcutSlope i (a * r + b) * a) * t := by
  have hp : 2 ^ i * 2 ^ (h - i) = (2 : ℕ) ^ h := by
    rw [← pow_add, Nat.add_sub_of_le hi]
  rw [show a * (r + 2 ^ h * t) + b =
    (a * r + b) + 2 ^ i * (2 ^ (h - i) * a * t) by rw [← hp]; ring]
  rw [shortcutIterate_add_pow]
  ring

private theorem eq_of_two_affine_equalities {f g A B x y : ℕ} (hne : A ≠ B)
    (hx : f + A * x = g + B * x) (hy : f + A * y = g + B * y) : x = y := by
  zify at hx hy
  have hproduct : ((A : ℤ) - B) * ((x : ℤ) - y) = 0 := by
    linear_combination hx - hy
  rcases mul_eq_zero.mp hproduct with h | h
  · exact False.elim (hne (by exact_mod_cast sub_eq_zero.mp h))
  · exact_mod_cast sub_eq_zero.mp h

private theorem eq_of_collisions_on_cylinder
    {h i j a b c d n m : ℕ} (hi : i ≤ h) (hj : j ≤ h)
    (sep : ∀ u v w z : ℕ, 2 ^ u * 3 ^ v * a ≠ 2 ^ w * 3 ^ z * c)
    (hr : n % 2 ^ h = m % 2 ^ h)
    (hn : shortcutStep^[i] (a * n + b) = shortcutStep^[j] (c * n + d))
    (hm : shortcutStep^[i] (a * m + b) = shortcutStep^[j] (c * m + d)) :
    n = m := by
  let r := n % 2 ^ h
  have hn_div : r + 2 ^ h * (n / 2 ^ h) = n := Nat.mod_add_div n (2 ^ h)
  have hm_div : r + 2 ^ h * (m / 2 ^ h) = m := by
    dsimp [r]
    rw [hr, Nat.mod_add_div]
  have hn' := hn
  have hm' := hm
  rw [← hn_div, affine_on_cylinder hi a b, affine_on_cylinder hj c d] at hn'
  rw [← hm_div, affine_on_cylinder hi a b, affine_on_cylinder hj c d] at hm'
  have hcoeff :
      2 ^ (h - i) * shortcutSlope i (a * r + b) * a ≠
        2 ^ (h - j) * shortcutSlope j (c * r + d) * c := by
    simpa only [shortcutSlope_eq_three_pow] using
      sep (h - i) (shortcutOddCount i (a * r + b))
        (h - j) (shortcutOddCount j (c * r + d))
  have hquot := eq_of_two_affine_equalities hcoeff hn' hm'
  calc
    n = r + 2 ^ h * (n / 2 ^ h) := hn_div.symm
    _ = r + 2 ^ h * (m / 2 ^ h) := by rw [hquot]
    _ = m := hm_div

/-- Bound the number of bases of an early meeting, on any finite sample.
The separation hypothesis expresses disjointness of the two slope classes. -/
theorem affineMeetingBases_card_le (sample : Finset ℕ) (h a b c d : ℕ)
    (sep : ∀ u v w z : ℕ, 2 ^ u * 3 ^ v * a ≠ 2 ^ w * 3 ^ z * c) :
    (sample.filter fun n => MeetsWithin h (a * n + b) (c * n + d)).card ≤
      2 ^ h * (h + 1) ^ 2 := by
  classical
  let hits := sample.filter fun n => MeetsWithin h (a * n + b) (c * n + d)
  have hitting (n : hits) : MeetsWithin h (a * n.val + b) (c * n.val + d) :=
    (Finset.mem_filter.mp n.property).2
  let clock (n : hits) : Fin (h + 1) × Fin (h + 1) :=
    ⟨(hitting n).choose, (hitting n).choose_spec.choose⟩
  have meeting (n : hits) :
      shortcutStep^[(clock n).1.val] (a * n.val + b) =
        shortcutStep^[(clock n).2.val] (c * n.val + d) :=
    (hitting n).choose_spec.choose_spec
  let label (n : hits) : Fin (2 ^ h) × (Fin (h + 1) × Fin (h + 1)) :=
    ⟨⟨n.val % 2 ^ h, Nat.mod_lt _ (by positivity)⟩, clock n⟩
  have hinj : Injective label := by
    intro n m he
    apply Subtype.ext
    have hr : n.val % 2 ^ h = m.val % 2 ^ h :=
      congrArg (fun z => z.1.val) he
    have hc : clock n = clock m := congrArg Prod.snd he
    refine eq_of_collisions_on_cylinder (Nat.le_of_lt_succ (clock n).1.isLt)
      (Nat.le_of_lt_succ (clock n).2.isLt) sep hr (meeting n) ?_
    rw [hc]
    exact meeting m
  simpa only [Fintype.card_coe, Fintype.card_prod, Fintype.card_fin, pow_two, ← mul_assoc] using
    Fintype.card_le_of_injective label hinj

private theorem prime_pow_separated {p e f : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hp3 : p ≠ 3) (hef : e < f) (u v w z : ℕ) :
    2 ^ u * 3 ^ v * p ^ e ≠ 2 ^ w * 3 ^ z * p ^ f := by
  intro he
  have hd : f = e + (f - e) := by omega
  have he' : 2 ^ u * 3 ^ v * p ^ e =
      (2 ^ w * 3 ^ z * p ^ (f - e)) * p ^ e := by
    calc
      _ = 2 ^ w * 3 ^ z * p ^ f := he
      _ = 2 ^ w * 3 ^ z * (p ^ e * p ^ (f - e)) := by rw [← pow_add, ← hd]
      _ = _ := by ring
  have hcancel := Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos e) he'
  have hdiv : p ∣ 2 ^ u * 3 ^ v := by
    rw [hcancel]
    exact dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) _
  rcases hp.dvd_mul.mp hdiv with h | h
  · exact hp2 ((Nat.dvd_prime Nat.prime_two).mp (hp.dvd_of_dvd_pow h) |>.resolve_left hp.ne_one)
  · exact hp3 ((Nat.dvd_prime Nat.prime_three).mp (hp.dvd_of_dvd_pow h) |>.resolve_left hp.ne_one)

/-- Two distinct powers of a prime outside two and three have separated slopes. -/
theorem primePowerMeetingBases_card_le (sample : Finset ℕ) (h : ℕ)
    {p e f : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3) (hef : e < f) :
    (sample.filter fun n => MeetsWithin h (p ^ e * n) (p ^ f * n)).card ≤
      2 ^ h * (h + 1) ^ 2 := by
  simpa only [add_zero] using
    affineMeetingBases_card_le sample h (p ^ e) 0 (p ^ f) 0
      (prime_pow_separated hp hp2 hp3 hef)

/-- The affine slopes belonging to two distinct multipliers prime to six
cannot coincide, even at unequal shortcut clocks. -/
theorem slopes_ne_of_coprime_six {a c : ℕ} (ha : a.Coprime 6)
    (hc : c.Coprime 6) (hne : a ≠ c) (u v w z : ℕ) :
    2 ^ u * 3 ^ v * a ≠ 2 ^ w * 3 ^ z * c := by
  intro he
  have ha2 := ha.coprime_dvd_right (by decide : 2 ∣ 6)
  have ha3 := ha.coprime_dvd_right (by decide : 3 ∣ 6)
  have hc2 := hc.coprime_dvd_right (by decide : 2 ∣ 6)
  have hc3 := hc.coprime_dvd_right (by decide : 3 ∣ 6)
  apply hne
  apply Nat.dvd_antisymm
  · exact ((ha2.pow_right w).mul_right (ha3.pow_right z)).dvd_of_dvd_mul_left
      (he ▸ dvd_mul_left a (2 ^ u * 3 ^ v))
  · exact ((hc2.pow_right u).mul_right (hc3.pow_right v)).dvd_of_dvd_mul_left
      (he.symm ▸ dvd_mul_left c (2 ^ w * 3 ^ z))

private theorem scaled_endpoint {h i : ℕ} (hi : i ≤ h) (a n : ℕ) :
    (2 : ℝ)^h * (shortcutStep^[i] (a * n) : ℝ) =
      ((2 ^ (h - i) * 3 ^ shortcutOddCount i (a * n) * a : ℕ) : ℝ) * (n : ℝ) +
        (2 : ℝ)^h * shortcutAbsoluteEndpointError i (a * n) := by
  have hp : (2 : ℝ)^h = (2 : ℝ)^(h - i) * (2 : ℝ)^i := by
    rw [← pow_add, Nat.sub_add_cancel hi]
  calc
    _ = (2 : ℝ)^h * ((3 : ℝ)^shortcutOddCount i (a * n) * ((a * n : ℕ) : ℝ) /
          (2 : ℝ)^i + shortcutAbsoluteEndpointError i (a * n)) := by
      rw [shortcutAbsoluteEndpointError_eq]
      ring
    _ = _ := by
      rw [mul_add]
      congr 1
      push_cast
      rw [hp]
      field_simp

/-- Small affine errors on the two prefixes prohibit any early meeting.
After clearing the common clock denominator, the homogeneous parts differ
by a nonzero integer multiple of the shared base. -/
theorem noMeeting_of_small_errors {h n a c : ℕ} (ha : a.Coprime 6)
    (hc : c.Coprime 6) (hne : a ≠ c)
    (ea : ∀ i ≤ h, (2 : ℝ)^h * shortcutAbsoluteEndpointError i (a * n) < (n : ℝ))
    (ec : ∀ j ≤ h, (2 : ℝ)^h * shortcutAbsoluteEndpointError j (c * n) < (n : ℝ)) :
    ¬MeetsWithin h (a * n) (c * n) := by
  rintro ⟨i, j, hmeet⟩
  have hi := Nat.le_of_lt_succ i.isLt
  have hj := Nat.le_of_lt_succ j.isLt
  let A : ℕ := 2 ^ (h - i.val) * 3 ^ shortcutOddCount i.val (a * n) * a
  let B : ℕ := 2 ^ (h - j.val) * 3 ^ shortcutOddCount j.val (c * n) * c
  have hsep : A ≠ B := slopes_ne_of_coprime_six ha hc hne _ _ _ _
  have hEq : (A : ℝ) * (n : ℝ) + (2 : ℝ)^h * shortcutAbsoluteEndpointError i.val (a * n) =
      (B : ℝ) * (n : ℝ) + (2 : ℝ)^h * shortcutAbsoluteEndpointError j.val (c * n) := by
    rw [← scaled_endpoint hi, ← scaled_endpoint hj, hmeet]
  rcases lt_or_gt_of_ne hsep with hlt | hgt
  · have hab : ((A : ℝ) + 1) * (n : ℝ) ≤ (B : ℝ) * (n : ℝ) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hlt) (by positivity)
    have hpos : 0 ≤ (2 : ℝ)^h * shortcutAbsoluteEndpointError j.val (c * n) :=
      mul_nonneg (by positivity) (shortcutAbsoluteEndpointError_nonneg _ _)
    linarith only [hab, hEq, hpos, ea i.val hi]
  · have hba : ((B : ℝ) + 1) * (n : ℝ) ≤ (A : ℝ) * (n : ℝ) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hgt) (by positivity)
    have hpos : 0 ≤ (2 : ℝ)^h * shortcutAbsoluteEndpointError i.val (a * n) :=
      mul_nonneg (by positivity) (shortcutAbsoluteEndpointError_nonneg _ _)
    linarith only [hba, hEq, hpos, ec j.val hj]

open Finset

/-- The two counts of the same incidence relation yield a lower bound for
the number of bases with at least `r` successful multipliers. -/
theorem many_returns_card_budget (sample multipliers : Finset ℕ)
    (hit : ℕ → ℕ → Prop) [DecidableRel hit] (r floorCount : ℕ)
    (hfloor : ∀ a ∈ multipliers, floorCount ≤ (sample.filter fun n => hit a n).card) :
    multipliers.card * floorCount ≤
      (r - 1) * sample.card + multipliers.card *
        (sample.filter fun n => r ≤ (multipliers.filter fun a => hit a n).card).card := by
  let good := sample.filter fun n => r ≤ (multipliers.filter fun a => hit a n).card
  have hgood : good ⊆ sample := filter_subset _ _
  have hterms (n : ℕ) (hn : n ∈ sample) :
      (multipliers.filter fun a => hit a n).card ≤
        (r - 1) + if n ∈ good then multipliers.card else 0 := by
    by_cases hg : n ∈ good
    · simp only [hg, ite_true]
      exact (card_filter_le _ _).trans (Nat.le_add_left _ _)
    · have hlt : (multipliers.filter fun a => hit a n).card < r :=
        Nat.lt_of_not_ge fun h => hg (mem_filter.mpr ⟨hn, h⟩)
      simpa [hg] using Nat.le_pred_of_lt hlt
  calc
    multipliers.card * floorCount = ∑ _a ∈ multipliers, floorCount := by simp
    _ ≤ ∑ a ∈ multipliers, (sample.filter fun n => hit a n).card := sum_le_sum hfloor
    _ = ∑ n ∈ sample, (multipliers.filter fun a => hit a n).card := by
      simp only [card_filter]
      rw [sum_comm]
    _ ≤ ∑ n ∈ sample, ((r - 1) + if n ∈ good then multipliers.card else 0) :=
      sum_le_sum hterms
    _ = _ := by
      rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← sum_filter,
        filter_mem_eq_inter, inter_eq_right.mpr hgood, sum_const, nsmul_eq_mul]
      simp [good, Nat.mul_comm]

noncomputable def qualifiedMultipliers (multipliers : Finset ℕ) (h n : ℕ) (P : ℕ → Prop) :
    Finset ℕ :=
  multipliers.filter fun a => P (a * n) ∧
    ∀ i : Fin (h + 1), (2 : ℝ)^h * shortcutAbsoluteEndpointError i.val (a * n) < (n : ℝ)

/-- Retained multipliers give disjoint prefixes through the stated clock. -/
theorem qualifiedMultipliers_pairwise (multipliers : Finset ℕ) (h n : ℕ) (P : ℕ → Prop)
    (hcop : ∀ a ∈ multipliers, a.Coprime 6) :
    (qualifiedMultipliers multipliers h n P : Set ℕ).Pairwise
      (fun a c => ¬MeetsWithin h (a * n) (c * n)) := by
  intro a ha c hc hne
  obtain ⟨ha₀, _, hea⟩ := mem_filter.mp ha
  obtain ⟨hc₀, _, hec⟩ := mem_filter.mp hc
  exact noMeeting_of_small_errors (hcop a ha₀) (hcop c hc₀) hne
    (fun i hi => hea ⟨i, Nat.lt_succ_of_le hi⟩) (fun j hj => hec ⟨j, Nat.lt_succ_of_le hj⟩)

private theorem absoluteError_add_period (t x k : ℕ) :
    shortcutAbsoluteEndpointError t (x + 2 ^ t * k) =
      shortcutAbsoluteEndpointError t x := by
  rw [shortcutAbsoluteEndpointError_eq, shortcutAbsoluteEndpointError_eq,
    shortcutIterate_add_pow, shortcutOddCount_add_pow, shortcutSlope_eq_three_pow]
  push_cast
  field_simp
  ring

private theorem absoluteError_mod (t x : ℕ) :
    shortcutAbsoluteEndpointError t (x % 2 ^ t) = shortcutAbsoluteEndpointError t x := by
  simpa only [Nat.mod_add_div] using (absoluteError_add_period t (x % 2 ^ t) (x / 2 ^ t)).symm

private theorem oddMultiplier_firstMoment_period (t a b : ℕ) (ha : a.Coprime 2) :
    (∑ j ∈ range (2 ^ t), shortcutAbsoluteEndpointError t (a * j + b)) =
      (2 : ℝ)^t * (t : ℝ) / 4 := by
  let modulus := (2 : ℕ)^t
  let perm (i : Fin modulus) : Fin modulus :=
    ⟨(a * i.val + b) % modulus, Nat.mod_lt _ (by dsimp [modulus]; positivity)⟩
  have hinj : Injective perm := by
    intro i j he
    apply Fin.ext
    have hmod : a * i.val + b ≡ a * j.val + b [MOD modulus] := congrArg Fin.val he
    have hij := (Nat.ModEq.add_right_cancel' b hmod).cancel_left_of_coprime (ha.pow_right t).symm
    change i.val % modulus = j.val % modulus at hij
    simpa only [Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] using hij
  have hsurj := Finite.surjective_of_injective hinj
  have hshift :
      (∑ j ∈ range modulus, shortcutAbsoluteEndpointError t j) =
        ∑ j ∈ range modulus, shortcutAbsoluteEndpointError t (j + 1) := by
    have he : shortcutAbsoluteEndpointError t modulus = shortcutAbsoluteEndpointError t 0 := by
      simpa [modulus] using absoluteError_add_period t 0 1
    have h₁ := sum_range_succ (shortcutAbsoluteEndpointError t) modulus
    have h₂ := sum_range_succ' (shortcutAbsoluteEndpointError t) modulus
    linarith only [h₁, h₂, he]
  calc
    _ = ∑ j ∈ range modulus, shortcutAbsoluteEndpointError t j := by
      apply sum_bij (fun j _ => (a*j+b) % modulus)
      · intro j _
        exact mem_range.mpr (Nat.mod_lt _ (by dsimp [modulus]; positivity))
      · intro i hi j hj hij
        let x : Fin modulus := ⟨i, mem_range.mp hi⟩
        let y : Fin modulus := ⟨j, mem_range.mp hj⟩
        exact congrArg Fin.val (hinj (Fin.ext hij : perm x = perm y))
      · intro j hj
        obtain ⟨i, hi⟩ := hsurj ⟨j, mem_range.mp hj⟩
        exact ⟨i.val, mem_range.mpr i.isLt, congrArg Fin.val hi⟩
      · intro j _
        exact (absoluteError_mod t (a*j+b)).symm
    _ = _ := hshift.trans (shortcut_fullDyadic_absoluteEndpointError_sum t)

private theorem oddMultiplier_firstMoment_blocks (t a b J : ℕ) (ha : a.Coprime 2) :
    (∑ j ∈ range (2 ^ t * J), shortcutAbsoluteEndpointError t (a * j + b)) =
      (2 : ℝ)^t * (J : ℝ) * (t : ℝ) / 4 := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [Nat.mul_succ, sum_range_add, ih]
    have hsum :
        (∑ j ∈ range (2 ^ t), shortcutAbsoluteEndpointError t (a * (2 ^ t * J + j) + b)) =
          (2 : ℝ)^t * (t : ℝ) / 4 := by
      simpa only [mul_add, add_assoc, add_comm, add_left_comm] using
        oddMultiplier_firstMoment_period t a (a * (2 ^ t * J) + b) ha
    rw [hsum, Nat.cast_succ]
    ring

/-- A complete block remains a complete block for affine endpoint errors
under any odd multiplier and any shift. -/
theorem oddMultiplier_firstMoment {t L : ℕ} (h : t ≤ L) (a b : ℕ) (ha : a.Coprime 2) :
    (∑ j ∈ range (2 ^ L), shortcutAbsoluteEndpointError t (a * j + b)) =
      (2 : ℝ)^L * (t : ℝ) / 4 := by
  convert oddMultiplier_firstMoment_blocks t a b (2 ^ (L-t)) ha using 1
  · rw [← pow_add, Nat.add_sub_of_le h]
  · rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_add, Nat.add_sub_of_le h]

private noncomputable def prefixErrors (h x : ℕ) : ℝ :=
  ∑ t ∈ range (h + 1), shortcutAbsoluteEndpointError t x

private noncomputable def badBases (h L a : ℕ) : Finset ℕ :=
  (range (2 ^ L)).filter fun j =>
    (2 : ℝ)^L ≤ (2 : ℝ)^h * prefixErrors h (a * (2 ^ L + j))

/-- A first-moment bound over all clocks discards at most this many base
indices from a dyadic shell for each fixed odd multiplier. -/
theorem badBases_card_le {h L a : ℕ} (hL : h ≤ L) (ha : a.Coprime 2) :
    (badBases h L a).card ≤ 2 ^ h * (h + 1) ^ 2 := by
  let f (j : ℕ) := prefixErrors h (a * (2 ^ L + j))
  have hnonneg (j : ℕ) : 0 ≤ f j :=
    sum_nonneg fun t _ => shortcutAbsoluteEndpointError_nonneg t _
  have hmoment : (∑ j ∈ range (2 ^ L), f j) ≤ (2 : ℝ)^L * ((h + 1 : ℕ) : ℝ)^2 := by
    dsimp only [f, prefixErrors]
    rw [sum_comm]
    calc
      _ ≤ ∑ _t ∈ range (h + 1), (2 : ℝ)^L * ((h + 1 : ℕ) : ℝ) := by
        apply sum_le_sum
        intro t ht
        have ht' := mem_range.mp ht
        simp_rw [Nat.mul_add, Nat.add_comm (a * 2 ^ L)]
        rw [oddMultiplier_firstMoment (by omega : t ≤ L) a (a * 2 ^ L) ha]
        apply (div_le_self (by positivity) (by norm_num)).trans
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast ht'.le) (by positivity)
      _ = _ := by
        rw [sum_const, card_range, nsmul_eq_mul]
        ring
  have hcard :
      ((badBases h L a).card : ℝ) * (2 : ℝ)^L ≤
        (2 : ℝ)^L * ((2 : ℝ)^h * ((h + 1 : ℕ) : ℝ)^2) := by
    calc
      _ = ∑ _j ∈ badBases h L a, (2 : ℝ)^L := by simp
      _ ≤ ∑ j ∈ badBases h L a, (2 : ℝ)^h * f j :=
        sum_le_sum fun j hj => (mem_filter.mp hj).2
      _ ≤ ∑ j ∈ range (2 ^ L), (2 : ℝ)^h * f j :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun j _ _ =>
          mul_nonneg (by positivity) (hnonneg j)
      _ ≤ _ := by
        rw [← mul_sum, mul_left_comm ((2 : ℝ)^L)]
        exact mul_le_mul_of_nonneg_left hmoment (by positivity)
  rw [mul_comm ((badBases h L a).card : ℝ)] at hcard
  have hreal := le_of_mul_le_mul_left hcard (by positivity : 0 < (2 : ℝ)^L)
  exact_mod_cast hreal

private theorem qualifies_of_not_bad {h L a j : ℕ} {P : ℕ → Prop} {multipliers : Finset ℕ}
    (hj : j ∈ range (2 ^ L)) (ha : a ∈ multipliers) (hP : P (a * (2 ^ L + j)))
    (hb : j ∉ badBases h L a) :
    a ∈ qualifiedMultipliers multipliers h (2 ^ L + j) P := by
  have hsum : (2 : ℝ)^h * prefixErrors h (a * (2 ^ L + j)) < (2 : ℝ)^L :=
    lt_of_not_ge fun h => hb (mem_filter.mpr ⟨hj, h⟩)
  apply mem_filter.mpr
  refine ⟨ha, hP, fun i => ?_⟩
  have hterm : shortcutAbsoluteEndpointError i.val (a * (2 ^ L + j)) ≤
      prefixErrors h (a * (2 ^ L + j)) :=
    single_le_sum (fun t _ => shortcutAbsoluteEndpointError_nonneg t _) (mem_range.mpr i.isLt)
  apply (mul_le_mul_of_nonneg_left hterm (by positivity)).trans_lt
  exact hsum.trans_le (by exact_mod_cast Nat.le_add_right (2 ^ L) j)

/-- The external input is a per-multiplier target count on the dyadic shell.
The checked conclusion gives many bases with at least `r` retained starts.
For each such base those starts have pairwise disjoint shortcut prefixes
by `qualifiedMultipliers_pairwise`. -/
theorem dilation_returns_card_budget {h L : ℕ} (hL : h ≤ L)
    (multipliers : Finset ℕ) (P : ℕ → Prop) (r floorCount : ℕ)
    (hcop : ∀ a ∈ multipliers, a.Coprime 6)
    (hfloor : ∀ a ∈ multipliers, floorCount + 2 ^ h * (h + 1) ^ 2 ≤
      ((range (2 ^ L)).filter fun j => P (a * (2 ^ L + j))).card) :
    multipliers.card * floorCount ≤ (r - 1) * 2 ^ L + multipliers.card *
      ((range (2 ^ L)).filter fun j =>
        r ≤ (qualifiedMultipliers multipliers h (2 ^ L + j) P).card).card := by
  let hit (a j : ℕ) := a ∈ qualifiedMultipliers multipliers h (2 ^ L + j) P
  let decideHit : DecidableRel hit := fun a j => inferInstanceAs
    (Decidable (a ∈ qualifiedMultipliers multipliers h (2 ^ L + j) P))
  have hkeep (a : ℕ) (ha : a ∈ multipliers) :
      floorCount ≤ ((range (2 ^ L)).filter fun j => hit a j).card := by
    let old := (range (2 ^ L)).filter fun j => P (a * (2 ^ L + j))
    let kept := (range (2 ^ L)).filter fun j => hit a j
    have cover : old ⊆ kept ∪ badBases h L a := by
      intro j hj
      obtain ⟨hj₀, hjP⟩ := mem_filter.mp hj
      by_cases hb : j ∈ badBases h L a
      · exact mem_union.mpr (Or.inr hb)
      · exact mem_union.mpr (Or.inl (mem_filter.mpr
          ⟨hj₀, qualifies_of_not_bad hj₀ ha hjP hb⟩))
    have hupper : old.card ≤ kept.card + (badBases h L a).card :=
      (card_le_card cover).trans (card_union_le _ _)
    have hlower : floorCount + 2 ^ h * (h + 1) ^ 2 ≤ old.card := hfloor a ha
    have hbad := badBases_card_le hL ((hcop a ha).coprime_dvd_right (by decide : 2 ∣ 6))
    change floorCount ≤ kept.card
    omega
  have hfilter (j : ℕ) :
      (multipliers.filter fun a => hit a j) =
        qualifiedMultipliers multipliers h (2 ^ L + j) P := by
    ext a
    simp only [mem_filter, hit]
    exact ⟨And.right, fun ha => ⟨(mem_filter.mp ha).1, ha⟩⟩
  have hcount := @many_returns_card_budget (range (2 ^ L)) multipliers hit decideHit r floorCount hkeep
  rw [card_range] at hcount
  exact hcount.trans_eq (congrArg
    (fun good : Finset ℕ => (r - 1) * 2 ^ L + multipliers.card * good.card)
    (Finset.ext fun j => by simp only [mem_filter, hfilter]))

#print axioms affineMeetingBases_card_le
#print axioms primePowerMeetingBases_card_le
#print axioms slopes_ne_of_coprime_six
#print axioms noMeeting_of_small_errors
#print axioms many_returns_card_budget
#print axioms qualifiedMultipliers_pairwise
#print axioms oddMultiplier_firstMoment
#print axioms badBases_card_le
#print axioms dilation_returns_card_budget

end CollatzConjecture.DilationReturns
