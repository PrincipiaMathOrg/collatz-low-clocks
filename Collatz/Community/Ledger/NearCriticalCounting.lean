import Collatz.Community.Ledger.CyclicCollisionMatching
import Collatz.Community.Ledger.CyclicCollisionProbability
import Collatz.Community.Ledger.FixedCompositionMass

open MeasureTheory ProbabilityTheory
open scoped BigOperators unitInterval

namespace CollatzConjecture.NearCriticalCounting

open CyclicCollisionMatching CyclicCollisionProbability FixedCompositionMass

theorem equality_probability_le {α : Type*} [Fintype α] [DecidableEq α]
    (τ : Equiv.Perm α) (S : Finset α) (hne : ∀ i ∈ S, τ i ≠ i)
    (p : I) (hp0 : (1 : ℝ) / 3 ≤ p) (hp1 : (p : ℝ) ≤ 2 / 3)
    (r : ℕ) (hr : 3 * r ≤ S.card) :
    (Measure.infinitePi (fun _ : α => bernoulliMeasure true false p)).real
      {ω | ∀ i ∈ S, ω i = ω (τ i)} ≤ (5 / 9 : ℝ) ^ r := by
  obtain ⟨T, hTS, hd, hc⟩ := exists_disjoint_pairs τ S
  have hneT : ∀ i ∈ T, τ i ≠ i := fun i hi => hne i (hTS hi)
  have hq : (p : ℝ) ^ 2 + (1 - (p : ℝ)) ^ 2 ≤ 5 / 9 := by
    have hprod : 0 ≤ ((p : ℝ) - 1 / 3) * (2 / 3 - (p : ℝ)) :=
      mul_nonneg (sub_nonneg.mpr hp0) (sub_nonneg.mpr hp1)
    nlinarith
  have hrT : r ≤ T.card := by omega
  calc
    _ ≤ (Measure.infinitePi (fun _ : α => bernoulliMeasure true false p)).real
        {ω | ∀ i ∈ T, ω i = ω (τ i)} :=
      measureReal_mono (by intro ω hω i hi; exact hω i (hTS hi))
    _ = ((p : ℝ) ^ 2 + (1 - (p : ℝ)) ^ 2) ^ T.card :=
      bernoulli_pair_equality_real τ T hneT hd p
    _ ≤ (5 / 9 : ℝ) ^ T.card := by gcongr
    _ ≤ _ := pow_le_pow_of_le_one (by norm_num) (by norm_num) hrT

def collisionEvent (k L : ℕ) (i j : ZMod k) : Set (ZMod k → Bool) :=
  {ω | ∀ r : Fin L, ω (i + (r.val : ZMod k)) = ω (j + (r.val : ZMod k))}

theorem collision_probability_le (k L r : ℕ) [NeZero k]
    (hL : L ≤ k) (hr : 3 * r ≤ L) (i j : ZMod k) (hij : i ≠ j)
    (p : I) (hp0 : (1 : ℝ) / 3 ≤ p) (hp1 : (p : ℝ) ≤ 2 / 3) :
    (Measure.infinitePi (fun _ : ZMod k => bernoulliMeasure true false p)).real
      (collisionEvent k L i j) ≤ (5 / 9 : ℝ) ^ r := by
  classical
  let f : Fin L → ZMod k := fun t => i + (t.val : ZMod k)
  let S := Finset.univ.image f
  let τ := Equiv.addRight (j - i)
  have hinj : Function.Injective f := by
    intro u v h
    have hz : (u.val : ZMod k) = (v.val : ZMod k) := add_left_cancel h
    have hv := congrArg ZMod.val hz
    rw [ZMod.val_natCast_of_lt (lt_of_lt_of_le u.isLt hL),
      ZMod.val_natCast_of_lt (lt_of_lt_of_le v.isLt hL)] at hv
    exact Fin.ext hv
  have hcard : S.card = L := by
    dsimp [S]
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hne : ∀ x ∈ S, τ x ≠ x := by
    intro x _ hx
    have h : x + (j - i) = x := hx
    have hd : j - i = 0 := by linear_combination h
    exact hij (sub_eq_zero.mp hd).symm
  have he : collisionEvent k L i j =
      {ω | ∀ x ∈ S, ω x = ω (τ x)} := by
    ext ω
    simp only [collisionEvent, Set.mem_ofPred_eq]
    constructor
    · intro h x hx
      obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hx
      have ht := h t
      have hτ : τ (f t) = j + (t.val : ZMod k) := by
        change i + (t.val : ZMod k) + (j - i) = _
        ring
      simpa only [hτ] using ht
    · intro h t
      have hx : f t ∈ S := Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩
      have ht := h (f t) hx
      have hτ : τ (f t) = j + (t.val : ZMod k) := by
        change i + (t.val : ZMod k) + (j - i) = _
        ring
      simpa only [hτ] using ht
  rw [he]
  exact equality_probability_le τ S hne p hp0 hp1 r (by omega)

#print axioms equality_probability_le
#print axioms collision_probability_le


def collisionScale (k : ℕ) : ℕ := Nat.log2 k + 1
def blockLength (k : ℕ) : ℕ := 32 * collisionScale k

theorem counting_budget (k : ℕ) :
    (k : ℝ) ^ 2 * (k + 1) * (5 / 9 : ℝ) ^ (8 * collisionScale k) < 1 := by
  let t := collisionScale k
  have ht : 1 ≤ t := by simp [t, collisionScale]
  have hk : k < 2 ^ t := by
    simpa only [t, collisionScale, Nat.log2_eq_log_two] using
      (Nat.lt_pow_succ_log_self (by decide : 1 < 2) k)
  have hkQ : (k : ℝ) ≤ (2 : ℝ) ^ t := by exact_mod_cast hk.le
  have hk1Q : (k : ℝ) + 1 ≤ (2 : ℝ) ^ t := by
    exact_mod_cast (show k + 1 ≤ 2 ^ t by omega)
  have hpow : ((8 : ℝ) * (5 / 9 : ℝ) ^ 8) ^ t < 1 := by
    have hm := pow_le_pow_of_le_one
      (by norm_num : (0 : ℝ) ≤ 8 * (5 / 9 : ℝ) ^ 8)
      (by norm_num : (8 : ℝ) * (5 / 9 : ℝ) ^ 8 ≤ 1) ht
    exact hm.trans_lt (by norm_num)
  have he : ((2 : ℝ) ^ t) ^ 3 = (8 : ℝ) ^ t := by
    rw [← pow_mul, Nat.mul_comm t 3, pow_mul]
    norm_num
  calc
    _ ≤ ((2 : ℝ) ^ t) ^ 2 * ((2 : ℝ) ^ t) * (5 / 9 : ℝ) ^ (8 * t) := by
      gcongr
    _ = ((8 : ℝ) * (5 / 9 : ℝ) ^ 8) ^ t := by
      rw [show ((2 : ℝ) ^ t) ^ 2 * (2 : ℝ) ^ t = ((2 : ℝ) ^ t) ^ 3 by ring,
        he, pow_mul, ← mul_pow]
    _ < 1 := hpow

theorem exists_fixed_composition_distinct_blocks (k m L r : ℕ) [NeZero k]
    (hL : L ≤ k) (hr : 3 * r ≤ L) (p : I)
    (hp0 : (1 : ℝ) / 3 ≤ p) (hp1 : (p : ℝ) ≤ 2 / 3)
    (hmean : (k : ℝ) * p = m)
    (hbudget : (k : ℝ) ^ 2 * (k + 1) * (5 / 9 : ℝ) ^ r < 1) :
    ∃ ω : ZMod k → Bool,
      Set.ncard {i | ω i = true} = m ∧
      Function.Injective (fun i : ZMod k =>
        fun t : Fin L => ω (i + (t.val : ZMod k))) := by
  classical
  let μ := Measure.infinitePi (fun _ : ZMod k => bernoulliMeasure true false p)
  let W : Set (ZMod k → Bool) := {ω | Set.ncard {i | ω i = true} = m}
  let B : Set (ZMod k → Bool) :=
    ⋃ i : ZMod k, ⋃ j : ZMod k, if i = j then ∅ else collisionEvent k L i j
  have hcoll : ∀ i j : ZMod k,
      μ.real (if i = j then ∅ else collisionEvent k L i j) ≤ (5 / 9 : ℝ) ^ r := by
    intro i j
    by_cases h : i = j
    · simp only [h, ite_true, measureReal_empty]
      positivity
    · simp only [h, ite_false]
      exact collision_probability_le k L r hL hr i j h p hp0 hp1
  have hbad : μ.real B ≤ (k : ℝ) ^ 2 * (5 / 9 : ℝ) ^ r := by
    calc
      _ ≤ ∑ i : ZMod k, μ.real
          (⋃ j : ZMod k, if i = j then ∅ else collisionEvent k L i j) :=
        measureReal_iUnion_fintype_le _
      _ ≤ ∑ i : ZMod k, ∑ j : ZMod k, (5 / 9 : ℝ) ^ r := by
        apply Finset.sum_le_sum
        intro i _
        exact (measureReal_iUnion_fintype_le _).trans
          (Finset.sum_le_sum (fun j _ => hcoll i j))
      _ = _ := by simp [ZMod.card, pow_two, mul_assoc]
  have hp : (0 : ℝ) < p := by linarith
  have h1 : (p : ℝ) < 1 := by linarith
  have hmk : m ≤ k := by
    have hQ : (m : ℝ) ≤ k := by nlinarith [p.property.2]
    exact_mod_cast hQ
  have hmass : 1 ≤ (k + 1 : ℕ) * μ.real W := by
    rw [show μ.real W = mass k p m by
      simpa only [μ, W, ZMod.card, mass] using composition_mass (α := ZMod k) p m]
    exact mode_mass_lower k m p hp h1 hmk hmean
  by_contra hn
  push Not at hn
  have hsub : W ⊆ B := by
    intro ω hω
    have hni := hn ω hω
    simp only [Function.Injective] at hni
    push Not at hni
    obtain ⟨i, j, he, hij⟩ := hni
    apply Set.mem_iUnion.mpr
    refine ⟨i, Set.mem_iUnion.mpr ⟨j, ?_⟩⟩
    simp only [hij, ite_false]
    intro t
    exact congrFun he t
  have hle := measureReal_mono (μ := μ) hsub
  have hmul := mul_le_mul_of_nonneg_left (hle.trans hbad)
    (show (0 : ℝ) ≤ (k + 1 : ℕ) by positivity)
  push_cast at hmass hmul
  nlinarith only [hmass, hmul, hbudget]

#print axioms counting_budget
#print axioms exists_fixed_composition_distinct_blocks



theorem thirty_two_le_power (t : ℕ) (ht : 10 ≤ t) : 32 * t ≤ 2 ^ (t - 1) := by
  induction t, ht using Nat.le_induction with
  | base => norm_num
  | succ t ht ih =>
    have he : 2 ^ (t + 1 - 1) = 2 * 2 ^ (t - 1) := by
      rw [show t + 1 - 1 = (t - 1) + 1 by omega, pow_succ]
      omega
    rw [he]
    omega

theorem blockLength_le (k : ℕ) (hk : 512 ≤ k) : blockLength k ≤ k := by
  have hk0 : k ≠ 0 := by omega
  have hlog : 9 ≤ Nat.log2 k := (Nat.le_log2 hk0).mpr (by norm_num; exact hk)
  have hp : 2 ^ Nat.log2 k ≤ k := by
    rw [Nat.log2_eq_log_two]
    exact Nat.pow_log_le_self 2 hk0
  have hb := thirty_two_le_power (collisionScale k) (by dsimp [collisionScale]; omega)
  have he : collisionScale k - 1 = Nat.log2 k := by simp [collisionScale]
  have hb' : blockLength k ≤ 2 ^ Nat.log2 k := by
    simpa only [blockLength, he] using hb
  exact hb'.trans hp

theorem exists_logarithmic_distinct_blocks (k m : ℕ) (hk : 512 ≤ k)
    (hmlo : k ≤ 3 * m) (hmhi : 3 * m ≤ 2 * k) :
    ∃ ω : ZMod k → Bool,
      Set.ncard {i | ω i = true} = m ∧
      Function.Injective (fun i : ZMod k =>
        fun t : Fin (blockLength k) => ω (i + (t.val : ZMod k))) := by
  have hk0 : 0 < k := by omega
  let : NeZero k := ⟨by omega⟩
  have hkQ : (0 : ℝ) < k := by exact_mod_cast hk0
  have hm0 : (0 : ℝ) ≤ (m : ℝ) / k := by positivity
  have hm1 : (m : ℝ) / k ≤ 1 := (div_le_one hkQ).mpr (by exact_mod_cast (show m ≤ k by omega))
  let p : I := ⟨(m : ℝ) / k, hm0, hm1⟩
  have hp0 : (1 : ℝ) / 3 ≤ p := by
    change 1 / 3 ≤ (m : ℝ) / k
    apply (le_div_iff₀ hkQ).mpr
    have h : (k : ℝ) ≤ 3 * m := by exact_mod_cast hmlo
    linarith
  have hp1 : (p : ℝ) ≤ 2 / 3 := by
    change (m : ℝ) / k ≤ 2 / 3
    apply (div_le_iff₀ hkQ).mpr
    have h : 3 * (m : ℝ) ≤ 2 * k := by exact_mod_cast hmhi
    linarith
  apply exists_fixed_composition_distinct_blocks k m (blockLength k)
    (8 * collisionScale k) (blockLength_le k hk) (by dsimp [blockLength]; omega) p hp0 hp1
  · change (k : ℝ) * ((m : ℝ) / k) = m
    field_simp
  · exact counting_budget k

#print axioms blockLength_le
#print axioms exists_logarithmic_distinct_blocks


end CollatzConjecture.NearCriticalCounting
