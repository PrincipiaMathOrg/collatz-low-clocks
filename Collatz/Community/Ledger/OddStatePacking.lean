import Collatz.Community.Ledger.CycleCounterexampleReduction

/-!
# Packing distinct odd cycle states

A sixth-power comparison and the spacing of odd natural states give a
telescoping product bound. The actual-cycle multiplier identity is derived
from the proved phase recurrence; no analytic approximation is used.
-/

namespace CollatzConjecture.OddStatePacking

open scoped BigOperators
open BinaryAlphabet

theorem scalar_sixth_bound (x : ℚ) (hx : 1 < x) :
    ((3 * x + 1) / (3 * x)) ^ 6 < (x + 1) / (x - 1) := by
  rw [div_pow]
  apply (div_lt_div_iff₀ (pow_pos (by linarith : 0 < 3 * x) 6)
    (by linarith : 0 < x - 1)).mpr
  have hp : 0 < 243 * x ^ 5 + 675 * x ^ 4 + 405 * x ^ 3 +
      117 * x ^ 2 + 17 * x + 1 := by positivity
  nlinarith only [hp]

set_option maxHeartbeats 2000000 in
theorem odd_ratio_prod_le (S : Finset ℕ) (M : ℕ) (hM : 1 < M)
    (hlow : ∀ x ∈ S, M ≤ x) (hodd : ∀ x ∈ S, ¬Even x) :
    (∏ x ∈ S, ((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤
      1 + 2 * (S.card : ℚ) / ((M : ℚ) - 1) := by
  classical
  revert M hodd
  refine Finset.strongInductionOn S ?_
  intro S ih M hM hlow hodd
  by_cases he : S = ∅
  · simp [he]
  have hne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr he
  let a := S.min' hne
  have ha : a ∈ S := Finset.min'_mem S hne
  have hMa := hlow a ha
  have haQ : (1 : ℚ) < a := by exact_mod_cast lt_of_lt_of_le hM hMa
  have htail : ∀ x ∈ S.erase a, a + 2 ≤ x := by
    intro x hx
    obtain ⟨hxa, hxS⟩ := Finset.mem_erase.mp hx
    have hax : a ≤ x := Finset.min'_le S x hxS
    have haodd := hodd a ha
    have hxodd := hodd x hxS
    rw [Nat.even_iff] at haodd hxodd
    omega
  have ht := ih (S.erase a) (Finset.erase_ssubset ha) (a + 2) (by omega)
    htail (fun x hx => hodd x (Finset.mem_of_mem_erase hx))
  have hc : (S.erase a).card + 1 = S.card := Finset.card_erase_add_one ha
  have hcQ : ((S.erase a).card : ℚ) + 1 = S.card := by exact_mod_cast hc
  have hMpos : (0 : ℚ) < (M : ℚ) - 1 := by
    have hm : (1 : ℚ) < M := by exact_mod_cast hM
    linarith
  have hMaQ : (M : ℚ) - 1 ≤ (a : ℚ) - 1 :=
    sub_le_sub_right (by exact_mod_cast hMa) 1
  calc
    _ = (((a : ℚ) + 1) / ((a : ℚ) - 1)) *
        ∏ x ∈ S.erase a, ((x : ℚ) + 1) / ((x : ℚ) - 1) := by
      exact (Finset.mul_prod_erase S _ ha).symm
    _ ≤ (((a : ℚ) + 1) / ((a : ℚ) - 1)) *
        (1 + 2 * ((S.erase a).card : ℚ) / (((a + 2 : ℕ) : ℚ) - 1)) :=
      mul_le_mul_of_nonneg_left ht (by positivity)
    _ = 1 + 2 * (S.card : ℚ) / ((a : ℚ) - 1) := by
      have ha1 : (a : ℚ) - 1 ≠ 0 := by linarith
      have ha2 : (a : ℚ) + 1 ≠ 0 := by positivity
      have ha3 : (1 : ℚ) + (a : ℚ) ≠ 0 := by positivity
      have hae : (a : ℚ) + 2 - 1 = (a : ℚ) + 1 := by ring
      rw [← hcQ]
      push_cast
      rw [hae]
      field_simp [ha1, ha2, ha3]
      ring
    _ ≤ _ := add_le_add (le_refl (1 : ℚ))
      (div_le_div_of_nonneg_left
        (by positivity : (0 : ℚ) ≤ 2 * (S.card : ℚ)) hMpos hMaQ)


/-- Strict product comparison with positive left factors, including singleton sets. -/
theorem positive_prod_lt_prod {ι : Type*} (S : Finset ι) (f g : ι → ℚ)
    (hf : ∀ i ∈ S, 0 < f i) (hfg : ∀ i ∈ S, f i < g i)
    (hne : S.Nonempty) : (∏ i ∈ S, f i) < ∏ i ∈ S, g i := by
  classical
  revert hf hfg hne
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    intro hf hfg _
    have hfa := hf a (Finset.mem_insert_self a S)
    have hga := hfg a (Finset.mem_insert_self a S)
    by_cases hS : S.Nonempty
    · have ht := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
        (fun i hi => hfg i (Finset.mem_insert_of_mem hi)) hS
      have hpf : 0 < ∏ i ∈ S, f i :=
        Finset.prod_pos (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      calc
        _ < g a * ∏ i ∈ S, f i := mul_lt_mul_of_pos_right hga hpf
        _ ≤ _ := mul_le_mul_of_nonneg_left ht.le (hfa.trans hga).le
    · have he : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
      simpa [he] using hga

theorem odd_multiplier_prod_lt (S : Finset ℕ) (hne : S.Nonempty)
    (M : ℕ) (hM : 1 < M) (hlow : ∀ x ∈ S, M ≤ x)
    (hodd : ∀ x ∈ S, ¬Even x) :
    (∏ x ∈ S, (3 * (x : ℚ) + 1) / (3 * (x : ℚ))) ^ 6 <
      1 + 2 * (S.card : ℚ) / ((M : ℚ) - 1) := by
  have hx : ∀ x ∈ S, (1 : ℚ) < x := by
    intro x hx
    exact_mod_cast lt_of_lt_of_le hM (hlow x hx)
  have hp :
      (∏ x ∈ S, (3 * (x : ℚ) + 1) / (3 * (x : ℚ))) ^ 6 <
      ∏ x ∈ S, ((x : ℚ) + 1) / ((x : ℚ) - 1) := by
    rw [← Finset.prod_pow]
    apply positive_prod_lt_prod S _ _
    · intro x hxS
      have hxx := hx x hxS
      positivity
    · intro x hxS
      exact scalar_sixth_bound x (hx x hxS)
    · exact hne
  exact hp.trans_le (odd_ratio_prod_le S M hM hlow hodd)

#print axioms scalar_sixth_bound
#print axioms positive_prod_lt_prod
#print axioms odd_ratio_prod_le
#print axioms odd_multiplier_prod_lt

theorem injective_odd_multiplier_prod_lt {ι : Type*} [Fintype ι] [Nonempty ι]
    (y : ι → ℕ) (hy : Function.Injective y) (M : ℕ) (hM : 1 < M)
    (hlow : ∀ i, M ≤ y i) (hodd : ∀ i, ¬Even (y i)) :
    (∏ i, (3 * (y i : ℚ) + 1) / (3 * (y i : ℚ))) ^ 6 <
      1 + 2 * (Fintype.card ι : ℚ) / ((M : ℚ) - 1) := by
  classical
  let S := Finset.univ.image y
  have hne : S.Nonempty := by
    exact ⟨y (Classical.arbitrary ι),
      Finset.mem_image.mpr ⟨Classical.arbitrary ι, Finset.mem_univ _, rfl⟩⟩
  have hc : S.card = Fintype.card ι := by
    dsimp [S]
    rw [Finset.card_image_of_injective _ hy, Finset.card_univ]
  have hp : (∏ x ∈ S, (3 * (x : ℚ) + 1) / (3 * (x : ℚ))) =
      ∏ i, (3 * (y i : ℚ) + 1) / (3 * (y i : ℚ)) := by
    dsimp [S]
    rw [Finset.prod_image]
    intro i _ j _ hij
    exact hy hij
  have hb := odd_multiplier_prod_lt S hne M hM
    (by intro x hx; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; exact hlow i)
    (by intro x hx; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; exact hodd i)
  rwa [hp, hc] at hb

theorem phase_multiplier_eq (w : List ℕ) (hd : 0 < cycleDenominator w)
    (hi : (cycleRoot w).den = 1) :
    (∏ i : Fin w.length,
      (3 * (phaseHeight w i : ℚ) + 1) / (3 * (phaseHeight w i : ℚ))) =
      (2 : ℚ) ^ w.sum / (3 : ℚ) ^ w.length := by
  have he : ∀ i : Fin w.length,
      3 * phaseHeight w i + 1 =
      2 ^ phaseExponent w i * phaseHeight w ((finRotate w.length) i) := by
    intro i
    simpa only [hi] using (phaseHeight_edge w hd i).symm
  have hprod : (∏ i : Fin w.length, (3 * phaseHeight w i + 1)) =
      2 ^ w.sum * ∏ i : Fin w.length, phaseHeight w i := by
    calc
      _ = ∏ i : Fin w.length,
          2 ^ phaseExponent w i * phaseHeight w ((finRotate w.length) i) :=
        Finset.prod_congr rfl (fun i _ => he i)
      _ = (∏ i : Fin w.length, 2 ^ phaseExponent w i) *
          ∏ i : Fin w.length, phaseHeight w ((finRotate w.length) i) :=
        Finset.prod_mul_distrib
      _ = _ := by
        rw [Finset.prod_pow_eq_pow_sum, MatchingBlocks.sum_phaseExponent,
          Equiv.prod_comp (finRotate w.length)]
  have hprodQ :
      (∏ i : Fin w.length, (3 * (phaseHeight w i : ℚ) + 1)) =
      (2 : ℚ) ^ w.sum * ∏ i : Fin w.length, (phaseHeight w i : ℚ) := by
    exact_mod_cast hprod
  have hp : (∏ i : Fin w.length, (phaseHeight w i : ℚ)) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    exact_mod_cast (phaseHeight_pos w hd i).ne'
  rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, hprodQ]
  field_simp

theorem primitive_packing_bound (w : List ℕ) (hpos : ∀ a ∈ w, 0 < a)
    (hp : PrimitiveRotations w) (hd : 0 < cycleDenominator w)
    (hi : (cycleRoot w).den = 1) (M : ℕ) (hM : 1 < M)
    (hlow : ∀ i : Fin w.length, M ≤ phaseHeight w i) :
    (M - 1) * 2 ^ (6 * w.sum) <
      (M - 1 + 2 * w.length) * 3 ^ (6 * w.length) := by
  have hw : w ≠ [] := by rintro rfl; simp [cycleDenominator] at hd
  have hk : 0 < w.length := List.length_pos_iff.mpr hw
  let : Nonempty (Fin w.length) := ⟨⟨0, hk⟩⟩
  have hb := injective_odd_multiplier_prod_lt (phaseHeight w)
    (phaseHeight_injective w hd hpos hp) M hM hlow
    (PrimitiveCycleReduction.phaseHeight_not_even w hpos hd hi)
  rw [Fintype.card_fin, phase_multiplier_eq w hd hi, div_pow] at hb
  have hMpos : (0 : ℚ) < (M : ℚ) - 1 := by
    have hm : (1 : ℚ) < M := by exact_mod_cast hM
    linarith
  have hc := (div_lt_iff₀ (by positivity : (0 : ℚ) < ((3 : ℚ) ^ w.length) ^ 6)).mp hb
  have hs := mul_lt_mul_of_pos_left hc hMpos
  have he : ((M : ℚ) - 1) *
      ((1 + 2 * (w.length : ℚ) / ((M : ℚ) - 1)) * ((3 : ℚ) ^ w.length) ^ 6) =
      ((M : ℚ) - 1 + 2 * (w.length : ℚ)) * ((3 : ℚ) ^ w.length) ^ 6 := by
    field_simp
  rw [he] at hs
  have hsub : ((M - 1 : ℕ) : ℚ) = (M : ℚ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ M), Nat.cast_one]
  have hn : ((M - 1 : ℕ) : ℚ) * (2 : ℚ) ^ (6 * w.sum) <
      ((M - 1 + 2 * w.length : ℕ) : ℚ) * (3 : ℚ) ^ (6 * w.length) := by
    push_cast
    rw [hsub]
    simpa only [← pow_mul, Nat.mul_comm] using hs
  exact_mod_cast hn

#print axioms injective_odd_multiplier_prod_lt
#print axioms phase_multiplier_eq
#print axioms primitive_packing_bound

end CollatzConjecture.OddStatePacking

set_option exponentiation.threshold 20000

/-!
# Packed remaining cycle counterexamples

Distinct odd states yield an arbitrary-period integer multiplier corridor.
This module connects it to every putative counterexample, determines the
exponent sum through period404019, and excludes primitive period1453.
-/

namespace CollatzConjecture.PackedCycleCounterexamples

open BinaryAlphabet CycleCounterexampleReduction

def PackingBound (k s : ℕ) : Prop :=
  12826 * 2 ^ (6 * s) < (12826 + 2 * k) * 3 ^ (6 * k)

theorem counterexample_packing_bound (w : List ℕ) (hw : Counterexample w) :
    PackingBound w.length w.sum := by
  have hlower : ∀ i : Fin w.length, 12827 ≤ phaseHeight w i := by
    intro i
    have hb := hw.phase_above i
    have ho := hw.phase_odd i
    rw [Nat.even_iff] at ho
    omega
  simpa only [PackingBound, show 12827 - 1 = 12826 from rfl] using
    OddStatePacking.primitive_packing_bound w hw.exponents_pos hw.primitive
      hw.denominator_pos hw.integral 12827 (by decide) hlower

theorem nontrivial_packing_bound (w : List ℕ) (hpos : ∀ a ∈ w, 0 < a)
    (hp : PrimitiveRotations w) (hd : 0 < cycleDenominator w)
    (hi : (cycleRoot w).den = 1) (hne : cycleRoot w ≠ 1) :
    PackingBound w.length w.sum :=
  counterexample_packing_bound w (counterexample_of_primitive w hpos hp hd hi hne)

theorem multiplier_lt_two (k s : ℕ) (hk : k ≤ 404019) (hb : PackingBound k s) :
    2 ^ s < 2 * 3 ^ k := by
  by_contra! hge
  have hp : (2 * 3 ^ k) ^ 6 ≤ (2 ^ s) ^ 6 := by gcongr
  have hp' : 64 * 3 ^ (6 * k) ≤ 2 ^ (6 * s) := by
    simpa only [mul_pow, ← pow_mul, Nat.mul_comm, show (2 : ℕ) ^ 6 = 64 from rfl] using hp
  have hc : 12826 + 2 * k ≤ 12826 * 64 := by omega
  have hf : (12826 * 64) * 3 ^ (6 * k) < (12826 * 64) * 3 ^ (6 * k) := by
    calc
      _ = 12826 * (64 * 3 ^ (6 * k)) := by ring
      _ ≤ 12826 * 2 ^ (6 * s) := Nat.mul_le_mul_left _ hp'
      _ < (12826 + 2 * k) * 3 ^ (6 * k) := hb
      _ ≤ _ := Nat.mul_le_mul_right _ hc
  exact (lt_irrefl _) hf

theorem sum_eq_firstSum_of_multiplier (k s : ℕ)
    (hd : (3 : ℕ) ^ k < 2 ^ s) (hm : 2 ^ s < 2 * 3 ^ k) :
    s = CycleHeightGap.firstSum k := by
  have hlo := CycleHeightGap.firstSum_le_of_denominator_positive hd
  have hlog : Nat.log2 (3 ^ k) < CycleHeightGap.firstSum k := by
    simp [CycleHeightGap.firstSum]
  rw [Nat.log2_eq_log_two] at hlog
  have hp : (3 : ℕ) ^ k < 2 ^ CycleHeightGap.firstSum k :=
    (Nat.log_lt_iff_lt_pow (by decide) (by positivity)).mp hlog
  by_contra hne
  have hs : CycleHeightGap.firstSum k + 1 ≤ s := by omega
  have hp' := Nat.pow_le_pow_right (n := 2) (by decide) hs
  rw [pow_succ] at hp'
  omega

theorem counterexample_sum_eq_firstSum (w : List ℕ) (hw : Counterexample w)
    (hk : w.length ≤ 404019) : w.sum = CycleHeightGap.firstSum w.length := by
  apply sum_eq_firstSum_of_multiplier
  · exact_mod_cast (sub_pos.mp hw.denominator_pos)
  · exact multiplier_lt_two w.length w.sum hk (counterexample_packing_bound w hw)

theorem nontrivial_sum_eq_firstSum (w : List ℕ) (hpos : ∀ a ∈ w, 0 < a)
    (hp : PrimitiveRotations w) (hd : 0 < cycleDenominator w)
    (hi : (cycleRoot w).den = 1) (hne : cycleRoot w ≠ 1) (hk : w.length ≤ 404019) :
    w.sum = CycleHeightGap.firstSum w.length :=
  counterexample_sum_eq_firstSum w (counterexample_of_primitive w hpos hp hd hi hne) hk

theorem root_eq_one_of_packing_obstruction (w : List ℕ) (hpos : ∀ a ∈ w, 0 < a)
    (hp : PrimitiveRotations w) (hd : 0 < cycleDenominator w)
    (hi : (cycleRoot w).den = 1)
    (hobs : (12826 + 2 * w.length) * 3 ^ (6 * w.length) ≤ 12826 * 2 ^ (6 * w.sum)) :
    cycleRoot w = 1 := by
  by_contra hne
  exact (not_lt_of_ge hobs) (nontrivial_packing_bound w hpos hp hd hi hne)

theorem not_packingBound_of_gap (k s : ℕ) (hd : (3 : ℕ) ^ k < 2 ^ s)
    (hgap : (12826 + 2 * k) * 3 ^ (6 * k) ≤
      12826 * 2 ^ (6 * CycleHeightGap.firstSum k)) : ¬PackingBound k s := by
  intro hb
  have hs := CycleHeightGap.firstSum_le_of_denominator_positive hd
  have hp := Nat.pow_le_pow_right (n := 2) (by decide) (Nat.mul_le_mul_left 6 hs)
  exact (not_lt_of_ge (hgap.trans (Nat.mul_le_mul_left 12826 hp))) hb

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem firstSum_1453 : CycleHeightGap.firstSum 1453 = 2303 := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem packing_gap_1453 :
    (12826 + 2 * 1453 : ℕ) * 3 ^ (6 * 1453) ≤ 12826 * 2 ^ (6 * 2303) := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem old_floor_allows_1453 :
    (12825 : ℕ) ^ 1453 * 2 ^ 2303 ≤ (3 * 12825 + 1) ^ 1453 := by decide

theorem counterexample_length_ne_1453 (w : List ℕ) (hw : Counterexample w) :
    w.length ≠ 1453 := by
  intro he
  have hd : (3 : ℕ) ^ w.length < 2 ^ w.sum := by
    exact_mod_cast (sub_pos.mp hw.denominator_pos)
  have hb := counterexample_packing_bound w hw
  apply not_packingBound_of_gap w.length w.sum hd ?_ hb
  rw [he, firstSum_1453]
  exact packing_gap_1453

theorem root_eq_one_length_1453 (w : List ℕ) (hlen : w.length = 1453)
    (hpos : ∀ a ∈ w, 0 < a) (hp : PrimitiveRotations w)
    (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den = 1) :
    cycleRoot w = 1 := by
  by_contra hne
  exact counterexample_length_ne_1453 w
    (counterexample_of_primitive w hpos hp hd hi hne) hlen

structure PackedCounterexample (w : List ℕ) : Prop extends Counterexample w where
  packing_bound : PackingBound w.length w.sum
  unique_sum : w.length ≤ 404019 → w.sum = CycleHeightGap.firstSum w.length
  length_ne_1453 : w.length ≠ 1453

theorem packed_of_counterexample (w : List ℕ) (hw : Counterexample w) :
    PackedCounterexample w :=
  { toCounterexample := hw
    packing_bound := counterexample_packing_bound w hw
    unique_sum := counterexample_sum_eq_firstSum w hw
    length_ne_1453 := counterexample_length_ne_1453 w hw }

theorem exists_packed_counterexample (w : List ℕ) (hpos : ∀ a ∈ w, 0 < a)
    (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den = 1)
    (hne : cycleRoot w ≠ 1) :
    ∃ u : List ℕ, u.length ≤ w.length ∧ cycleRoot u = cycleRoot w ∧
      PackedCounterexample u := by
  obtain ⟨u, hul, hur, hu⟩ := exists_reduced_counterexample w hpos hd hi hne
  exact ⟨u, hul, hur, packed_of_counterexample u hu⟩

theorem noNontrivialCycle_iff_no_packed_counterexample :
    NoNontrivialCycle ↔ ¬∃ w : List ℕ, PackedCounterexample w := by
  rw [noNontrivialCycle_iff_no_reduced_counterexample]
  constructor
  · intro hn ⟨w, hw⟩
    exact hn ⟨w, hw.toCounterexample⟩
  · intro hn ⟨w, hw⟩
    exact hn ⟨w, packed_of_counterexample w hw⟩

theorem root_eq_one_of_representative_obstruction (w : List ℕ)
    (hpos : ∀ a ∈ w, 0 < a) (hd : 0 < cycleDenominator w)
    (hi : (cycleRoot w).den = 1)
    (hobs : ∀ u : List ℕ, u.length ≤ w.length → cycleRoot u = cycleRoot w →
      Counterexample u →
      (12826 + 2 * u.length) * 3 ^ (6 * u.length) ≤ 12826 * 2 ^ (6 * u.sum)) :
    cycleRoot w = 1 := by
  by_contra hne
  obtain ⟨u, hul, hur, hu⟩ := exists_packed_counterexample w hpos hd hi hne
  exact (not_lt_of_ge (hobs u hul hur hu.toCounterexample)) hu.packing_bound

#print axioms counterexample_packing_bound
#print axioms nontrivial_packing_bound
#print axioms multiplier_lt_two
#print axioms sum_eq_firstSum_of_multiplier
#print axioms counterexample_sum_eq_firstSum
#print axioms nontrivial_sum_eq_firstSum
#print axioms root_eq_one_of_packing_obstruction
#print axioms not_packingBound_of_gap
#print axioms firstSum_1453
#print axioms packing_gap_1453
#print axioms old_floor_allows_1453
#print axioms counterexample_length_ne_1453
#print axioms root_eq_one_length_1453
#print axioms packed_of_counterexample
#print axioms exists_packed_counterexample
#print axioms noNontrivialCycle_iff_no_packed_counterexample
#print axioms root_eq_one_of_representative_obstruction

end CollatzConjecture.PackedCycleCounterexamples
