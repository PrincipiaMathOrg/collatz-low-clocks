import Collatz.Ledger.CycleFormula
import Collatz.Ledger.NegativeCycleMerger

/-! # Exhaustive bounded negative-reference switch classification (HV15)
Every positive word of length at most eight with negative signed denominator,
including every phase rotation, is covered by a kernel-checked enumeration.
-/

namespace CollatzConjecture.NegativeReferenceExhaustion

def boundedWords : ℕ → ℕ → List (List ℕ)
  | 0, _ => [[]]
  | n+1, B => [] :: (List.range B).flatMap
      (fun a => (boundedWords n (B-(a+1))).map (List.cons (a+1)))

theorem mem_boundedWords (n B : ℕ) (w : List ℕ) (hn : w.length ≤ n)
    (hB : w.sum ≤ B) (hp : ∀ a ∈ w, 0 < a) : w ∈ boundedWords n B := by
  induction n generalizing B w with
  | zero =>
    have hw : w = [] := List.length_eq_zero_iff.mp (by omega)
    subst w
    simp [boundedWords]
  | succ n ih =>
    cases w with
    | nil => simp [boundedWords]
    | cons a w =>
      simp only [List.length_cons] at hn
      simp only [List.sum_cons] at hB
      have ha : 0 < a := hp a (by simp)
      have he : a-1+1 = a := by omega
      simp only [boundedWords]
      apply List.mem_cons_of_mem
      apply List.mem_flatMap.mpr
      refine ⟨a-1, List.mem_range.mpr (by omega), ?_⟩
      apply List.mem_map.mpr
      refine ⟨w, ?_, ?_⟩
      · rw [he]
        apply ih
        · omega
        · omega
        · intro b hb
          exact hp b (by simp [hb])
      · simp only [he]

theorem sum_le_twelve (w : List ℕ) (hlen : w.length ≤ 8)
    (hd : cycleDenominator w < 0) : w.sum ≤ 12 := by
  have hpow : (2 : ℕ)^w.sum < 3^w.length := by
    exact_mod_cast (sub_neg.mp hd : (2 : ℤ)^w.sum < 3^w.length)
  by_contra! hs
  have htwo := Nat.pow_le_pow_right (by decide : 1 ≤ (2 : ℕ)) (by omega : 13 ≤ w.sum)
  have hthree := Nat.pow_le_pow_right (by decide : 1 ≤ (3 : ℕ)) hlen
  norm_num at htwo hthree
  omega

def negativeWords : List (List ℕ) :=
  (boundedWords 8 12).filter (fun w => decide (cycleDenominator w < 0))

def switchPairs : List (ℕ × ℕ) :=
  ((List.range 8).map (fun d => d+1)).product
    ((List.range 24).map (fun D => D+1))

def switchCross (w : List ℕ) (d D : ℕ) : Prop :=
  3*(2^d-1)*wordNumerator w = (2^D-1)*(3^w.length-2^w.sum)

instance (w : List ℕ) (d D : ℕ) : Decidable (switchCross w d D) :=
  inferInstanceAs (Decidable (3*(2^d-1)*wordNumerator w =
    (2^D-1)*(3^w.length-2^w.sum)))

def hits : List (List ℕ × (ℕ × ℕ)) :=
  negativeWords.flatMap (fun w =>
    (switchPairs.filter (fun p => decide (p.1 < p.2 ∧ switchCross w p.1 p.2))).map
      (fun p => (w,p)))

def primitiveCheck (w : List ℕ) : Bool :=
  (List.range w.length).all (fun i => decide (i = 0 ∨ w.rotate i ≠ w))

def primitiveHits := hits.filter (fun t => primitiveCheck t.1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem negative_word_count : negativeWords.length = 953 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem primitive_word_count :
    (negativeWords.filter primitiveCheck).length = 925 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem hits_exact : hits =
[
    ([1], (1, 2)),
    ([1,1], (1, 2)),
    ([1,1,1], (1, 2)),
    ([1,1,1,1], (1, 2)),
    ([1,1,1,1,1], (1, 2)),
    ([1,1,1,1,1,1], (1, 2)),
    ([1,1,1,1,1,1,1], (1, 2)),
    ([1,1,1,1,1,1,1,1], (1, 2)),
    ([1,2], (1, 4)),
    ([1,2,1,2], (1, 4)),
    ([1,2,1,2,1,2], (1, 4)),
    ([1,2,1,2,1,2,1,2], (1, 4)),
    ([2,1], (2, 6)),
    ([2,1,2,1], (2, 6)),
    ([2,1,2,1,2,1], (2, 6)),
    ([2,1,2,1,2,1,2,1], (2, 6)),
    ([4,1,1,1,2,1,1], (4, 12))] := by decide

theorem primitive_hits_exact : primitiveHits =
    [([1], (1,2)), ([1,2], (1,4)), ([2,1], (2,6)),
      ([4,1,1,1,2,1,1], (4,12))] := by
  rw [primitiveHits, hits_exact]
  decide

theorem mem_hits (w : List ℕ) (hlen : w.length ≤ 8)
    (hp : ∀ a ∈ w, 0 < a) (hd : cycleDenominator w < 0)
    (d D : ℕ) (hdpos : 1 ≤ d) (hdle : d ≤ 8) (hDle : D ≤ 24)
    (hord : d < D) (heq : switchCross w d D) :
    (w,(d,D)) ∈ hits := by
  have hmem : w ∈ negativeWords := List.mem_filter.mpr
    ⟨mem_boundedWords 8 12 w hlen (sum_le_twelve w hlen hd) hp,
      by simpa only [decide_eq_true_eq] using hd⟩
  have hpair : (d,D) ∈ switchPairs := by
    apply List.mem_product.mpr
    constructor
    · exact List.mem_map.mpr ⟨d-1, List.mem_range.mpr (by omega), by omega⟩
    · exact List.mem_map.mpr ⟨D-1, List.mem_range.mpr (by omega), by omega⟩
  apply List.mem_flatMap.mpr
  refine ⟨w,hmem,?_⟩
  apply List.mem_map.mpr
  exact ⟨(d,D), List.mem_filter.mpr ⟨hpair, by simpa only [decide_eq_true_eq] using And.intro hord heq⟩, rfl⟩

theorem known_roots_on_hits :
    ∀ t ∈ hits, cycleRoot t.1 ∈ ([-1,-5,-7,-91] : List ℚ) := by
  rw [hits_exact]
  norm_num [cycleRoot, cycleDenominator, wordNumerator]

theorem cross_root_classification (w : List ℕ) (hlen : w.length ≤ 8)
    (hp : ∀ a ∈ w, 0 < a) (hd : cycleDenominator w < 0)
    (d D : ℕ) (hdpos : 1 ≤ d) (hdle : d ≤ 8) (hDle : D ≤ 24)
    (hord : d < D) (heq : switchCross w d D) :
    cycleRoot w ∈ ([-1,-5,-7,-91] : List ℚ) :=
  known_roots_on_hits _ (mem_hits w hlen hp hd d D hdpos hdle hDle hord heq)

theorem primitiveCheck_of_distinct_rotations (w : List ℕ)
    (hprim : ∀ i, 0 < i → i < w.length → w.rotate i ≠ w) :
    primitiveCheck w = true := by
  apply List.all_eq_true.mpr
  intro i hi
  apply decide_eq_true
  by_cases hz : i = 0
  · exact Or.inl hz
  · exact Or.inr (hprim i (Nat.pos_of_ne_zero hz) (List.mem_range.mp hi))

theorem primitive_classification (w : List ℕ) (hlen : w.length ≤ 8)
    (hp : ∀ a ∈ w, 0 < a) (hd : cycleDenominator w < 0)
    (hprim : ∀ i, 0 < i → i < w.length → w.rotate i ≠ w)
    (d D : ℕ) (hdpos : 1 ≤ d) (hdle : d ≤ 8) (hDle : D ≤ 24)
    (hord : d < D) (heq : switchCross w d D) :
    (w,(d,D)) ∈ [([1], (1,2)), ([1,2], (1,4)), ([2,1], (2,6)),
      ([4,1,1,1,2,1,1], (4,12))] := by
  rw [← primitive_hits_exact]
  exact List.mem_filter.mpr ⟨mem_hits w hlen hp hd d D hdpos hdle hDle hord heq,
    primitiveCheck_of_distinct_rotations w hprim⟩

theorem negative_fraction_eq_iff (N gap A B : ℕ) (hg : 0 < gap) (hB : 0 < B) :
    (N : ℚ)/(-(gap : ℚ)) = -(A : ℚ)/(B : ℚ) ↔ B*N = A*gap := by
  have hgq : (gap : ℚ) ≠ 0 := by exact_mod_cast hg.ne'
  have hBq : (B : ℚ) ≠ 0 := by exact_mod_cast hB.ne'
  rw [div_eq_div_iff (neg_ne_zero.mpr hgq) hBq]
  simp only [neg_mul_neg]
  rw [mul_comm (N : ℚ)]
  exact_mod_cast (Iff.rfl : B*N = A*gap ↔ B*N = A*gap)

theorem root_eq_switch_iff (w : List ℕ) (hd : cycleDenominator w < 0)
    (d D : ℕ) (hdpos : 1 ≤ d) :
    cycleRoot w = -(((2 : ℚ)^D-1)/(3*((2 : ℚ)^d-1))) ↔
      switchCross w d D := by
  have hpow : (2 : ℕ)^w.sum < 3^w.length := by
    exact_mod_cast (sub_neg.mp hd : (2 : ℤ)^w.sum < 3^w.length)
  have hgap : ((cycleDenominator w : ℤ) : ℚ) =
      -((3^w.length-2^w.sum : ℕ) : ℚ) := by
    rw [Nat.cast_sub hpow.le]
    push_cast [cycleDenominator]
    ring
  have hDcast : ((2^D-1 : ℕ) : ℚ) = (2 : ℚ)^D-1 := by
    rw [Nat.cast_sub (one_le_pow₀ (by decide : 1 ≤ (2 : ℕ)))]
    norm_num
  have hdcast : ((2^d-1 : ℕ) : ℚ) = (2 : ℚ)^d-1 := by
    rw [Nat.cast_sub (one_le_pow₀ (by decide : 1 ≤ (2 : ℕ)))]
    norm_num
  have hdpow : 1 < (2 : ℕ)^d := one_lt_pow₀ (by decide) (by omega)
  have hB : 0 < 3*(2^d-1) := Nat.mul_pos (by decide) (Nat.sub_pos_of_lt hdpow)
  rw [cycleRoot, hgap, ← hDcast, ← hdcast, ← neg_div]
  simpa only [Nat.cast_mul, Nat.cast_ofNat, switchCross] using
    negative_fraction_eq_iff (wordNumerator w) (3^w.length-2^w.sum)
      (2^D-1) (3*(2^d-1)) (Nat.sub_pos_of_lt hpow) hB

theorem no_new_rational_reference (w : List ℕ) (hlen : w.length ≤ 8)
    (hp : ∀ a ∈ w, 0 < a) (hd : cycleDenominator w < 0)
    (d D : ℕ) (hdpos : 1 ≤ d) (hdle : d ≤ 8) (hDle : D ≤ 24)
    (hord : d < D)
    (heq : cycleRoot w = -(((2 : ℚ)^D-1)/(3*((2 : ℚ)^d-1)))) :
    cycleRoot w ∈ ([-1,-5,-7,-91] : List ℚ) :=
  cross_root_classification w hlen hp hd d D hdpos hdle hDle hord
    ((root_eq_switch_iff w hd d D hdpos).mp heq)

theorem early_descent (n y a : ℕ) (hn : 1 < n) (ha : 2 ≤ a)
    (heq : 2^a*y = 3*n+1) : y < n := by
  have hpow : 4 ≤ (2 : ℕ)^a := by
    simpa using Nat.pow_le_pow_right (by decide : 1 ≤ (2 : ℕ)) ha
  by_contra! hy
  have hmul := Nat.mul_le_mul_left (2^a) hy
  have hmul' := Nat.mul_le_mul_right n hpow
  omega

theorem minusNinetyOne_phases :
    cycleRoot [4,1,1,1,2,1,1] = -91 ∧
    cycleRoot [1,1,1,2,1,1,4] = -17 ∧
    (2 : ℚ)^4*(-17) = 3*(-91)+1 := by
  norm_num [cycleRoot, cycleDenominator, wordNumerator]

#print axioms hits_exact
#print axioms primitive_classification
#print axioms no_new_rational_reference
#print axioms early_descent

end CollatzConjecture.NegativeReferenceExhaustion
