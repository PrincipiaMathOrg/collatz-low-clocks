import Collatz.Community.Ledger.RegistrySpliceCounting
import Collatz.Community.Ledger.RegistrySpliceFamilies
import Collatz.Community.Ledger.RegistryHeightWordBridge
import Collatz.Community.Ledger.RegistryEndpointCounts

/-! Compare many input rows against one physical output set by the same
core map. The input row index can distinguish identical registry entries. -/
namespace RegistryPooledCoreCount

open Finset

/-- Pairwise overlap between input rows is harmless for this upper bound.
One output fiber is charged only by the input fibers with its own core. -/
theorem compare {ι α β κ : Type*} [DecidableEq κ]
    (rows : Finset ι) (input : ι → Finset α) (output : Finset β) (cores : Finset κ)
    (coreIn : ι → α → κ) (coreOut : β → κ) (price : ℕ)
    (inside : ∀ i ∈ rows, Set.MapsTo (coreIn i) ↑(input i) ↑cores)
    (outside : Set.MapsTo coreOut ↑output ↑cores)
    (bound : ∀ c ∈ cores,
      (∑ i ∈ rows, ((input i).filter fun x => coreIn i x=c).card) ≤
        price*((output.filter fun y => coreOut y=c).card)) :
    (∑ i ∈ rows, (input i).card) ≤ price*output.card := by
  calc
    _ = ∑ i ∈ rows, ∑ c ∈ cores, ((input i).filter fun x => coreIn i x=c).card := by
      apply Finset.sum_congr rfl
      intro i hi
      exact Finset.card_eq_sum_card_fiberwise (inside i hi)
    _ = ∑ c ∈ cores, ∑ i ∈ rows, ((input i).filter fun x => coreIn i x=c).card := Finset.sum_comm
    _ ≤ ∑ c ∈ cores, price*((output.filter fun y => coreOut y=c).card) := Finset.sum_le_sum bound
    _ = price*output.card := by rw [← Finset.mul_sum, ← Finset.card_eq_sum_card_fiberwise outside]

#print axioms compare
end RegistryPooledCoreCount

/-! A binary core contributes precisely its maximum reciprocal prefix slope
and its terminal slope to the pooled word count. -/
namespace RegistryWordCoreBounds

open Finset

def reciprocal (w : List Bool) (i : ℕ) : ℚ := 2^i / 3^((w.take i).count true)

def slope (w : List Bool) : ℚ := 3^(w.count true) / 2^w.length

private theorem has_prefix (w : List Bool) : (Finset.range (w.length+1)).Nonempty :=
  ⟨0,Finset.mem_range.mpr (by omega)⟩

noncomputable def need (w : List Bool) : ℚ :=
  (Finset.range (w.length+1)).sup' (has_prefix w) (reciprocal w)

theorem prefix_le_need (w : List Bool) {i : ℕ} (h : i ≤ w.length) : reciprocal w i ≤ need w := by
  unfold need
  exact Finset.le_sup' (reciprocal w) (Finset.mem_range.mpr (by omega))

theorem one_le_need (w : List Bool) : 1 ≤ need w := by
  simpa [reciprocal] using prefix_le_need w (i:=0) (Nat.zero_le ..)

theorem one_le_need_mul_slope (w : List Bool) : 1 ≤ need w*slope w := by
  have up : reciprocal w w.length * slope w ≤ need w*slope w :=
    mul_le_mul_of_nonneg_right (prefix_le_need w le_rfl) (by unfold slope; positivity)
  have norm : reciprocal w w.length * slope w=1 := by
    unfold reciprocal slope
    rw [List.take_length]
    have h2 : (2:ℚ)^w.length ≠ 0 := by positivity
    have h3 : (3:ℚ)^w.count true ≠ 0 := by positivity
    field_simp
  rwa [norm] at up

theorem weak_iff (w : List Bool) (start : ℚ) :
    (∀ i ≤ w.length, 1 ≤ start*(3^((w.take i).count true)/2^i)) ↔ need w ≤ start := by
  unfold need
  rw [Finset.sup'_le_iff]
  constructor
  · intro h i hi
    have startFloor := h i (by have small:=Finset.mem_range.mp hi; omega)
    unfold reciprocal
    rw [← mul_div_assoc,le_div_iff₀ (by positivity),one_mul] at startFloor
    exact (div_le_iff₀ (by positivity)).mpr startFloor
  · intro h i hi
    have input := h i (Finset.mem_range.mpr (by omega))
    unfold reciprocal at input
    rw [← mul_div_assoc,le_div_iff₀ (by positivity),one_mul]
    exact (div_le_iff₀ (by positivity)).mp input

theorem strict_of_need_lt (w : List Bool) {start : ℚ} (larger : need w < start) :
    ∀ i ≤ w.length, 1 < start*(3^((w.take i).count true)/2^i) := by
  intro i hi
  have input := (prefix_le_need w hi).trans_lt larger
  unfold reciprocal at input
  rw [← mul_div_assoc,lt_div_iff₀ (by positivity),one_mul]
  exact (div_lt_iff₀ (by positivity)).mp input

/-- Adjoining an unbounded final cell makes a finite geometric grid a cover. -/
theorem geometric_cells {ratio x : ℚ} (first : 1 ≤ x) (count : ℕ) :
    (∃ i < count, ratio^i ≤ x ∧ x ≤ ratio^(i+1)) ∨ ratio^count ≤ x := by
  induction count with
  | zero => exact Or.inr (by simpa using first)
  | succ count ih =>
    rcases ih with ⟨i,hi,left,right⟩ | extreme
    · exact Or.inl ⟨i,by omega,left,right⟩
    · by_cases next : x ≤ ratio^(count+1)
      · exact Or.inl ⟨count,by omega,extreme,next⟩
      · exact Or.inr (le_of_lt (not_le.mp next))

#print axioms geometric_cells
#print axioms one_le_need_mul_slope
#print axioms weak_iff
#print axioms strict_of_need_lt
end RegistryWordCoreBounds

/-! Tight input fibers and sufficient output words for a common binary core. -/
namespace CollatzConjecture.RegistryPooledInputOutput

open Finset RegistrySplicePrice RegistrySpliceCounting RegistryHeightWordBridge RegistryTransferNumerics
open RegistryEndpointCounts

private theorem weak_core {s : ℚ} {w : List Bool} (h : Weak s w) : RegistryWordCoreBounds.need w ≤ s := by
  apply (RegistryWordCoreBounds.weak_iff w s).mp
  intro i hi
  have hprior := h i hi
  unfold RegistrySplicePrice.slope at hprior
  rwa [List.length_take,Nat.min_eq_left hi] at hprior

/-- Rows whose allowed starting height is below the core requirement contribute
no source words to that core. -/
theorem no_input {S : Finset (List Bool)} {s : ℚ} {q : ℕ} {core : List Bool}
    (passes : ∀ w ∈ S, Weak s w) (low : s < RegistryWordCoreBounds.need core) :
    (S.filter fun w => w.take q=core).card=0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro w hw
  obtain ⟨mem,eq⟩ := Finset.mem_filter.mp hw
  have possible := weak_core (weak_take (passes w mem) q)
  rw [eq] at possible
  exact (not_le_of_gt low) possible

/-- Monotonicity in the terminal height bounds an actual input fiber by a
single ordinary endpoint count. -/
theorem input_bound {S : Finset (List Bool)} {s hi : ℚ} {q R : ℕ} {core : List Bool}
    (passes : ∀ w ∈ S, Weak s w) (size : ∀ w ∈ S, w.length=q+R)
    (upper : s*slope core ≤ hi) :
    (S.filter fun w => w.take q=core).card ≤ count (weakGate hi) R (fun _ => true) := by
  rw [←card_selected]
  apply upper_fiber
  intro w mem hit
  have join : core++w.drop q=w := by rw [←hit,List.take_append_drop]
  have survived := weak_tail (s:=s) (m:=core) (t:=w.drop q) (by rw [join]; exact passes w mem) upper
  have one : 1 ≤ hi := by simpa using survived 0 (Nat.zero_le ..)
  apply mem_selected.mpr
  refine ⟨?_,(weak_pass _ _ one).mp survived,rfl⟩
  rw [List.length_drop,size w mem]
  omega

/-- A head above the core requirement and a tail funded at a lower bound on
the core terminal slope give a valid manufactured output word. -/
theorem output_word {head core tail : List Bool} {low finish : ℚ}
    (headSafe : Strict 1 head) (room : RegistryWordCoreBounds.need core < slope head)
    (lower : low ≤ slope core)
    (tailSafe : Strict (slope head*low) tail)
    (last : finish ≤ (slope head*low)*slope tail) :
    Strict 1 (head++core++tail) ∧ finish ≤ slope (head++core++tail) := by
  have coreSafe : Strict (1*slope head) core := by
    intro i _ hi
    have step := RegistryWordCoreBounds.strict_of_need_lt core room i hi
    unfold RegistrySplicePrice.slope at step ⊢
    simpa only [one_mul,List.length_take,Nat.min_eq_left hi] using step
  have join := strict_join headSafe coreSafe
  have height : slope head*low ≤ slope (head++core) := by
    rw [slope_append]
    exact mul_le_mul_of_nonneg_left lower (slope_pos head).le
  have scaled : Strict (1*slope (head++core)) tail := by
    intro i ip hi
    simpa only [one_mul] using (tailSafe i ip hi).trans_le
      (mul_le_mul_of_nonneg_right height (slope_pos (tail.take i)).le)
  refine ⟨strict_join join scaled,?_⟩
  rw [slope_append]
  exact last.trans (mul_le_mul_of_nonneg_right height (slope_pos tail).le)

#print axioms input_bound
#print axioms output_word
end CollatzConjecture.RegistryPooledInputOutput
