import Collatz.Community.Ledger.Native113Scalar

/-! Native113 integration bundle, GPT-6.1-Sol.
Original C4/row/physical/profile/marked/lattice authors retain all credit.
Only imports and outer section/module boundaries are reorganized; each
original declaration/proof body is retained unchanged and separately hashed.
This changes no mathematical hypothesis, definition, finite data or checker.
Final canonical server checks, not this source generation, establish validity.
-/

set_option Elab.async false

-- BEGIN unchanged declaration bodies: Collatz.Community.Ledger.Native113MarkedBounded
section

/-! Prefix-bounded marked convolution, derived from C4's Cap169Marked proof.
The original checker, arrays, profile rules and proof source stay unchanged.
Only rows n<=M are needed for a sum of at most M phases. GPT-6.1-Sol.
Original marked/profile/count authors retain their argument and source credit.
-/
namespace CollatzConjecture.Native113MarkedBounded
open Finset Cap169Profile Cap169Marked
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000
set_option Elab.async false
noncomputable section
def convolutionValid (M : ℕ) (bounds D C : Array ℕ) : Bool :=
  decide (D.size=170 ∧ C.size=170 ∧ value D 0=0 ∧ value C 0=0) &&
  (List.range (M+1)).all (convolutionRow bounds D C)

theorem convolution_sound (M : ℕ) (bounds D C : Array ℕ)
    (hv : convolutionValid M bounds D C=true) :
    (∀ n,n ≤ M → (∑ j ∈ range n,value bounds (j+1)) ≤ value D n) ∧
    (∀ a b,0 < a → a+b ≤ M → value D a+value C b ≤ value C (a+b)) := by
  have h : (D.size=170 ∧ C.size=170 ∧ value D 0=0 ∧ value C 0=0) ∧
      ∀ n ∈ List.range (M+1),
        (∑ j ∈ range n,value bounds (j+1)) ≤ value D n ∧
        ∀ a ∈ List.range (n+1),a=0 ∨ value D a+value C (n-a) ≤ value C n := by
    simpa only [convolutionValid,convolutionRow,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] using hv
  refine ⟨?_,?_⟩
  · intro n hn
    exact (h.2 n (List.mem_range.mpr (by omega))).1
  · intro a b ha hab
    have hh := (h.2 (a+b) (List.mem_range.mpr (by omega))).2 a
      (List.mem_range.mpr (by omega))
    simpa only [Nat.add_sub_cancel_left] using hh.resolve_left (by omega)

theorem convolution_mono (M : ℕ) (bounds D C : Array ℕ)
    (hv : convolutionValid M bounds D C=true) (i j : ℕ) (hij : i ≤ j) (hj : j ≤ M) :
    value C i ≤ value C j := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · have h := (convolution_sound M bounds D C hv).2 (j-i) i (by omega) (by omega)
    rw [Nat.sub_add_cancel hij] at h
    omega

/-- Every low marker restarts the same checked profile. No independence,
separation, or assumption that a marker is a true trough is required. -/
theorem marked_sum (M : ℕ) (X : ℕ → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (bounds D C : Array ℕ) (hv : convolutionValid M bounds D C=true)
    (hprofile : ∀ t,X t ≤ B → ∀ j,j ≤ M → X (t+j) ≤ (value bounds j:ℝ))
    (h0 : X 0 ≤ B) :
    ∀ n,n ≤ M → (∑ j ∈ range n,X j) ≤ (n:ℝ)*B+(value C (highCount X B n):ℝ) := by
  classical
  obtain ⟨hD,hC⟩ := convolution_sound M bounds D C hv
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    by_cases hn0 : n=0
    · subst n
      simp only [range_zero,sum_empty,Nat.cast_zero,zero_mul,zero_add]
      positivity
    let lows := (range n).filter (fun j => X j ≤ B)
    have hmem0 : 0 ∈ lows := mem_filter.mpr ⟨mem_range.mpr (by omega),h0⟩
    have hlows : lows.Nonempty := ⟨0,hmem0⟩
    let b := lows.max' hlows
    have hbmem := max'_mem lows hlows
    have hb : b < n := mem_range.mp (mem_filter.mp hbmem).1
    have hbX : X b ≤ B := (mem_filter.mp hbmem).2
    by_cases he : b+1=n
    · have hc : highCount X B n=highCount X B b := by
        rw [←he]
        exact highCount_succ X B b hbX
      have hh := ih b hb (by omega)
      rw [←he,sum_range_succ]
      rw [highCount_succ X B b hbX]
      push_cast
      nlinarith
    · let a := n-(b+1)
      have ha : 0 < a := by dsimp [a];omega
      have hsum : b+1+a=n := by dsimp [a];omega
      have hprefix := ih (b+1) (by omega) (by omega)
      have hhigh : ∀ j,b+1 ≤ j → j < b+1+a → B < X j := by
        intro j hj hjn
        by_contra! hh
        have hm : j ∈ lows := mem_filter.mpr ⟨mem_range.mpr (by omega),hh⟩
        have hjb : j ≤ b := le_max' lows j hm
        omega
      have hcounts : highCount X B n=highCount X B (b+1)+a := by
        rw [←hsum]
        exact highCount_tail X B (b+1) a hhigh
      have hCnat := hC a (highCount X B (b+1)) ha
        (by rw [Nat.add_comm,←hcounts];exact (highCount_le X B n).trans hn)
      have hCR : (value D a:ℝ)+(value C (highCount X B (b+1)):ℝ) ≤
          (value C (highCount X B n):ℝ) := by
        have heq : a+highCount X B (b+1)=highCount X B n := by omega
        rw [heq] at hCnat
        exact_mod_cast hCnat
      have htail : (∑ j ∈ range a,X (b+1+j)) ≤ (value D a:ℝ) := by
        calc
          _ ≤ ∑ j ∈ range a,(value bounds (j+1):ℝ) := by
            apply sum_le_sum
            intro j hj
            have hh := hprofile b hbX (j+1) (by have := mem_range.mp hj;omega)
            simpa only [Nat.add_right_comm,Nat.add_assoc] using hh
          _ ≤ _ := by exact_mod_cast hD a (by omega)
      rw [←hsum,sum_range_add]
      have hnb : ((b+1:ℕ):ℝ)*B ≤ ((b+1+a:ℕ):ℝ)*B :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_add_right (b+1) a) hB
      rw [hsum] at hnb
      rw [hsum]
      linarith

#print axioms convolution_sound
#print axioms convolution_mono
#print axioms marked_sum
end
end CollatzConjecture.Native113MarkedBounded

end
-- END Collatz.Community.Ledger.Native113MarkedBounded
