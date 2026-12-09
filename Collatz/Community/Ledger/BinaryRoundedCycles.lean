import Collatz.Community.Ledger.BinaryRoundedIntegrality
import Collatz.Ledger.CycleRealization

/-!
# Closed binary rounded profiles and ordinary Collatz cycles

The binary offset and positive derived-exponent conditions are retained.
A phase loop closes the rounded composition and the ordinary affine word.
This is a realization criterion, not a nontrivial-cycle exclusion.
-/

namespace CollatzConjecture.BinaryRounded

def profileWord {ι : Type} (next : ι → ι) (a : ι → ℕ) : ℕ → ι → List ℕ
  | 0, _ => []
  | k + 1, i => a i :: profileWord next a k (next i)

theorem profileWord_length {ι : Type} (next : ι → ι) (a : ι → ℕ) (k : ℕ) (i : ι) :
    (profileWord next a k i).length = k := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih => simp [profileWord, ih]

theorem profileWord_pos {ι : Type} (next : ι → ι) (a : ι → ℕ)
    (ha : ∀ i, 0 < a i) (k : ℕ) (i : ι) :
    ∀ c ∈ profileWord next a k i, 0 < c := by
  induction k generalizing i with
  | zero => simp [profileWord]
  | succ k ih =>
    intro c hc
    simp only [profileWord, List.mem_cons] at hc
    rcases hc with rfl | hc
    · exact ha i
    · exact ih (next i) c hc

theorem affineWord_profileWord {ι : Type} (next : ι → ι) (a x : ι → ℕ)
    (hedge : ∀ i, 2 ^ a i * x (next i) = 3 * x i + 1) (k : ℕ) (i : ι) :
    AffineWord (profileWord next a k i) (x i) (x (next^[k] i)) := by
  induction k generalizing i with
  | zero => simpa [profileWord] using AffineWord.nil (x i)
  | succ k ih =>
    simpa only [profileWord, Function.iterate_succ_apply] using
      (AffineWord.cons (hedge i) (ih (next i)))

def phaseStep {ι : Type} (next : ι → ι) (b : ι → ℕ) (p : ι × ℕ) : ι × ℕ :=
  (next p.1, roundedStep (b p.1) p.2)

theorem phaseStep_iterate {ι : Type} (next : ι → ι) (b A : ι → ℕ)
    (hround : ∀ i, A (next i) = roundedStep (b i) (A i)) (k : ℕ) (i : ι) :
    (phaseStep next b)^[k] (i, A i) = (next^[k] i, A (next^[k] i)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    simp only [phaseStep, Function.iterate_succ_apply']
    rw [hround]

theorem phase_fixed_point_of_rounded_profile {ι : Type}
    (next : ι → ι) (b h A : ι → ℕ) (hr : RoundedProfile next b h A)
    (k : ℕ) (i : ι) (hloop : next^[k] i = i) :
    (phaseStep next b)^[k] (i, A i) = (i, A i) := by
  simpa [hloop] using phaseStep_iterate next b A (fun j => (hr j).1) k i

/-- A closed rounded profile supplies a positive odd ordinary Collatz periodic
point, with the exact ordinary clock given by word length plus exponent sum. -/
theorem ordinary_cycle_of_rounded_profile {ι : Type}
    (next : ι → ι) (b h A : ι → ℕ)
    (hb : ∀ i, b i = 1 ∨ b i = 2) (hh : ∀ i, h i = 0 ∨ h i = 1)
    (hlegal : ∀ i, h i < b i + h (next i)) (hA : ∀ i, 0 < A i)
    (hr : RoundedProfile next b h A)
    (k : ℕ) (hk : 0 < k) (i : ι) (hloop : next^[k] i = i) :
    ∃ x : ι → ℕ,
      (∀ j, 0 < x j) ∧ (∀ j, x j % 2 = 1) ∧
      (∀ j, A j = 2 ^ h j * x j) ∧
      ∃ w : List ℕ, w.length = k ∧ (∀ c ∈ w, 0 < c) ∧
        AffineWord w (x i) (x i) ∧ 0 < w.length + w.sum ∧
        collatzStep^[w.length + w.sum] (x i) = x i := by
  obtain ⟨x, hxpos, hxodd, hscale, hedge⟩ :=
    (rounded_profile_iff_integer_profile next b h A hb hh hlegal hA).mp hr
  let a : ι → ℕ := fun j => b j + h (next j) - h j
  have ha : ∀ j, 0 < a j := by
    intro j
    dsimp [a]
    have := hlegal j
    omega
  let w := profileWord next a k i
  have hlen : w.length = k := profileWord_length next a k i
  have hpos : ∀ c ∈ w, 0 < c := profileWord_pos next a ha k i
  have hword : AffineWord w (x i) (x i) := by
    simpa [w, hloop] using affineWord_profileWord next a x hedge k i
  refine ⟨x, hxpos, hxodd, hscale, w, hlen, hpos, hword, ?_,
    iterate_of_affineWord hword hpos⟩
  omega

/-- On a closed phase schedule, the two normalization directions also give
a fixed point of the complete rounded composition. -/
theorem closed_rounded_profile_iff_integer_profile {ι : Type}
    (next : ι → ι) (b h A : ι → ℕ)
    (hb : ∀ i, b i = 1 ∨ b i = 2) (hh : ∀ i, h i = 0 ∨ h i = 1)
    (hlegal : ∀ i, h i < b i + h (next i)) (hA : ∀ i, 0 < A i)
    (k : ℕ) (i : ι) (hloop : next^[k] i = i) :
    (RoundedProfile next b h A ∧ (phaseStep next b)^[k] (i, A i) = (i, A i)) ↔
      IntegerProfile next b h A := by
  constructor
  · intro H
    exact (rounded_profile_iff_integer_profile next b h A hb hh hlegal hA).mp H.1
  · intro H
    have hr := (rounded_profile_iff_integer_profile next b h A hb hh hlegal hA).mpr H
    exact ⟨hr, phase_fixed_point_of_rounded_profile next b h A hr k i hloop⟩

#print axioms profileWord_length
#print axioms profileWord_pos
#print axioms affineWord_profileWord
#print axioms phaseStep_iterate
#print axioms phase_fixed_point_of_rounded_profile
#print axioms ordinary_cycle_of_rounded_profile
#print axioms closed_rounded_profile_iff_integer_profile

end CollatzConjecture.BinaryRounded
