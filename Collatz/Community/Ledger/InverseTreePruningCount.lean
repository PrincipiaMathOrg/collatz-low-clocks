import Mathlib
import Collatz.Community.Ledger.InverseTreePruningCore

/- Inverse-tree pruning count, staged slice
(part lean-c01f17b8d452).

Complementation pairs the `2^h` binary words of length `h`, and
one side of each pair is pruned (at most half costlier letters,
`exists_pruned_side` in the core file).  Hence at least
`2^(h-1)` words are pruned for `h >= 1`.  If an endpoint map is
injective on words and every word endpoint satisfies
`3^h * endpoint b <= 2^(totalExponent b) * B`, then there are at
least `2^(h-1)` distinct pruned endpoints, each satisfying
`3^h * y <= 32^h * B`.

NOT established here: the WalletInverseOddGrowth /
WalletOrbitBlockEmbedding instantiation (in particular that the
actual endpoint map is injective and satisfies the per-word
bound), the WalletCountedOrbitBlocks.count statement in
window-start progressions, and any transfer to
noDivergentOrbit / noNontrivialCycle.  Collatz is not proved. -/

namespace CollatzConjecture.InverseTreePruningCore

open Finset

/-- Complementation of a binary word. -/
def complementWord {h : ℕ} (b : Fin h → Bool) : Fin h → Bool :=
  fun i => !b i

theorem complementWord_injective {h : ℕ} :
    Function.Injective (complementWord (h := h)) := by
  intro a b hab
  funext i
  have hi := congrFun hab i
  unfold complementWord at hi
  have hi2 : (!a i) = (!b i) := hi
  cases ha : a i <;> cases hb : b i
  · rfl
  · rw [ha, hb] at hi2; exact absurd hi2 (by decide)
  · rw [ha, hb] at hi2; exact absurd hi2 (by decide)
  · rfl

theorem complementWord_complementWord {h : ℕ} (b : Fin h → Bool) :
    complementWord (complementWord b) = b := by
  funext i
  cases hbi : b i <;> simp [complementWord, hbi]

/-- The pruned words of length `h`: at most half costlier letters. -/
def prunedWords (h : ℕ) : Finset (Fin h → Bool) :=
  univ.filter (fun b => 2 * costlierCount b ≤ h)

theorem mem_prunedWords {h : ℕ} {b : Fin h → Bool} :
    b ∈ prunedWords h ↔ 2 * costlierCount b ≤ h := by
  unfold prunedWords
  simp

/-- Complementation covers every word by a pruned word, so the
pruned words are at least half of all `2^h` words. -/
theorem two_pow_le_two_mul_card_prunedWords (h : ℕ) :
    2 ^ h ≤ 2 * (prunedWords h).card := by
  have hunion : (univ : Finset (Fin h → Bool)) ⊆
      prunedWords h ∪ (prunedWords h).image complementWord := by
    intro b _
    by_cases hb : 2 * costlierCount b ≤ h
    · exact mem_union_left _ (mem_prunedWords.mpr hb)
    · have hcomp : 2 * costlierCount (complementWord b) ≤ h := by
        have hsum := costlierCount_complement b
        show 2 * costlierCount (fun i => !b i) ≤ h
        omega
      apply mem_union_right
      apply mem_image.mpr
      exact ⟨complementWord b, mem_prunedWords.mpr hcomp,
        complementWord_complementWord b⟩
  have hcard := card_le_card hunion
  have himage : ((prunedWords h).image complementWord).card
      = (prunedWords h).card :=
    card_image_of_injective _ complementWord_injective
  have huniv : (univ : Finset (Fin h → Bool)).card = 2 ^ h := by
    simp
  calc 2 ^ h = (univ : Finset (Fin h → Bool)).card := huniv.symm
    _ ≤ (prunedWords h ∪ (prunedWords h).image complementWord).card :=
        hcard
    _ ≤ (prunedWords h).card
          + ((prunedWords h).image complementWord).card :=
        card_union_le _ _
    _ = 2 * (prunedWords h).card := by rw [himage]; ring

/-- At least `2^(h-1)` pruned words for `h >= 1`. -/
theorem card_prunedWords_ge {h : ℕ} (hh : 1 ≤ h) :
    2 ^ (h - 1) ≤ (prunedWords h).card := by
  have hle := two_pow_le_two_mul_card_prunedWords h
  obtain ⟨k, rfl⟩ : ∃ k, h = k + 1 := ⟨h - 1, by omega⟩
  rw [pow_succ] at hle
  simp only [Nat.add_sub_cancel]
  omega

/-- Distinct pruned endpoints: an injective endpoint map with the
per-word exponent bound yields at least `2^(h-1)` distinct
endpoints, each with `3^h * y <= 32^h * B`.  Injectivity and the
per-word bound are explicit hypotheses, to be supplied by the
WalletInverseOddGrowth / WalletOrbitBlockEmbedding
instantiation. -/
theorem exists_distinct_pruned_endpoints {h : ℕ} (hh : 1 ≤ h)
    (endpoint : (Fin h → Bool) → ℕ)
    (hinj : Function.Injective endpoint)
    (lo hi : Fin h → ℕ) (hlo : ∀ i, lo i ≤ 4) (hhi : ∀ i, hi i ≤ 6)
    (B : ℕ)
    (hbound : ∀ b, 3 ^ h * endpoint b
      ≤ 2 ^ (totalExponent b lo hi) * B) :
    ∃ S : Finset ℕ, 2 ^ (h - 1) ≤ S.card ∧
      ∀ y ∈ S, 3 ^ h * y ≤ 32 ^ h * B := by
  refine ⟨(prunedWords h).image endpoint, ?_, ?_⟩
  · rw [card_image_of_injective _ hinj]
    exact card_prunedWords_ge hh
  · intro y hy
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hy
    have hpruned := mem_prunedWords.mp hb
    exact endpoint_bound
      (totalExponent_le_five_mul b lo hi hlo hhi hpruned) (hbound b)

#print axioms two_pow_le_two_mul_card_prunedWords
#print axioms card_prunedWords_ge
#print axioms exists_distinct_pruned_endpoints

end CollatzConjecture.InverseTreePruningCore
