import Mathlib
import Collatz.Ledger.MixedResiduesMore

/-!
# Form evolution, merging, and the delta-cover invariant

Part lean-dbfc536bab35.

1. A form `(A, y)` stands for `X k = A + 3^y k`. Reading the bits of `k` from the lowest one,
`evolve` tracks `shortcutStep` on the whole subtree `k = r + 2^d k'`. Equal evolved forms merge.
2. On a rooted binary tree with monotone masks `G`, if the terms at every node cover what the
ancestors have not covered, the path union is exactly `G` at every node.

The bound of 729 terms per path does not follow from (2) alone (`count_needs_thin`). It holds for
a thinned selection, which always exists (`exists_thin`).

No mask semantics and no Row314 payment is claimed.
-/

namespace CollatzConjecture.FormEvolutionDeltaCover

/-! ### Part 1: form evolution -/

/-- One step of `(A, y)` along the bit `b`: add `b 3^y`, then apply the shortcut map. -/
def stepForm (b : Bool) (f : ℕ × ℕ) : ℕ × ℕ :=
  if (f.1 + b.toNat * 3 ^ f.2) % 2 = 0 then ((f.1 + b.toNat * 3 ^ f.2) / 2, f.2)
  else ((3 * (f.1 + b.toNat * 3 ^ f.2) + 1) / 2, f.2 + 1)

/-- Evolution along a word of bits, lowest bit first. -/
def evolve : List Bool → ℕ × ℕ → ℕ × ℕ
  | [], f => f
  | b :: bs, f => evolve bs (stepForm b f)

/-- The number with the given bits, lowest bit first. -/
def bitsVal : List Bool → ℕ
  | [] => 0
  | b :: bs => b.toNat + 2 * bitsVal bs

/-- The lowest `d` bits of `r`. -/
def bitsOf : ℕ → ℕ → List Bool
  | 0, _ => []
  | d + 1, r => decide (r % 2 = 1) :: bitsOf d (r / 2)

theorem bitsOf_length : ∀ d r : ℕ, (bitsOf d r).length = d
  | 0, _ => rfl
  | d + 1, r => congrArg Nat.succ (bitsOf_length d (r / 2))

theorem toNat_decide_odd (r : ℕ) : (decide (r % 2 = 1)).toNat = r % 2 := by
  rcases Nat.mod_two_eq_zero_or_one r with h | h <;> simp [h]

theorem bitsVal_bitsOf : ∀ d r : ℕ, r < 2 ^ d → bitsVal (bitsOf d r) = r
  | 0, r, h => by
    have h0 : r < 1 := h
    show 0 = r
    omega
  | d + 1, r, h => by
    have h2 : r < 2 * 2 ^ d := by
      have e : (2 : ℕ) ^ (d + 1) = 2 * 2 ^ d := by ring
      rw [← e]
      exact h
    have ih := bitsVal_bitsOf d (r / 2) (by omega)
    show (decide (r % 2 = 1)).toNat + 2 * bitsVal (bitsOf d (r / 2)) = r
    rw [toNat_decide_odd, ih]
    omega

theorem stepForm_eval (b : Bool) (f : ℕ × ℕ) (q : ℕ) :
    shortcutStep (f.1 + 3 ^ f.2 * (b.toNat + 2 * q))
      = (stepForm b f).1 + 3 ^ (stepForm b f).2 * q := by
  obtain ⟨A, y⟩ := f
  have e : A + 3 ^ y * (b.toNat + 2 * q) = (A + b.toNat * 3 ^ y) + 2 * (3 ^ y * q) := by ring
  show shortcutStep (A + 3 ^ y * (b.toNat + 2 * q)) = _
  rw [e]
  unfold stepForm
  dsimp only
  generalize A + b.toNat * 3 ^ y = c
  by_cases hc : c % 2 = 0
  · rw [if_pos hc]
    show (if Even (c + 2 * (3 ^ y * q)) then (c + 2 * (3 ^ y * q)) / 2
      else (3 * (c + 2 * (3 ^ y * q)) + 1) / 2) = c / 2 + 3 ^ y * q
    generalize 3 ^ y * q = z
    have he : Even (c + 2 * z) := by
      rw [Nat.even_iff]
      omega
    rw [if_pos he]
    omega
  · rw [if_neg hc]
    show (if Even (c + 2 * (3 ^ y * q)) then (c + 2 * (3 ^ y * q)) / 2
      else (3 * (c + 2 * (3 ^ y * q)) + 1) / 2) = (3 * c + 1) / 2 + 3 ^ (y + 1) * q
    have e3 : 3 ^ (y + 1) * q = 3 * (3 ^ y * q) := by ring
    rw [e3]
    generalize 3 ^ y * q = z
    have he : ¬ Even (c + 2 * z) := by
      rw [Nat.even_iff]
      omega
    rw [if_neg he]
    omega

/-- **Form evolution.** `T^d (X (r + 2^d k)) = A_d + 3^(y_d) k`, with `r` read off the word. -/
theorem evolve_eval : ∀ (bs : List Bool) (f : ℕ × ℕ) (k : ℕ),
    shortcutStep^[bs.length] (f.1 + 3 ^ f.2 * (bitsVal bs + 2 ^ bs.length * k))
      = (evolve bs f).1 + 3 ^ (evolve bs f).2 * k
  | [], f, k => by
    show f.1 + 3 ^ f.2 * (0 + 2 ^ 0 * k) = f.1 + 3 ^ f.2 * k
    rw [Nat.zero_add, pow_zero, one_mul]
  | b :: bs, f, k => by
    have e : bitsVal (b :: bs) + 2 ^ (bs.length + 1) * k
        = b.toNat + 2 * (bitsVal bs + 2 ^ bs.length * k) := by
      show b.toNat + 2 * bitsVal bs + 2 ^ (bs.length + 1) * k = _
      ring
    show shortcutStep^[bs.length]
        (shortcutStep (f.1 + 3 ^ f.2 * (bitsVal (b :: bs) + 2 ^ (bs.length + 1) * k)))
      = (evolve bs (stepForm b f)).1 + 3 ^ (evolve bs (stepForm b f)).2 * k
    rw [e, stepForm_eval]
    exact evolve_eval bs (stepForm b f) k

/-- The same statement indexed by the residue `r < 2^d`. -/
theorem evolve_eval_residue {d r : ℕ} (hr : r < 2 ^ d) (A y k : ℕ) :
    shortcutStep^[d] (A + 3 ^ y * (r + 2 ^ d * k))
      = (evolve (bitsOf d r) (A, y)).1 + 3 ^ (evolve (bitsOf d r) (A, y)).2 * k := by
  have h := evolve_eval (bitsOf d r) (A, y) k
  rw [bitsOf_length, bitsVal_bitsOf d r hr] at h
  exact h

theorem stepForm_pos (b : Bool) (f : ℕ × ℕ) (h : 0 < f.1) : 0 < (stepForm b f).1 := by
  unfold stepForm
  have hc : 0 < f.1 + b.toNat * 3 ^ f.2 := Nat.add_pos_left h _
  generalize f.1 + b.toNat * 3 ^ f.2 = c at hc ⊢
  by_cases h2 : c % 2 = 0
  · rw [if_pos h2]
    show 0 < c / 2
    omega
  · rw [if_neg h2]
    show 0 < (3 * c + 1) / 2
    omega

/-- Positivity: from `0 < A` every evolved form, hence every value it takes, is positive. -/
theorem evolve_pos : ∀ (bs : List Bool) (f : ℕ × ℕ), 0 < f.1 → 0 < (evolve bs f).1
  | [], _, h => h
  | b :: bs, f, h => evolve_pos bs (stepForm b f) (stepForm_pos b f h)

/-- **Merge.** Two forms that evolve to the same form along the residue `r` have the same
`d`-th iterate on the whole subtree `k = r + 2^d k'`. -/
theorem merge {d r : ℕ} (hr : r < 2 ^ d) {A y B z : ℕ}
    (h : evolve (bitsOf d r) (A, y) = evolve (bitsOf d r) (B, z)) (k : ℕ) :
    shortcutStep^[d] (A + 3 ^ y * (r + 2 ^ d * k))
      = shortcutStep^[d] (B + 3 ^ z * (r + 2 ^ d * k)) := by
  rw [evolve_eval_residue hr, evolve_eval_residue hr, h]

/-- Merge with different words, so with different clocks. -/
theorem merge_words {bs cs : List Bool} {f g : ℕ × ℕ} (h : evolve bs f = evolve cs g) (k : ℕ) :
    shortcutStep^[bs.length] (f.1 + 3 ^ f.2 * (bitsVal bs + 2 ^ bs.length * k))
      = shortcutStep^[cs.length] (g.1 + 3 ^ g.2 * (bitsVal cs + 2 ^ cs.length * k)) := by
  rw [evolve_eval, evolve_eval, h]

/-! ### Part 2: the delta-cover invariant

A node is its path from the root with the last bit first, so the parent of `b :: p` is `p` and
the ancestors of a node are its suffixes. -/

section Delta

variable {α ι : Type*} [DecidableEq α]

/-- The value of `c` at the parent; empty at the root. -/
def above (c : List Bool → Finset α) : List Bool → Finset α
  | [] => ∅
  | _ :: p => c p

/-- The union of the contributions along the path from the root. -/
def covered (C : List Bool → Finset α) : List Bool → Finset α
  | [] => C []
  | b :: p => C (b :: p) ∪ covered C p

/-- **Delta invariant.** Up to depth `N`: monotone masks, contributions inside the mask, and
every label not covered by the ancestors contributed at the node. Then the path union is `G`. -/
theorem covered_eq {N : ℕ} {G C : List Bool → Finset α}
    (hmono : ∀ b p, (b :: p).length ≤ N → G p ⊆ G (b :: p))
    (hsub : ∀ p, p.length ≤ N → C p ⊆ G p)
    (hdelta : ∀ p, p.length ≤ N → G p \ above (covered C) p ⊆ C p) :
    ∀ p, p.length ≤ N → covered C p = G p
  | [], h => by
    refine Finset.Subset.antisymm (hsub [] h) ?_
    intro x hx
    exact hdelta [] h (Finset.mem_sdiff.mpr ⟨hx, Finset.notMem_empty x⟩)
  | b :: p, h => by
    have hp : p.length ≤ N := le_trans (Nat.le_succ _) h
    have ih := covered_eq hmono hsub hdelta p hp
    refine Finset.Subset.antisymm ?_ ?_
    · refine Finset.union_subset (hsub _ h) ?_
      rw [ih]
      exact hmono b p h
    · intro x hx
      by_cases hc : x ∈ covered C p
      · exact Finset.mem_union_right _ hc
      · exact Finset.mem_union_left _ (hdelta (b :: p) h (Finset.mem_sdiff.mpr ⟨hx, hc⟩))

/-- Cover relative to the parent mask is the same hypothesis, and is checkable node by node. -/
theorem covered_eq_of_parent {N : ℕ} {G C : List Bool → Finset α}
    (hmono : ∀ b p, (b :: p).length ≤ N → G p ⊆ G (b :: p))
    (hsub : ∀ p, p.length ≤ N → C p ⊆ G p)
    (hnew : ∀ p, p.length ≤ N → G p \ above G p ⊆ C p) :
    ∀ p, p.length ≤ N → covered C p = G p
  | [], h => by
    refine Finset.Subset.antisymm (hsub [] h) ?_
    intro x hx
    exact hnew [] h (Finset.mem_sdiff.mpr ⟨hx, Finset.notMem_empty x⟩)
  | b :: p, h => by
    have hp : p.length ≤ N := le_trans (Nat.le_succ _) h
    have ih := covered_eq_of_parent hmono hsub hnew p hp
    show C (b :: p) ∪ covered C p = G (b :: p)
    rw [ih]
    refine Finset.Subset.antisymm (Finset.union_subset (hsub _ h) (hmono b p h)) ?_
    intro x hx
    by_cases hc : x ∈ G p
    · exact Finset.mem_union_right _ hc
    · exact Finset.mem_union_left _ (hnew (b :: p) h (Finset.mem_sdiff.mpr ⟨hx, hc⟩))

/-! ### The frontier -/

variable [Fintype α]

/-- A frontier node: full, with no full proper ancestor. -/
def IsFrontier (G : List Bool → Finset α) (p : List Bool) : Prop :=
  G p = Finset.univ ∧ ∀ q, q <:+ p → q ≠ p → G q ≠ Finset.univ

/-- Every path that meets a full node meets a frontier node. -/
theorem exists_frontier (G : List Bool → Finset α) :
    ∀ p : List Bool, (∃ q, q <:+ p ∧ G q = Finset.univ) → ∃ q, q <:+ p ∧ IsFrontier G q
  | [], ⟨q, hq, hG⟩ => by
    have h0 : q = [] := List.suffix_nil.mp hq
    subst h0
    refine ⟨[], hq, hG, ?_⟩
    intro r hr hne
    exact absurd (List.suffix_nil.mp hr) hne
  | b :: p, ⟨q, hq, hG⟩ => by
    by_cases h : ∃ r, r <:+ p ∧ G r = Finset.univ
    · obtain ⟨r, hr, hf⟩ := exists_frontier G p h
      exact ⟨r, hr.trans (List.suffix_cons b p), hf⟩
    · rcases List.suffix_cons_iff.mp hq with h1 | h1
      · subst h1
        refine ⟨b :: p, hq, hG, ?_⟩
        intro r hr hne hfull
        rcases List.suffix_cons_iff.mp hr with h2 | h2
        · exact hne h2
        · exact h ⟨r, h2, hfull⟩
      · exact absurd ⟨q, h1, hG⟩ h

/-! ### Counting terms along a path -/

/-- The number of terms on the path from the root. -/
def pathTerms (terms : List Bool → Finset ι) : List Bool → ℕ
  | [] => (terms []).card
  | b :: p => (terms (b :: p)).card + pathTerms terms p

omit [Fintype α] in
/-- With at most one term per new label, a path carries at most `|G p|` terms. -/
theorem pathTerms_le {N : ℕ} {G : List Bool → Finset α} {terms : List Bool → Finset ι}
    (hmono : ∀ b p, (b :: p).length ≤ N → G p ⊆ G (b :: p))
    (hthin : ∀ p, p.length ≤ N → (terms p).card ≤ (G p \ above G p).card) :
    ∀ p, p.length ≤ N → pathTerms terms p ≤ (G p).card
  | [], h => (hthin [] h).trans (Finset.card_le_card Finset.sdiff_subset)
  | b :: p, h => by
    have hp : p.length ≤ N := le_trans (Nat.le_succ _) h
    have ih := pathTerms_le hmono hthin p hp
    have h1 : (terms (b :: p)).card ≤ (G (b :: p) \ G p).card := hthin (b :: p) h
    have h2 : (G (b :: p) \ G p).card + (G p).card = (G (b :: p)).card :=
      Finset.card_sdiff_add_card_eq_card (hmono b p h)
    show (terms (b :: p)).card + pathTerms terms p ≤ (G (b :: p)).card
    omega

omit [Fintype α] in
/-- One term per label of `S` is enough. -/
theorem thin_one (mask : ι → Finset α) (S : Finset α) (t : Finset ι) :
    ∃ t' : Finset ι, t' ⊆ t ∧ t'.card ≤ S.card ∧ (S ⊆ t.biUnion mask → S ⊆ t'.biUnion mask) := by
  classical
  by_cases h : S ⊆ t.biUnion mask
  · have h1 : ∀ x : {x // x ∈ S}, ∃ i, i ∈ t ∧ (x : α) ∈ mask i := fun x =>
      Finset.mem_biUnion.mp (h x.2)
    choose f hf using h1
    refine ⟨S.attach.image f, ?_, ?_, ?_⟩
    · intro i hi
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hi
      exact (hf x).1
    · exact Finset.card_image_le.trans (le_of_eq Finset.card_attach)
    · intro _ x hx
      exact Finset.mem_biUnion.mpr
        ⟨f ⟨x, hx⟩, Finset.mem_image.mpr ⟨⟨x, hx⟩, Finset.mem_attach _ _, rfl⟩, (hf ⟨x, hx⟩).2⟩
  · exact ⟨∅, Finset.empty_subset _, by simp, fun h' => absurd h' h⟩

omit [Fintype α] in
/-- Any covering family of terms has a covering subfamily with at most one term per new label. -/
theorem exists_thin {N : ℕ} {G : List Bool → Finset α} (mask : ι → Finset α)
    (terms : List Bool → Finset ι)
    (hnew : ∀ p, p.length ≤ N → G p \ above G p ⊆ (terms p).biUnion mask) :
    ∃ terms' : List Bool → Finset ι, (∀ p, terms' p ⊆ terms p) ∧
      (∀ p, (terms' p).card ≤ (G p \ above G p).card) ∧
      ∀ p, p.length ≤ N → G p \ above G p ⊆ (terms' p).biUnion mask := by
  choose t' h1 h2 h3 using fun p => thin_one mask (G p \ above G p) (terms p)
  exact ⟨t', h1, h2, fun p hp => h3 p (hnew p hp)⟩

end Delta

/-- **Delta-cover frontier theorem**, for 729 labels and depth at most 40. The path union is `G`
at every node, and a subfamily of the terms has the same property with at most 729 terms on every
path. In particular both unions are full at a frontier node. -/
theorem delta_frontier {ι : Type*} {G : List Bool → Finset (Fin 729)}
    (mask : ι → Finset (Fin 729)) (terms : List Bool → Finset ι)
    (hmono : ∀ b p, (b :: p).length ≤ 40 → G p ⊆ G (b :: p))
    (hsub : ∀ p, p.length ≤ 40 → ∀ i ∈ terms p, mask i ⊆ G p)
    (hdelta : ∀ p, p.length ≤ 40 →
      G p \ above (covered fun q => (terms q).biUnion mask) p ⊆ (terms p).biUnion mask) :
    (∀ p, p.length ≤ 40 → covered (fun q => (terms q).biUnion mask) p = G p) ∧
      ∃ terms' : List Bool → Finset ι, (∀ p, terms' p ⊆ terms p) ∧
        (∀ p, p.length ≤ 40 → covered (fun q => (terms' q).biUnion mask) p = G p) ∧
        ∀ p, p.length ≤ 40 → pathTerms terms' p ≤ 729 := by
  have hC : ∀ p, p.length ≤ 40 → (terms p).biUnion mask ⊆ G p := fun p hp =>
    Finset.biUnion_subset.mpr (hsub p hp)
  have hcov := covered_eq (C := fun q => (terms q).biUnion mask) hmono hC hdelta
  have hnew : ∀ p, p.length ≤ 40 → G p \ above G p ⊆ (terms p).biUnion mask := by
    intro p hp
    cases p with
    | nil => exact hdelta [] hp
    | cons b p =>
      have h1 : covered (fun q => (terms q).biUnion mask) p = G p :=
        hcov p (le_trans (Nat.le_succ _) hp)
      have h2 : G (b :: p) \ covered (fun q => (terms q).biUnion mask) p
          ⊆ (terms (b :: p)).biUnion mask := hdelta (b :: p) hp
      rw [h1] at h2
      exact h2
  obtain ⟨t', h1, h2, h3⟩ := exists_thin mask terms hnew
  refine ⟨hcov, t', h1, ?_, ?_⟩
  · refine covered_eq_of_parent (C := fun q => (t' q).biUnion mask) hmono ?_ h3
    intro p hp
    exact Finset.biUnion_subset.mpr fun i hi => hsub p hp i (h1 p hi)
  · intro p hp
    refine (pathTerms_le hmono (fun q _ => h2 q) p hp).trans ?_
    exact (Finset.card_le_univ (G p)).trans (le_of_eq (Fintype.card_fin 729))

/-- Redundant terms: every hypothesis of the invariant allows any number `M > 0` of terms at the
root. -/
theorem redundant_terms (α : Type*) [DecidableEq α] [Fintype α] (M : ℕ) (hM : 0 < M) :
    ∃ (G : List Bool → Finset α) (mask : ℕ → Finset α) (terms : List Bool → Finset ℕ),
      (∀ b p, G p ⊆ G (b :: p)) ∧ (∀ p, ∀ i ∈ terms p, mask i ⊆ G p) ∧
      (∀ p, G p \ above (covered fun q => (terms q).biUnion mask) p ⊆ (terms p).biUnion mask) ∧
      pathTerms terms [] = M := by
  refine ⟨fun _ => Finset.univ, fun _ => Finset.univ, fun _ => Finset.range M,
    fun _ _ => Finset.Subset.refl _, fun _ _ _ => Finset.Subset.refl _, ?_,
    Finset.card_range M⟩
  intro p x _
  exact Finset.mem_biUnion.mpr ⟨0, Finset.mem_range.mpr hM, Finset.mem_univ x⟩

/-- The 729 bound needs thinning: redundant terms satisfy every hypothesis of `delta_frontier`
and put 730 terms on the root path. -/
theorem count_needs_thin :
    ∃ (G : List Bool → Finset (Fin 729)) (mask : ℕ → Finset (Fin 729))
      (terms : List Bool → Finset ℕ),
      (∀ b p, G p ⊆ G (b :: p)) ∧ (∀ p, ∀ i ∈ terms p, mask i ⊆ G p) ∧
      (∀ p, G p \ above (covered fun q => (terms q).biUnion mask) p ⊆ (terms p).biUnion mask) ∧
      pathTerms terms [] = 730 :=
  redundant_terms (Fin 729) 730 (Nat.succ_pos 729)

end CollatzConjecture.FormEvolutionDeltaCover

#print axioms CollatzConjecture.FormEvolutionDeltaCover.evolve_eval_residue
#print axioms CollatzConjecture.FormEvolutionDeltaCover.merge
#print axioms CollatzConjecture.FormEvolutionDeltaCover.exists_frontier
#print axioms CollatzConjecture.FormEvolutionDeltaCover.delta_frontier
#print axioms CollatzConjecture.FormEvolutionDeltaCover.count_needs_thin
