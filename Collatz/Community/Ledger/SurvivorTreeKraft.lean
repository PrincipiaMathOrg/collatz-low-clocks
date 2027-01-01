import Mathlib

/-!
# Ternary survivor tree: Kraft checksum and histogram sums (n-757c121801, n-bd6fd974d1)

Level-`k` nodes are coefficients `c < 3^k`; children of `c` are `c + d·3^k`, `d < 3`.
For any hit sets `H : ℕ → Finset ℕ` (`H k` plays the role of the paper's `H_{24+k}`),
`S 0 = {0}`, `S (k+1) = children (S k) \ H k`.

* `S_subset`: `S k ⊆ [0, 3^k)`; `card_children`: `|children (S k)| = 3 |S k|`.
* `killed_add`: `killed k + |S (k+1)| = 3 |S k|` (`killed k = |children (S k) ∩ H k|`).
* `kraft`: `Σ_{k<K} killed k / 3^(k+1) + |S K| / 3^K = 1` (cylinder partition identity).
* `sum_type`: `Σ_{c ∈ S k} type c = |S (k+1)|` (`type c` = surviving children of `c`).
* `hist_sum`, `hist_weighted`: histogram rows sum to `|S k|`, weighted sums to `|S (k+1)|`.
* `b15_killed`, `b15_kraft`: with `|S_k| = 1,2,5,13,35,90,225,611` (k = 0..7),
  killed counts are `(1,1,2,4,15,45,64)` and `Σ killed_k/3^k + 611/2187 = 1`.
-/

namespace CollatzConjecture.SurvivorTreeKraft

open Finset

/-- Children of `c` at level `k`. -/
def childSet (k c : ℕ) : Finset ℕ := (range 3).image (fun d => c + d * 3 ^ k)

def children (k : ℕ) (S : Finset ℕ) : Finset ℕ := S.biUnion (childSet k)

/-- Survivor sets. -/
def S (H : ℕ → Finset ℕ) : ℕ → Finset ℕ
  | 0 => {0}
  | k + 1 => children k (S H k) \ H k

def killed (H : ℕ → Finset ℕ) (k : ℕ) : ℕ := (children k (S H k) ∩ H k).card

/-- Branching type: number of surviving children. -/
def type (H : ℕ → Finset ℕ) (k c : ℕ) : ℕ := (childSet k c \ H k).card

def hist (H : ℕ → Finset ℕ) (k j : ℕ) : ℕ := ((S H k).filter (fun c => type H k c = j)).card

theorem eq_of_child {k c c' d d' : ℕ} (hc : c < 3 ^ k) (hc' : c' < 3 ^ k)
    (h : c + d * 3 ^ k = c' + d' * 3 ^ k) : c = c' := by
  have := congrArg (· % 3 ^ k) h
  simp only [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt hc'] at this
  exact this

theorem card_childSet (k c : ℕ) : (childSet k c).card = 3 := by
  unfold childSet
  rw [Finset.card_image_of_injOn, Finset.card_range]
  intro d₁ _ d₂ _ h
  have h' : d₁ * 3 ^ k = d₂ * 3 ^ k := Nat.add_left_cancel h
  exact Nat.eq_of_mul_eq_mul_right (by positivity) h'

theorem S_subset (H : ℕ → Finset ℕ) : ∀ k, S H k ⊆ range (3 ^ k)
  | 0 => by intro x hx; simp [S] at hx; simp [hx]
  | k + 1 => by
    intro x hx
    simp only [S, children, childSet, Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_image,
      Finset.mem_range] at hx
    obtain ⟨⟨c, hc, d, hd, rfl⟩, _⟩ := hx
    have hc' := Finset.mem_range.mp (S_subset H k hc)
    have : d * 3 ^ k ≤ 2 * 3 ^ k := Nat.mul_le_mul_right _ (by omega)
    rw [Finset.mem_range, pow_succ]
    omega

theorem disj (H : ℕ → Finset ℕ) (k : ℕ) (T : ℕ → Finset ℕ)
    (hT : ∀ c, T c ⊆ childSet k c) :
    ∀ x ∈ S H k, ∀ y ∈ S H k, x ≠ y → Disjoint (T x) (T y) := by
  intro x hx y hy hxy
  rw [Finset.disjoint_left]
  intro z hzx hzy
  have h1 := hT x hzx
  have h2 := hT y hzy
  simp only [childSet, Finset.mem_image] at h1 h2
  obtain ⟨d, _, rfl⟩ := h1
  obtain ⟨d', _, h⟩ := h2
  exact hxy (eq_of_child (Finset.mem_range.mp (S_subset H k hx))
    (Finset.mem_range.mp (S_subset H k hy)) h.symm)

theorem card_children (H : ℕ → Finset ℕ) (k : ℕ) :
    (children k (S H k)).card = 3 * (S H k).card := by
  unfold children
  rw [Finset.card_biUnion (disj H k (childSet k) (fun c => subset_refl _))]
  simp only [card_childSet, Finset.sum_const, smul_eq_mul]
  ring

theorem killed_add (H : ℕ → Finset ℕ) (k : ℕ) :
    killed H k + (S H (k + 1)).card = 3 * (S H k).card := by
  unfold killed
  show _ + (children k (S H k) \ H k).card = _
  rw [add_comm, Finset.card_sdiff_add_card_inter, card_children]

theorem kraft (H : ℕ → Finset ℕ) : ∀ K : ℕ,
    ∑ k ∈ range K, (killed H k : ℚ) / 3 ^ (k + 1) + ((S H K).card : ℚ) / 3 ^ K = 1
  | 0 => by simp [S]
  | K + 1 => by
    have hk : (killed H K : ℚ) + (S H (K + 1)).card = 3 * (S H K).card := by
      exact_mod_cast killed_add H K
    have e : (killed H K : ℚ) / 3 ^ (K + 1) + ((S H (K + 1)).card : ℚ) / 3 ^ (K + 1)
        = ((S H K).card : ℚ) / 3 ^ K := by
      rw [← add_div, hk, pow_succ, mul_comm ((3:ℚ) ^ K) 3,
        mul_div_mul_left _ _ (by norm_num : (3:ℚ) ≠ 0)]
    rw [Finset.sum_range_succ, add_assoc, e]
    exact kraft H K

theorem S_succ_eq (H : ℕ → Finset ℕ) (k : ℕ) :
    S H (k + 1) = (S H k).biUnion (fun c => childSet k c \ H k) := by
  ext x
  simp only [S, children, Finset.mem_sdiff, Finset.mem_biUnion]
  constructor
  · rintro ⟨⟨c, hc, hx⟩, hH⟩
    exact ⟨c, hc, hx, hH⟩
  · rintro ⟨c, hc, hx, hH⟩
    exact ⟨⟨c, hc, hx⟩, hH⟩

theorem sum_type (H : ℕ → Finset ℕ) (k : ℕ) :
    ∑ c ∈ S H k, type H k c = (S H (k + 1)).card := by
  rw [S_succ_eq, Finset.card_biUnion (disj H k _ (fun c => Finset.sdiff_subset))]
  rfl

theorem type_le (H : ℕ → Finset ℕ) (k c : ℕ) : type H k c ≤ 3 := by
  unfold type
  rw [← card_childSet k c]
  exact Finset.card_le_card Finset.sdiff_subset

theorem hist_sum (H : ℕ → Finset ℕ) (k : ℕ) :
    ∑ j ∈ range 4, hist H k j = (S H k).card := by
  unfold hist
  exact (Finset.card_eq_sum_card_fiberwise
    (fun c _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (type_le H k c)))).symm

theorem hist_weighted (H : ℕ → Finset ℕ) (k : ℕ) :
    ∑ j ∈ range 4, j * hist H k j = (S H (k + 1)).card := by
  calc ∑ j ∈ range 4, j * hist H k j
      = ∑ j ∈ range 4, ∑ c ∈ (S H k).filter (fun c => type H k c = j), type H k c := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_congr rfl (fun x hx => (Finset.mem_filter.mp hx).2), Finset.sum_const,
          smul_eq_mul]
        unfold hist
        ring
    _ = ∑ c ∈ S H k, type H k c := by
        rw [Finset.sum_fiberwise_of_maps_to
          (fun c _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (type_le H k c)))]
    _ = (S H (k + 1)).card := sum_type H k

/-- Histogram row `[h0,h1,h2,h3]` at level `k` determines `|S k|` and `|S (k+1)|`. -/
theorem cards_of_hist (H : ℕ → Finset ℕ) (k h0 h1 h2 h3 : ℕ)
    (e0 : hist H k 0 = h0) (e1 : hist H k 1 = h1) (e2 : hist H k 2 = h2)
    (e3 : hist H k 3 = h3) :
    (S H k).card = h0 + h1 + h2 + h3 ∧ (S H (k + 1)).card = h1 + 2 * h2 + 3 * h3 := by
  constructor
  · rw [← hist_sum]
    simp [Finset.sum_range_succ, e0, e1, e2, e3]
  · rw [← hist_weighted]
    simp [Finset.sum_range_succ, e0, e1, e2, e3]
    try ring

theorem b15_killed (H : ℕ → Finset ℕ) (h1 : (S H 1).card = 2) (h2 : (S H 2).card = 5)
    (h3 : (S H 3).card = 13) (h4 : (S H 4).card = 35) (h5 : (S H 5).card = 90)
    (h6 : (S H 6).card = 225) (h7 : (S H 7).card = 611) :
    killed H 0 = 1 ∧ killed H 1 = 1 ∧ killed H 2 = 2 ∧ killed H 3 = 4 ∧
      killed H 4 = 15 ∧ killed H 5 = 45 ∧ killed H 6 = 64 := by
  have h0 : (S H 0).card = 1 := by simp [S]
  have k0 : killed H 0 + (S H 1).card = 3 * (S H 0).card := killed_add H 0
  have k1 : killed H 1 + (S H 2).card = 3 * (S H 1).card := killed_add H 1
  have k2 : killed H 2 + (S H 3).card = 3 * (S H 2).card := killed_add H 2
  have k3 : killed H 3 + (S H 4).card = 3 * (S H 3).card := killed_add H 3
  have k4 : killed H 4 + (S H 5).card = 3 * (S H 4).card := killed_add H 4
  have k5 : killed H 5 + (S H 6).card = 3 * (S H 5).card := killed_add H 5
  have k6 : killed H 6 + (S H 7).card = 3 * (S H 6).card := killed_add H 6
  omega

theorem b15_kraft (H : ℕ → Finset ℕ) (h7 : (S H 7).card = 611) :
    ∑ k ∈ range 7, (killed H k : ℚ) / 3 ^ (k + 1) + 611 / 2187 = 1 := by
  have := kraft H 7
  rw [h7] at this
  norm_num at this ⊢
  linarith

theorem b15_checksum :
    (1:ℚ)/3 + 1/9 + 2/27 + 4/81 + 15/243 + 45/729 + 64/2187 + 611/2187 = 1 := by
  norm_num

end CollatzConjecture.SurvivorTreeKraft
