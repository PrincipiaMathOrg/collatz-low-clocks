import Mathlib

/-! # Orbit-union packing: `n` forward orbits lose at most `n` points per step

For any map `f : α → α` and a finite set `N` of seeds, let `U` be the union of the forward orbits
of the seeds. Every finite `A ⊆ U` satisfies

  `A.card ≤ N.card + (A.image f).card`                       (`card_le_add_image`)

and, iterating, `A.card ≤ k * N.card + (A.image f^[k]).card` (`card_le_iterate`). Splitting off any
set of "high" points gives the recursion used for the packing estimate (7) of n-28c7da5f4f §6
(and n-e55a3afcf1, n-0db023d13f):

  `A.card ≤ k * N.card + (A.filter high).card + ((A.filter (¬ high ·)).image f^[k]).card`
                                                                  (`packing_step`).

Proof: add the seeds one at a time. The union `V` of the earlier orbits is forward closed. On the
new orbit outside `V`, `f` is injective and stays outside `V` except at the single point of largest
first-visit index (`period_bound`, `enter_bound`). So each seed costs at most one point.

The paper's list argument (delete the last `k` points of each simple list, then `T^k` is injective)
is replaced by this seed-by-seed count. Nothing here is specific to Collatz; the arithmetic count
of high points (parity-vector bijection) is a separate step. -/

namespace CollatzConjecture.OrbitUnionPacking

open Classical

variable {α : Type*} (f : α → α)

/-- The forward orbit of `s`. -/
def Orb (s : α) : Set α := {x | ∃ i, f^[i] s = x}

/-- The union of the forward orbits of the seeds in `N`. -/
def UnionOrb (N : Finset α) : Set α := {x | ∃ s ∈ N, x ∈ Orb f s}

theorem orb_step {s x : α} (h : x ∈ Orb f s) : f x ∈ Orb f s := by
  obtain ⟨i, rfl⟩ := h
  exact ⟨i + 1, by rw [Function.iterate_succ_apply']⟩

theorem unionOrb_step {N : Finset α} {x : α} (h : x ∈ UnionOrb f N) : f x ∈ UnionOrb f N := by
  obtain ⟨s, hs, hx⟩ := h
  exact ⟨s, hs, orb_step f hx⟩

theorem unionOrb_iterate {N : Finset α} {x : α} (h : x ∈ UnionOrb f N) (k : ℕ) :
    f^[k] x ∈ UnionOrb f N := by
  induction k with
  | zero => simpa using h
  | succ k ih => rw [Function.iterate_succ_apply']; exact unionOrb_step f ih

/-- After a coincidence `f^[a+1] s = f^[b+1] s` with `a < b`, every orbit point already
occurs at an index `≤ b`. -/
theorem period_bound {s : α} {a b : ℕ} (hab : a < b) (h : f^[a + 1] s = f^[b + 1] s) :
    ∀ j, ∃ j' ≤ b, f^[j] s = f^[j'] s := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    by_cases hj : j ≤ b
    · exact ⟨j, hj, rfl⟩
    · push Not at hj
      have e1 : f^[j] s = f^[j - (b + 1)] (f^[b + 1] s) := by
        rw [← Function.iterate_add_apply]; congr 1; omega
      have e2 : f^[j - (b + 1)] (f^[a + 1] s) = f^[j - (b - a)] s := by
        rw [← Function.iterate_add_apply]; congr 1; omega
      obtain ⟨j', hj', hjj⟩ := ih (j - (b - a)) (by omega)
      exact ⟨j', hj', by rw [e1, ← h, e2, hjj]⟩

/-- Once the orbit enters a forward-closed set it stays there. -/
theorem stays {V : Set α} (hV : ∀ x ∈ V, f x ∈ V) {s : α} {i : ℕ} (h : f^[i] s ∈ V) :
    ∀ j, i ≤ j → f^[j] s ∈ V := by
  intro j hij
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  induction d with
  | zero => simpa using h
  | succ d ih =>
    have := hV _ (ih (by omega))
    rwa [← Function.iterate_succ_apply' f (i + d) s] at this

/-- The first visit index of an orbit point. -/
noncomputable def idx {s x : α} (h : x ∈ Orb f s) : ℕ := Nat.find h

theorem idx_spec {s x : α} (h : x ∈ Orb f s) : f^[idx f h] s = x := Nat.find_spec h

theorem idx_min {s x : α} (h : x ∈ Orb f s) {j : ℕ} (hj : f^[j] s = x) : idx f h ≤ j :=
  Nat.find_min' h hj

theorem idx_inj {s x y : α} (hx : x ∈ Orb f s) (hy : y ∈ Orb f s) (e : idx f hx = idx f hy) :
    x = y := by
  rw [← idx_spec f hx, ← idx_spec f hy, e]

/-- Two distinct orbit points with the same image: every orbit point has first-visit index at
most the larger of theirs. -/
theorem collision_bound {s x y z : α} (hx : x ∈ Orb f s) (hy : y ∈ Orb f s) (hz : z ∈ Orb f s)
    (hne : x ≠ y) (e : f x = f y) : idx f hz ≤ max (idx f hx) (idx f hy) := by
  have key : ∀ {u v : α} (hu : u ∈ Orb f s) (hv : v ∈ Orb f s), idx f hu < idx f hv →
      f u = f v → idx f hz ≤ idx f hv := by
    intro u v hu hv hlt huv
    have h1 : f^[idx f hu + 1] s = f^[idx f hv + 1] s := by
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', idx_spec, idx_spec, huv]
    obtain ⟨j', hj', hjj⟩ := period_bound f hlt h1 (idx f hz)
    exact le_trans (idx_min f hz (by rw [← hjj, idx_spec])) hj'
  rcases lt_trichotomy (idx f hx) (idx f hy) with h | h | h
  · exact le_trans (key hx hy h e) (le_max_right _ _)
  · exact absurd (idx_inj f hx hy h) hne
  · exact le_trans (key hy hx h e.symm) (le_max_left _ _)

/-- If `f x` enters the forward-closed `V`, every orbit point outside `V` has first-visit index
at most that of `x`. -/
theorem enter_bound {V : Set α} (hV : ∀ x ∈ V, f x ∈ V) {s x z : α} (hx : x ∈ Orb f s)
    (hz : z ∈ Orb f s) (hzV : z ∉ V) (hfx : f x ∈ V) : idx f hz ≤ idx f hx := by
  by_contra hlt
  push Not at hlt
  have h1 : f^[idx f hx + 1] s ∈ V := by
    rw [Function.iterate_succ_apply', idx_spec]; exact hfx
  exact hzV (by rw [← idx_spec f hz]; exact stays f hV h1 _ (by omega))

/-- One new seed costs at most one point. `A` lies in the forward-closed `V` or in the orbit
of `s`; `A₁` is its part in `V`. -/
theorem step (V : Set α) (hV : ∀ x ∈ V, f x ∈ V) (s : α) (A : Finset α)
    (hA : ∀ x ∈ A, x ∈ V ∨ x ∈ Orb f s) :
    A.card + ((A.filter (· ∈ V)).image f).card
      ≤ (A.filter (· ∈ V)).card + (A.image f).card + 1 := by
  set A₁ := A.filter (· ∈ V)
  set A₂ := A.filter (· ∉ V)
  have hsplit : A.card = A₁.card + A₂.card := (Finset.card_filter_add_card_filter_not _).symm
  have h2orb : ∀ x ∈ A₂, x ∈ Orb f s := by
    intro x hx
    rw [Finset.mem_filter] at hx
    exact (hA x hx.1).resolve_left hx.2
  -- the index function on A₂
  let ι : α → ℕ := fun x => if h : x ∈ Orb f s then idx f h else 0
  have ι_eq : ∀ x (h : x ∈ Orb f s), ι x = idx f h := fun x h => by simp only [ι, dif_pos h]
  rcases A₂.eq_empty_or_nonempty with h0 | hne
  · -- nothing outside V
    have : A₂.card = 0 := by rw [h0]; rfl
    have hsub : A₁.image f ⊆ A.image f := Finset.image_subset_image (Finset.filter_subset _ _)
    have := Finset.card_le_card hsub
    omega
  · obtain ⟨t, ht, htmax⟩ := A₂.exists_max_image ι hne
    set A₂' := A₂.erase t
    have hA2' : A₂'.card + 1 = A₂.card := Finset.card_erase_add_one ht
    -- f is injective on A₂' and maps it outside V
    have hinj : Set.InjOn f (A₂' : Set α) := by
      intro x hx y hy e
      by_contra hxy
      have hx2 : x ∈ A₂ := Finset.mem_of_mem_erase hx
      have hy2 : y ∈ A₂ := Finset.mem_of_mem_erase hy
      have hxo := h2orb x hx2
      have hyo := h2orb y hy2
      have hto := h2orb t ht
      have hb := collision_bound f hxo hyo hto hxy e
      have hmx := htmax x hx2
      have hmy := htmax y hy2
      rw [ι_eq x hxo, ι_eq t hto] at hmx
      rw [ι_eq y hyo, ι_eq t hto] at hmy
      rcases le_total (idx f hxo) (idx f hyo) with hle | hle
      · rw [max_eq_right hle] at hb
        have := idx_inj f hto hyo (le_antisymm hb hmy)
        exact (Finset.ne_of_mem_erase hy) this.symm
      · rw [max_eq_left hle] at hb
        have := idx_inj f hto hxo (le_antisymm hb hmx)
        exact (Finset.ne_of_mem_erase hx) this.symm
    have hout : ∀ x ∈ A₂', f x ∉ V := by
      intro x hx hfx
      have hx2 : x ∈ A₂ := Finset.mem_of_mem_erase hx
      have hxo := h2orb x hx2
      have hto := h2orb t ht
      have htV : t ∉ V := (Finset.mem_filter.mp ht).2
      have hb := enter_bound f hV hxo hto htV hfx
      have hmx := htmax x hx2
      rw [ι_eq x hxo, ι_eq t hto] at hmx
      have := idx_inj f hto hxo (le_antisymm hb hmx)
      exact (Finset.ne_of_mem_erase hx) this.symm
    have hcard2 : (A₂'.image f).card = A₂'.card := Finset.card_image_of_injOn hinj
    have hdisj : Disjoint (A₁.image f) (A₂'.image f) := by
      rw [Finset.disjoint_left]
      intro y hy1 hy2
      obtain ⟨x1, hx1, rfl⟩ := Finset.mem_image.mp hy1
      obtain ⟨x2, hx2, e⟩ := Finset.mem_image.mp hy2
      have h1V : x1 ∈ V := (Finset.mem_filter.mp hx1).2
      exact hout x2 hx2 (e ▸ hV x1 h1V)
    have hsub : A₁.image f ∪ A₂'.image f ⊆ A.image f := by
      apply Finset.union_subset
      · exact Finset.image_subset_image (Finset.filter_subset _ _)
      · exact Finset.image_subset_image
          ((Finset.erase_subset _ _).trans (Finset.filter_subset _ _))
    have hu := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj, hcard2] at hu
    omega

/-- **Packing.** A finite subset of the union of `N.card` forward orbits loses at most
`N.card` points under `f`. -/
theorem card_le_add_image (N : Finset α) :
    ∀ A : Finset α, (∀ x ∈ A, x ∈ UnionOrb f N) → A.card ≤ N.card + (A.image f).card := by
  induction N using Finset.induction_on with
  | empty =>
    intro A hA
    rcases A.eq_empty_or_nonempty with h | ⟨x, hx⟩
    · simp [h]
    · obtain ⟨s, hs, _⟩ := hA x hx
      simp at hs
  | @insert s N hsN ih =>
    intro A hA
    let V : Set α := UnionOrb f N
    have hV : ∀ x ∈ V, f x ∈ V := fun x hx => unionOrb_step f hx
    have hA' : ∀ x ∈ A, x ∈ V ∨ x ∈ Orb f s := by
      intro x hx
      obtain ⟨s', hs', hxs⟩ := hA x hx
      rcases Finset.mem_insert.mp hs' with rfl | h
      · exact Or.inr hxs
      · exact Or.inl ⟨s', h, hxs⟩
    have hst := step f V hV s A hA'
    have hih := ih (A.filter (· ∈ V)) (fun x hx => (Finset.mem_filter.mp hx).2)
    rw [Finset.card_insert_of_notMem hsN]
    omega

/-- Iterated packing: `A.card ≤ k * N.card + (A.image f^[k]).card`. -/
theorem card_le_iterate (N : Finset α) (k : ℕ) :
    ∀ A : Finset α, (∀ x ∈ A, x ∈ UnionOrb f N) →
      A.card ≤ k * N.card + (A.image f^[k]).card := by
  induction k with
  | zero => intro A _; simp
  | succ k ih =>
    intro A hA
    have h1 := card_le_add_image f N A hA
    have hB : ∀ x ∈ A.image f, x ∈ UnionOrb f N := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      exact unionOrb_step f (hA x hx)
    have h2 := ih (A.image f) hB
    have e : (A.image f).image f^[k] = A.image f^[k + 1] := by
      rw [Finset.image_image, ← Function.iterate_succ]
    rw [e] at h2
    rw [Nat.succ_mul]
    omega

/-- **The recursion of n-28c7da5f4f (7).** Points of `A` that are not "high" are pushed forward
by `f^[k]`; each of the `N.card` orbits costs at most `k` points. -/
theorem packing_step (N : Finset α) (k : ℕ) (high : α → Prop)
    (A : Finset α) (hA : ∀ x ∈ A, x ∈ UnionOrb f N) :
    A.card ≤ k * N.card + (A.filter high).card
      + ((A.filter (¬ high ·)).image f^[k]).card := by
  have hsplit : A.card = (A.filter high).card + (A.filter (¬ high ·)).card :=
    (Finset.card_filter_add_card_filter_not _).symm
  have h := card_le_iterate f N k (A.filter (¬ high ·))
    (fun x hx => hA x (Finset.mem_filter.mp hx).1)
  omega

/-- The pushed-forward points stay in the orbit union, so the recursion can be iterated. -/
theorem image_iterate_subset (N : Finset α) (k : ℕ) (A : Finset α)
    (hA : ∀ x ∈ A, x ∈ UnionOrb f N) : ∀ y ∈ A.image f^[k], y ∈ UnionOrb f N := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
  exact unionOrb_iterate f (hA x hx) k

end CollatzConjecture.OrbitUnionPacking
