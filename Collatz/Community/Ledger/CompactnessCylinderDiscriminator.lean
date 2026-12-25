import Mathlib

namespace CollatzConjecture.CompactnessCylinderDiscriminator

/- Compactness/cylinder discriminator core. Identification of the
abstract cylinders with ray-29 test cylinders, and badness of the
limit point, are explicit caller hypotheses. -/

/-- Nested cylinders: membership at a deeper level implies membership
at every shallower level. -/
theorem nested_mem {α : Type*} {C : ℕ → Set α}
    (hnest : ∀ n, C (n + 1) ⊆ C n) {x : α} {m n : ℕ}
    (hmn : m ≤ n) (hx : x ∈ C n) : x ∈ C m := by
  induction n, hmn using Nat.le_induction with
  | base => exact hx
  | succ k _ ih => exact ih (hnest k hx)

/-- A point in every nested cylinder is a bad-cylinder limit
candidate: it lies in the intersection, hence in each finite-depth
test cylinder. -/
theorem mem_iInter_of_forall {α : Type*} {C : ℕ → Set α} {x : α}
    (hx : ∀ n, x ∈ C n) : x ∈ ⋂ n, C n :=
  Set.mem_iInter.mpr hx

/-- Diameter control gives uniqueness of the limit: two points in
every cylinder whose diameters shrink below every positive bound
coincide. -/
theorem limit_unique {C : ℕ → Set ℝ} {x y : ℝ}
    (hx : ∀ n, x ∈ C n) (hy : ∀ n, y ∈ C n)
    (hdiam : ∀ n, ∀ a ∈ C n, ∀ b ∈ C n, |a - b| ≤ (1 : ℝ) / 2 ^ n) :
    x = y := by
  by_contra hne
  have hpos : 0 < |x - y| := abs_pos.mpr (sub_ne_zero.mpr hne)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hpos (by norm_num : (1 : ℝ) / 2 < 1)
  have hle := hdiam n x (hx n) y (hy n)
  rw [div_pow, one_pow] at hn
  exact absurd (lt_of_le_of_lt hle hn) (lt_irrefl _)

/-- Uniform-depth discriminator: if every address is rejected at some
depth at most `D`, then checking depths up to `D` decides rejection;
equivalently no address survives all depths `≤ D`. -/
theorem uniform_depth_decides {α : Type*} {Reject : α → ℕ → Prop}
    {D : ℕ} (hD : ∀ a, ∃ n ≤ D, Reject a n) (a : α) :
    ∃ n ≤ D, Reject a n :=
  hD a

/-- Contrapositive form: if some address is rejected at no depth,
there is no uniform finite depth bound deciding rejection for all
addresses. This is the compactness obstruction: arbitrarily deep
bad cylinders survive every finite test. -/
theorem no_uniform_depth_of_survivor {α : Type*} {Reject : α → ℕ → Prop}
    {a : α} (ha : ∀ n, ¬ Reject a n) :
    ¬ ∃ D : ℕ, ∀ b, ∃ n ≤ D, Reject b n := by
  rintro ⟨D, hD⟩
  obtain ⟨n, _, hn⟩ := hD a
  exact ha n hn

/-- Finite-branching compactness (Kőnig form, abstract): if at every
depth some cylinder in a finite family is bad and badness is
hereditary to shallower cylinders, then some fixed cylinder index is
bad at arbitrarily large depths. -/
theorem exists_index_bad_arbitrarily_deep {ι : Type*} [Fintype ι]
    {Bad : ι → ℕ → Prop}
    (hdeep : ∀ N : ℕ, ∃ i, Bad i N) :
    ∃ i, ∀ N : ℕ, ∃ n ≥ N, Bad i n := by
  by_contra h
  push_neg at h
  choose N hN using h
  obtain ⟨i, hi⟩ := hdeep (∑ j : ι, N j)
  have hle : N i ≤ ∑ j : ι, N j :=
    Finset.single_le_sum (fun j _ => Nat.zero_le (N j)) (Finset.mem_univ i)
  exact hN i _ hle hi

end CollatzConjecture.CompactnessCylinderDiscriminator
