import Collatz.Ledger.MixedDescent

/-!
# Incomparable inverse branches at last exits

For a finite family of odd parents whose next odd states belong to a finite
set S, at most |S| parents can be visited from S. The rest have disjoint
ordinary predecessor sets. S can include a start of a ray to be avoided.
-/

namespace CollatzConjecture.ExitBranchAntichain

open Function

/-- A visit at clock zero is allowed. -/
def Visits (a x : ℕ) : Prop := ∃ i, collatzStep^[i] a = x

private theorem odd_gap {x y k j : ℕ} (hx : Odd x)
    (h : 3 * x + 1 = 2 ^ k * y) (hj : Odd (collatzStep^[j + 1] x)) : k ≤ j :=
  le_of_not_gt fun hjk =>
    let d := k - (j + 1)
    have hk : k = j + (d + 1) := by omega
    have hf : 3 * x + 1 = 2 ^ j * (2 ^ (d + 1) * y) :=
      h.trans (by rw [hk, pow_add, mul_assoc])
    have he : Even (2 ^ (d + 1) * y) := (even_two.pow_of_ne_zero (Nat.succ_ne_zero d)).mul_right y
    (Nat.not_even_iff_odd.mpr hj)
      ((iterate_collatzStep_of_odd_affine (Nat.not_even_iff_odd.mpr hx) hf).symm ▸ he)

private def Parents (D S : Finset ℕ) : Prop :=
  ∀ x ∈ D, Odd x ∧ ∃ y ∈ S, ∃ k : ℕ, 3 * x + 1 = 2 ^ k * y

private theorem between {D S : Finset ℕ} (h : Parents D S) {a i j : ℕ}
    (hi : collatzStep^[i] a ∈ D) (hj : collatzStep^[j] a ∈ D) (hlt : i < j) :
    ∃ t, i < t ∧ t ≤ j ∧ collatzStep^[t] a ∈ S :=
  let d := j - (i + 1)
  have hj' : j = d + 1 + i := by omega
  have ho : Odd (collatzStep^[d + 1] (collatzStep^[i] a)) :=
    (iterate_add_apply collatzStep (d + 1) i a) ▸ (hj' ▸ (h _ hj).1 : Odd (collatzStep^[d + 1 + i] a))
  let ⟨hx, y, hy, k, he⟩ := h _ hi
  have hk := odd_gap hx he ho
  have heq : collatzStep^[k + 1 + i] a = y :=
    (iterate_add_apply collatzStep (k + 1) i a).trans
      (iterate_collatzStep_of_odd_affine (Nat.not_even_iff_odd.mpr hx) he)
  ⟨k + 1 + i, by omega, by omega, heq.symm ▸ hy⟩

open scoped Classical

private def From (S : Finset ℕ) (x : ℕ) : Prop := ∃ a ∈ S, Visits a x

private def Direct (S : Finset ℕ) (a x : ℕ) : Prop :=
  ∃ j, collatzStep^[j] a = x ∧ ∀ i, 0 < i → i ≤ j → collatzStep^[i] a ∉ S

private theorem closest {S : Finset ℕ} {x : ℕ} (hx : From S x) :
    ∃ a ∈ S, Direct S a x :=
  have h : ∃ j, ∃ a ∈ S, collatzStep^[j] a = x :=
    let ⟨a, ha, j, hj⟩ := hx
    ⟨j, a, ha, hj⟩
  let ⟨a, ha, hj⟩ := Nat.find_spec h
  ⟨a, ha, Nat.find h, hj, fun i hi hij hiS =>
    Nat.find_min h (show Nat.find h - i < Nat.find h by omega)
      ⟨_, hiS, (iterate_add_apply collatzStep (Nat.find h - i) i a).symm.trans
        ((congrArg (fun t => collatzStep^[t] a) (Nat.sub_add_cancel hij)).trans hj)⟩⟩

private theorem unique {D S : Finset ℕ} (h : Parents D S) {x y a : ℕ}
    (hx : x ∈ D) (hy : y ∈ D) (hu : Direct S a x) (hv : Direct S a y) : x = y :=
  let ⟨i, hi, ui⟩ := hu
  let ⟨j, hj, uj⟩ := hv
  have hxi : collatzStep^[i] a ∈ D := hi.symm ▸ hx
  have hyj : collatzStep^[j] a ∈ D := hj.symm ▸ hy
  match lt_trichotomy i j with
  | .inl hij =>
    let ⟨t, ht, htj, htS⟩ := between h hxi hyj hij
    (uj t (Nat.zero_lt_of_lt ht) htj htS).elim
  | .inr (.inl hij) => hi.symm.trans ((congrArg (fun t => collatzStep^[t] a) hij).trans hj)
  | .inr (.inr hji) =>
    let ⟨t, ht, hti, htS⟩ := between h hyj hxi hji
    (ui t (Nat.zero_lt_of_lt ht) hti htS).elim

/-- Only marked starts that actually see a candidate are charged. -/
noncomputable def active (D S : Finset ℕ) : Finset ℕ :=
  S.filter fun a => ∃ x ∈ D, Visits a x

private theorem blocked_le {D S : Finset ℕ} (h : Parents D S) :
    (D.filter (From S)).card ≤ (active D S).card :=
  let f := fun x => if h' : From S x then (closest h').choose else 0
  have hf (x : ℕ) (hx : From S x) : f x ∈ S ∧ Direct S (f x) x :=
    (show f x = (closest hx).choose from dite_eq_left hx).symm ▸ (closest hx).choose_spec
  Finset.card_le_card_of_injOn f
    (fun x hx =>
      let ⟨hxD, hxS⟩ := Finset.mem_filter.mp hx
      let ⟨ha, j, hj, _⟩ := hf x hxS
      Finset.mem_filter.mpr ⟨ha, x, hxD, j, hj⟩)
    (fun x hx y hy he =>
      let ⟨hxD, hxS⟩ := Finset.mem_filter.mp hx
      let ⟨hyD, hyS⟩ := Finset.mem_filter.mp hy
      unique h hxD hyD (hf x hxS).2 (he.symm ▸ (hf y hyS).2))

private theorem later {D S : Finset ℕ} (h : Parents D S) {a i j : ℕ}
    (hi : collatzStep^[i] a ∈ D) (hj : collatzStep^[j] a ∈ D) (hlt : i < j) :
    From S (collatzStep^[j] a) :=
  let ⟨t, _, htj, htS⟩ := between h hi hj hlt
  ⟨_, htS, j - t, (iterate_add_apply collatzStep (j - t) t a).symm.trans
    (congrArg (fun k => collatzStep^[k] a) (Nat.sub_add_cancel htj))⟩

/-- Remove the odd parents reachable from S. All remaining parents have disjoint
ordinary predecessor sets, and at most one candidate is lost per element of S. -/
theorem select_disjoint_parents (D S : Finset ℕ)
    (hp : ∀ x ∈ D, Odd x ∧ ∃ y ∈ S, ∃ k : ℕ, 3 * x + 1 = 2 ^ k * y) :
    ∃ A : Finset ℕ, A ⊆ D ∧ D.card ≤ A.card + (active D S).card ∧
      (∀ x ∈ A, ∀ a ∈ S, ¬ Visits a x) ∧
      ∀ x ∈ A, ∀ y ∈ A, ∀ n, Visits n x → Visits n y → x = y :=
  let A := D.filter (fun x => ¬ From S x)
  have size : D.card ≤ A.card + (active D S).card :=
    calc
      _ = A.card + (D.filter (From S)).card :=
        (Finset.card_filter_add_card_filter_not (s := D) (From S)).symm.trans (Nat.add_comm _ _)
      _ ≤ _ := add_le_add le_rfl (blocked_le (D := D) (S := S) hp)
  ⟨A, Finset.filter_subset _ _, size,
   fun _ hx a ha hv => (Finset.mem_filter.mp hx).2 ⟨a, ha, hv⟩,
   fun _ hx _ hy n vx vy =>
    let ⟨i, hi⟩ := vx
    let ⟨j, hj⟩ := vy
    let ⟨hxi, ux⟩ := Finset.mem_filter.mp (hi.symm ▸ hx : collatzStep^[i] n ∈ A)
    let ⟨hyj, uy⟩ := Finset.mem_filter.mp (hj.symm ▸ hy : collatzStep^[j] n ∈ A)
    match lt_trichotomy i j with
    | .inl hij => (uy (later hp hxi hyj hij)).elim
    | .inr (.inl hij) => hi.symm.trans ((congrArg (fun t => collatzStep^[t] n) hij).trans hj)
    | .inr (.inr hji) => (ux (later hp hyj hxi hji)).elim⟩

#print axioms select_disjoint_parents

private theorem later_visit {a x : ℕ} {i j : ℕ} (hi : collatzStep^[i] a = x) (hij : i ≤ j) :
    Visits x (collatzStep^[j] a) :=
  ⟨j - i, (congrArg (collatzStep^[j - i]) hi.symm).trans
    ((iterate_add_apply collatzStep (j - i) i a).symm.trans
      (congrArg (fun t => collatzStep^[t] a) (Nat.sub_add_cancel hij)))⟩

private theorem visit_trans {a x b : ℕ} (hx : Visits a x) (hb : Visits x b) : Visits a b :=
  let ⟨i, hi⟩ := hx
  let ⟨j, hj⟩ := hb
  ⟨j + i, (iterate_add_apply collatzStep j i a).trans
    ((congrArg (collatzStep^[j]) hi).trans hj)⟩

private theorem bypass {a x l : ℕ} (hx : Visits a x) (hl : ¬ Visits l x)
    (hxl : ¬ Visits x l) : ¬ Visits a l :=
  fun ⟨j, hj⟩ =>
    let ⟨i, hi⟩ := hx
    (le_total i j).elim
      (fun hij => hxl (hj ▸ later_visit hi hij))
      (fun hji => hl (hi ▸ later_visit hj hji))

/-- Finite-sample gain from the retained branches. The per-target count
floor is a hypothesis. Only candidates not visited from the lower exit
need to satisfy the bypass and count hypotheses. -/
theorem added_count_lower (D S P : Finset ℕ) (l b k : ℕ) (hl : l ∈ S)
    (hp : ∀ x ∈ D, Odd x ∧ ∃ y ∈ S, ∃ e : ℕ, 3 * x + 1 = 2 ^ e * y)
    (hb : ∀ x ∈ D, ¬ Visits l x → Visits x b ∧ ¬ Visits x l)
    (hf : ∀ x ∈ D, ¬ Visits l x → k ≤ (P.filter fun n => Visits n x).card) :
    (D.card - (active D S).card) * k ≤
      (P.filter fun n => Visits n b ∧ ¬ Visits n l).card :=
  let ⟨A, hA, hc, ha, hd⟩ := select_disjoint_parents D S hp
  let F := fun x => P.filter fun n => Visits n x
  have hdis : (A : Set ℕ).PairwiseDisjoint F :=
    fun x hx y hy hne => Finset.disjoint_left.mpr fun n hn hm =>
      hne (hd x hx y hy n (Finset.mem_filter.mp hn).2 (Finset.mem_filter.mp hm).2)
  have hsub : A.biUnion F ⊆ P.filter (fun n => Visits n b ∧ ¬ Visits n l) :=
    fun _ hn =>
      let ⟨x, hx, hnx⟩ := Finset.mem_biUnion.mp hn
      let ⟨hnP, hv⟩ := Finset.mem_filter.mp hnx
      have hu := ha x hx l hl
      have he := hb x (hA hx) hu
      Finset.mem_filter.mpr ⟨hnP, visit_trans hv he.1, bypass hv hu he.2⟩
  calc
    _ ≤ A.card * k := Nat.mul_le_mul_right k (by omega)
    _ = ∑ _x ∈ A, k := by simp
    _ ≤ ∑ x ∈ A, (F x).card := Finset.sum_le_sum fun x hx => hf x (hA hx) (ha x hx l hl)
    _ = (A.biUnion F).card := (Finset.card_biUnion hdis).symm
    _ ≤ _ := Finset.card_le_card hsub

#print axioms added_count_lower

end CollatzConjecture.ExitBranchAntichain
