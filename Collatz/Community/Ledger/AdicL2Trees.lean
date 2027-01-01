import Collatz.Community.Ledger.AdicL2Lemmas

/-!
# Lemmas 2 and 4 of l2dim §2 (Jensen tree inequality; sumsets of trees) in `ZMod (a^m)`

Nodes of `S ⊆ ZMod (a^m)` at level `l` are the reductions `S mod a^l` (`nodes`); the children
of a level-`l` node at level `l'` are the level-`l'` nodes above it (`children`).

* `card_fibre`: each fibre of `ZMod (a^{j+e}) → ZMod (a^j)` (shifted) has `a^e` points.
* `block_sumset` (one block, in the quotient `ZMod (a^D)`, `D = j + e`): if `B` meets `R`
  classes mod `a^j` and `|C_i| > a^{e−1}`, `k ≥ D·a^D`, then `|B + C_1 + ⋯ + C_k| ≥ R·a^e`.
* `node_children`: if every level-`l` node of `H` has `> a^{e−1}` children at level `l+D` and
  every level-`l` node of `A` has `≥ R` children at level `l + j`, then every level-`l` node
  of `A + kH` has `≥ R·a^e` children at level `l + D` (critic-364 erratum 8 is `nodes_sumset`).
* Counting along levels: `card_nodes_step_ge`, `card_nodes_step_le`, `card_nodes_self`.
* **`tree_sumset` (Lemma 4).** `m = ℓD`, `H` with `> a^{e_s−1}` children per level-`sD` node,
  `A` uniform for the levels `sD < sD + j_s < (s+1)D` (`j_s = D − e_s`) with `R^top_s`,
  `R^bot_s` children; `k ≥ D·a^D`. Then `|A|·Π_s a^{e_s} ≤ |A + kH|·Π_s R^bot_s`.
* `sum_ball_mu`: ball masses of `μ_{l+d}` project to `μ_l(y)·M_A^d` (consistency of levels).
* **`jensen_tree` (Lemma 2).** For a probability `f` on `ZMod (a^m)` with exact localisation
  at levels `0 = L 0 ≤ ⋯ ≤ L n = m` (constants `Λ_i`), `A` uniform with `r_i` children,
  `f ∈ (α/2, α]` on `A`, `Σ_A f² ≥ θΛ_m`:
  `Σ_i max(log r_i, log(1/Λ_i)) ≤ log(1/Λ_m) + log(4/θ)`. Per-node core: `node_jensen`.
-/

namespace CollatzConjecture.Ledger.AdicL2Trees

open Finset
open CollatzConjecture.Ledger.AdicL2Lemmas
open CollatzConjecture.Ledger.CoalescenceRecursion (GS gw gfun)

/-- The sumset `B + C_0 + ⋯ + C_{k−1}`. -/
def sumset {G : Type*} [AddCommMonoid G] [DecidableEq G] {k : ℕ} (B : Finset G)
    (C : Fin k → Finset G) : Finset G :=
  (B ×ˢ Fintype.piFinset C).image (fun p => p.1 + ∑ i, p.2 i)

lemma mem_sumset {G : Type*} [AddCommMonoid G] [DecidableEq G] {k : ℕ} {B : Finset G}
    {C : Fin k → Finset G} {z : G} :
    z ∈ sumset B C ↔ ∃ b ∈ B, ∃ c : Fin k → G, (∀ i, c i ∈ C i) ∧ z = b + ∑ i, c i := by
  unfold sumset
  simp only [mem_image, mem_product, Fintype.mem_piFinset, Prod.exists]
  constructor
  · rintro ⟨b, c, ⟨hb, hc⟩, rfl⟩; exact ⟨b, hb, c, hc, rfl⟩
  · rintro ⟨b, hb, c, hc, rfl⟩; exact ⟨b, c, ⟨hb, hc⟩, rfl⟩

variable (a : ℕ) [NeZero a]

/-- Each (shifted) fibre of `ZMod (a^{j+e}) → ZMod (a^j)` has exactly `a^e` points. -/
theorem card_fibre (j e : ℕ) (x : ZMod (a ^ (j + e))) (y : ZMod (a ^ j)) :
    (univ.filter (fun β : ZMod (a ^ (j + e)) =>
      red a (Nat.le_add_right j e) (β - x) = y)).card = a ^ e := by
  have hset : univ.filter (fun β : ZMod (a ^ (j + e)) => red a (Nat.le_add_right j e) (β - x) = y)
      = univ.image (fun t : ZMod (a ^ e) => x + lift a j e y + emb a j e t) := by
    ext β
    simp only [mem_filter, mem_univ, true_and, mem_image]
    constructor
    · intro h
      obtain ⟨t, ht⟩ := exists_emb a (β - x) (lift a j e y) (by rw [h, red_lift])
      exact ⟨t, by linear_combination -ht⟩
    · rintro ⟨t, rfl⟩
      rw [show x + lift a j e y + emb a j e t - x = lift a j e y + emb a j e t by ring, map_add,
        red_lift, red_emb, add_zero]
  rw [hset, card_image_of_injective _ (fun s t h => emb_injective a j e (add_left_cancel h)),
    card_univ, ZMod.card]

/-- **One block of Lemma 4** (in the quotient `ZMod (a^D)`, `D = j + e`): if `B` meets `R`
classes mod `a^j`, `|C_i| > a^{e−1}` and `k ≥ D·a^D`, then `|B + C_1 + ⋯ + C_k| ≥ R·a^e`. -/
theorem block_sumset (hp : a.Prime) {j e k : ℕ} (B : Finset (ZMod (a ^ (j + e))))
    (C : Fin k → Finset (ZMod (a ^ (j + e)))) (hC : ∀ i, a ^ e < a * (C i).card)
    (hk : (j + e) * a ^ (j + e) ≤ k) :
    (B.image (red a (Nat.le_add_right j e))).card * a ^ e ≤ (sumset B C).card := by
  classical
  obtain ⟨x, hx⟩ := coset_lemma a hp (Nat.le_add_left e j) C hC hk
  rw [Nat.add_sub_cancel] at hx
  set T := B.image (red a (Nat.le_add_right j e))
  set P := univ.filter (fun β : ZMod (a ^ (j + e)) => red a (Nat.le_add_right j e) (β - x) ∈ T)
  have hP : P.card = T.card * a ^ e := by
    rw [card_eq_sum_card_fiberwise (f := fun β => red a (Nat.le_add_right j e) (β - x)) (s := P)
      (t := T) (fun β hβ => (mem_filter.mp (mem_coe.mp hβ)).2)]
    refine sum_const_nat (fun y hy => ?_)
    rw [filter_filter, ← card_fibre a j e x y]
    congr 1
    refine filter_congr (fun β _ => ?_)
    constructor
    · exact fun h => h.2
    · intro h; exact ⟨h ▸ hy, h⟩
  rw [← hP]
  refine card_le_card (fun β hβ => ?_)
  obtain ⟨b, hb, hbβ⟩ := mem_image.mp (mem_filter.mp hβ).2
  obtain ⟨t, ht⟩ := exists_emb a (β - x) b hbβ.symm
  obtain ⟨c, hc, hsum⟩ := hx (t.val : ZMod (a ^ (j + e)))
  rw [mem_sumset]
  refine ⟨b, hb, c, hc, ?_⟩
  rw [hsum]; unfold emb at ht; linear_combination ht

/-! ## Nodes and children -/

/-- The level-`l` nodes of `S ⊆ ZMod (a^m)`. -/
noncomputable def nodes {m l : ℕ} (h : l ≤ m) (S : Finset (ZMod (a ^ m))) :
    Finset (ZMod (a ^ l)) :=
  S.image (red a h)

/-- The children at level `l'` of a level-`l` node `x` of `S`. -/
noncomputable def children {m l l' : ℕ} (h : l ≤ l') (h' : l' ≤ m) (S : Finset (ZMod (a ^ m)))
    (x : ZMod (a ^ l)) : Finset (ZMod (a ^ l')) :=
  (nodes a h' S).filter (fun y => red a h y = x)

omit [NeZero a] in
lemma red_red {l l' m : ℕ} (h : l ≤ l') (h' : l' ≤ m) (z : ZMod (a ^ m)) :
    red a h (red a h' z) = red a (h.trans h') z := by
  have := RingHom.ext_zmod ((red a h).comp (red a h')) (red a (h.trans h'))
  exact RingHom.congr_fun this z

omit [NeZero a] in
/-- Erratum 8 of critic-364: the nodes of a sumset are the sums of the nodes. -/
lemma red_sum {m l k : ℕ} (h : l ≤ m) (c : Fin k → ZMod (a ^ m)) :
    red a h (∑ i, c i) = ∑ i, red a h (c i) := map_sum _ _ _

omit [NeZero a] in
lemma card_nodes_eq_sum {m l l' : ℕ} (h : l ≤ l') (h' : l' ≤ m) (S : Finset (ZMod (a ^ m))) :
    (nodes a h' S).card = ∑ x ∈ nodes a (h.trans h') S, (children a h h' S x).card := by
  apply card_eq_sum_card_fiberwise
  intro y hy
  obtain ⟨z, hz, rfl⟩ := mem_image.mp (mem_coe.mp hy)
  exact mem_coe.mpr (mem_image.mpr ⟨z, hz, (red_red a h h' z).symm⟩)

omit [NeZero a] in
theorem card_nodes_step_ge {m l l' : ℕ} (h : l ≤ l') (h' : l' ≤ m) (S : Finset (ZMod (a ^ m)))
    (r : ℕ) (hr : ∀ x ∈ nodes a (h.trans h') S, r ≤ (children a h h' S x).card) :
    (nodes a (h.trans h') S).card * r ≤ (nodes a h' S).card := by
  rw [card_nodes_eq_sum a h h', ← smul_eq_mul, ← sum_const]
  exact sum_le_sum hr

omit [NeZero a] in
theorem card_nodes_step_le {m l l' : ℕ} (h : l ≤ l') (h' : l' ≤ m) (S : Finset (ZMod (a ^ m)))
    (r : ℕ) (hr : ∀ x ∈ nodes a (h.trans h') S, (children a h h' S x).card ≤ r) :
    (nodes a h' S).card ≤ (nodes a (h.trans h') S).card * r := by
  rw [card_nodes_eq_sum a h h', ← smul_eq_mul, ← sum_const]
  exact sum_le_sum hr

omit [NeZero a] in
theorem card_nodes_self {m l : ℕ} (h : l ≤ m) (hl : l = m) (S : Finset (ZMod (a ^ m))) :
    (nodes a h S).card = S.card := by
  subst hl
  unfold nodes
  have : red a h = RingHom.id _ := RingHom.ext_zmod _ _
  rw [this]; simp

omit [NeZero a] in
lemma card_nodes_zero {m : ℕ} (h : 0 ≤ m) (S : Finset (ZMod (a ^ m))) :
    (nodes a h S).card ≤ 1 := by
  have := card_le_univ (nodes a h S)
  rw [ZMod.card] at this
  exact le_of_le_of_eq this (pow_zero a)

omit [NeZero a] in
lemma one_le_card_nodes {m l : ℕ} (h : l ≤ m) {S : Finset (ZMod (a ^ m))} (hS : S.Nonempty) :
    1 ≤ (nodes a h S).card :=
  card_pos.mpr (hS.image _)

lemma red_emb_level {l j e : ℕ} (h : l + j ≤ l + (j + e)) (β : ZMod (a ^ (j + e))) :
    red a h (emb a l (j + e) β) = emb a l j (red a (Nat.le_add_right j e) β) := by
  have hβ : red a (Nat.le_add_right j e) β = ((β.val : ℕ) : ZMod (a ^ j)) := by
    unfold red; rw [ZMod.castHom_apply, ZMod.cast_eq_val]
  rw [hβ, emb_natCast]
  unfold emb
  rw [map_mul, map_pow, map_natCast, map_natCast]

/-- `ι` is additive over finite sums. -/
lemma emb_sum (n k : ℕ) {ι : Type*} (s : Finset ι) (γ : ι → ZMod (a ^ k)) :
    emb a n k (∑ i ∈ s, γ i) = ∑ i ∈ s, emb a n k (γ i) :=
  map_sum (AddMonoidHom.mk' (emb a n k) (emb_add a n k)) γ s

/-- **Children of a node of `A + kH`.** If every level-`l` node of `H` has `> a^{e−1}` children
at level `l + (j+e)` and every level-`l` node of `A` has `≥ R` children at level `l + j`,
then every level-`l` node of `A + kH` has `≥ R·a^e` children at level `l + (j+e)`
(`k ≥ (j+e)·a^{j+e}`). -/
theorem node_children (hp : a.Prime) {m l l1 l2 j e k : ℕ} (hl1 : l1 = l + j)
    (hl2 : l2 = l + (j + e)) (hlm : l ≤ m) (hl1m : l1 ≤ m) (hl2m : l2 ≤ m) (hll1 : l ≤ l1)
    (hll2 : l ≤ l2) (A H : Finset (ZMod (a ^ m))) (R : ℕ)
    (hA : ∀ x ∈ nodes a hlm A, R ≤ (children a hll1 hl1m A x).card)
    (hH : ∀ x ∈ nodes a hlm H, a ^ e < a * (children a hll2 hl2m H x).card)
    (hk : (j + e) * a ^ (j + e) ≤ k) :
    ∀ x ∈ nodes a hlm (sumset A (fun _ : Fin k => H)),
      R * a ^ e ≤ (children a hll2 hl2m (sumset A (fun _ : Fin k => H)) x).card := by
  classical
  subst hl1 hl2
  intro x hx
  obtain ⟨z, hz, rfl⟩ := mem_image.mp hx
  obtain ⟨a0, ha0, h, hh, rfl⟩ := mem_sumset.mp hz
  have hlj : l + j ≤ l + (j + e) := by omega
  set r := red a hl2m
  set B := univ.filter
    (fun β : ZMod (a ^ (j + e)) => ∃ a' ∈ A, r a' = r a0 + emb a l (j + e) β) with hBdef
  set C : Fin k → Finset (ZMod (a ^ (j + e))) := fun i => univ.filter
    (fun γ => ∃ h' ∈ H, r h' = r (h i) + emb a l (j + e) γ) with hCdef
  -- the children of the nodes of `H` sit in the `C i`
  have hC : ∀ i, a ^ e < a * (C i).card := by
    intro i
    have h1 := hH (red a hlm (h i)) (mem_image_of_mem _ (hh i))
    refine lt_of_lt_of_le h1 (Nat.mul_le_mul_left _ ?_)
    calc (children a hll2 hl2m H (red a hlm (h i))).card
        ≤ ((C i).image (fun γ => r (h i) + emb a l (j + e) γ)).card := by
          refine card_le_card (fun y hy => ?_)
          obtain ⟨hy1, hy2⟩ := mem_filter.mp hy
          obtain ⟨h', hh', rfl⟩ := mem_image.mp hy1
          have hr : red a (Nat.le_add_right l (j + e)) (r h') =
              red a (Nat.le_add_right l (j + e)) (r (h i)) := by
            rw [red_red, red_red]; rw [red_red] at hy2; exact hy2
          obtain ⟨γ, hγ⟩ := exists_emb a (r h') (r (h i)) hr
          exact mem_image.mpr ⟨γ, mem_filter.mpr ⟨mem_univ _, h', hh', hγ⟩, hγ.symm⟩
      _ ≤ (C i).card := card_image_le
  -- the children of the node of `a0` at level `l + j` come from `B mod a^j`
  have hB : R ≤ (B.image (red a (Nat.le_add_right j e))).card := by
    refine (hA (red a hlm a0) (mem_image_of_mem _ ha0)).trans ?_
    calc (children a hll1 hl1m A (red a hlm a0)).card
        ≤ ((B.image (red a (Nat.le_add_right j e))).image
            (fun ρ => red a hlj (r a0) + emb a l j ρ)).card := by
          refine card_le_card (fun y hy => ?_)
          obtain ⟨hy1, hy2⟩ := mem_filter.mp hy
          obtain ⟨a', ha', rfl⟩ := mem_image.mp hy1
          have hr : red a (Nat.le_add_right l (j + e)) (r a') =
              red a (Nat.le_add_right l (j + e)) (r a0) := by
            rw [red_red, red_red]; rw [red_red] at hy2; exact hy2
          obtain ⟨β, hβ⟩ := exists_emb a (r a') (r a0) hr
          refine mem_image.mpr ⟨red a (Nat.le_add_right j e) β,
            mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _, a', ha', hβ⟩), ?_⟩
          rw [← red_emb_level a hlj β, ← map_add, ← hβ, red_red]
      _ ≤ _ := card_image_le
  have hblock := block_sumset a hp B C hC hk
  -- the sumset `B + ΣC` injects into the children of the node `x` of `A + kH`
  have hinj : (sumset B C).card ≤
      (children a hll2 hl2m (sumset A (fun _ : Fin k => H)) (red a hlm (a0 + ∑ i, h i))).card := by
    refine card_le_card_of_injOn (fun σ => r (a0 + ∑ i, h i) + emb a l (j + e) σ) ?_ ?_
    · intro σ hσ
      obtain ⟨β, hβB, γ, hγ, rfl⟩ := mem_sumset.mp (mem_coe.mp hσ)
      obtain ⟨a', ha', ha'eq⟩ := (mem_filter.mp hβB).2
      have hγ' : ∀ i, ∃ h' ∈ H, r h' = r (h i) + emb a l (j + e) (γ i) :=
        fun i => (mem_filter.mp (hγ i)).2
      choose h' hh' heq using hγ'
      refine mem_coe.mpr (mem_filter.mpr ⟨mem_image.mpr ⟨a' + ∑ i, h' i,
        mem_sumset.mpr ⟨a', ha', h', hh', rfl⟩, ?_⟩, ?_⟩)
      · have heq' : ∀ i, red a hl2m (h' i) = r (h i) + emb a l (j + e) (γ i) := heq
        dsimp only
        rw [map_add, map_sum, map_add, map_sum, ha'eq, emb_add, emb_sum]
        simp_rw [heq']
        rw [sum_add_distrib]; ring
      · rw [map_add, red_red, red_emb, add_zero]
    · intro σ _ σ' _ hσσ
      exact emb_injective a l (j + e) (add_left_cancel hσσ)
  calc R * a ^ e ≤ (B.image (red a (Nat.le_add_right j e))).card * a ^ e :=
        Nat.mul_le_mul_right _ hB
    _ ≤ (sumset B C).card := hblock
    _ ≤ _ := hinj

/-! ## Lemma 4 -/

lemma lv0 {s ℓ D : ℕ} (hs : s ≤ ℓ) : s * D ≤ ℓ * D := Nat.mul_le_mul_right D hs
lemma lvS (s D : ℕ) : s * D ≤ (s + 1) * D := Nat.mul_le_mul_right D (Nat.le_succ s)
lemma lvT (s D j : ℕ) : s * D ≤ s * D + j := Nat.le_add_right _ _
lemma lvB {s D j : ℕ} (hj : j ≤ D) : s * D + j ≤ (s + 1) * D := by rw [Nat.succ_mul]; omega
lemma lvTm {s ℓ D j : ℕ} (hs : s < ℓ) (hj : j ≤ D) : s * D + j ≤ ℓ * D :=
  (lvB hj).trans (lv0 hs)

/-- **Lemma 4 of l2dim §2 (sumsets of trees, exact).** `a` prime, `m = ℓD`. `H` has
`> a^{e_s−1}` children (`a^{e_s} < a·#`) at level `(s+1)D` above each level-`sD` node; `A` is
uniform for the levels `sD < sD + j_s < (s+1)D` (`j_s = D − e_s`) with `R^top_s` and
`R^bot_s` children; `k ≥ D·a^D`. Then `|A + kH| ≥ |A|·Π_s a^{e_s}/R^bot_s`. -/
theorem tree_sumset (hp : a.Prime) {ℓ D k : ℕ} (A H : Finset (ZMod (a ^ (ℓ * D))))
    (hA : A.Nonempty) (hH : H.Nonempty) (e Rtop Rbot : ℕ → ℕ) (he : ∀ s, e s ≤ D)
    (hk : D * a ^ D ≤ k)
    (hHc : ∀ s (hs : s < ℓ), ∀ x ∈ nodes a (lv0 hs.le) H,
      a ^ e s < a * (children a (lvS s D) (lv0 hs) H x).card)
    (hAtop : ∀ s (hs : s < ℓ), ∀ x ∈ nodes a (lv0 hs.le) A,
      (children a (lvT s D (D - e s)) (lvTm hs (Nat.sub_le D (e s))) A x).card = Rtop s)
    (hAbot : ∀ s (hs : s < ℓ), ∀ x ∈ nodes a (lvTm hs (Nat.sub_le D (e s))) A,
      (children a (lvB (Nat.sub_le D (e s))) (lv0 hs) A x).card = Rbot s) :
    A.card * ∏ s ∈ range ℓ, a ^ e s ≤
      (sumset A (fun _ : Fin k => H)).card * ∏ s ∈ range ℓ, Rbot s := by
  classical
  set SS := sumset A (fun _ : Fin k => H)
  -- upper count for `A`
  have hup : ∀ s (hs : s ≤ ℓ), (nodes a (lv0 (D := D) hs) A).card ≤
      ∏ t ∈ range s, (Rtop t * Rbot t) := by
    intro s
    induction s with
    | zero =>
      intro hs
      have := card_le_univ (nodes a (lv0 (D := D) hs) A)
      rw [ZMod.card] at this
      exact le_of_le_of_eq this (by simp)
    | succ s ih =>
      intro hs
      have hs' : s < ℓ := hs
      have h1 := card_nodes_step_le a (lvB (s := s) (Nat.sub_le D (e s))) (lv0 hs) A (Rbot s)
        (fun x hx => le_of_eq (hAbot s hs' x hx))
      have h2 := card_nodes_step_le a (lvT s D (D - e s)) (lvTm hs' (Nat.sub_le D (e s))) A
        (Rtop s) (fun x hx => le_of_eq (hAtop s hs' x hx))
      have h3 := ih hs'.le
      rw [prod_range_succ]
      calc (nodes a (lv0 hs) A).card
          ≤ (nodes a (lvTm hs' (Nat.sub_le D (e s))) A).card * Rbot s := h1
        _ ≤ (nodes a (lv0 (D := D) hs'.le) A).card * Rtop s * Rbot s :=
            Nat.mul_le_mul_right _ h2
        _ ≤ (∏ t ∈ range s, (Rtop t * Rbot t)) * Rtop s * Rbot s :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h3)
        _ = _ := by ring
  -- lower count for the sumset
  have hSS : SS.Nonempty := by
    obtain ⟨a0, ha0⟩ := hA
    obtain ⟨h0, hh0⟩ := hH
    exact ⟨a0 + ∑ _i : Fin k, h0, mem_sumset.mpr ⟨a0, ha0, fun _ => h0, fun _ => hh0, rfl⟩⟩
  have hlow : ∀ s (hs : s ≤ ℓ), ∏ t ∈ range s, (Rtop t * a ^ e t) ≤
      (nodes a (lv0 (D := D) hs) SS).card := by
    intro s
    induction s with
    | zero => intro hs; simpa using one_le_card_nodes a (lv0 (D := D) hs) hSS
    | succ s ih =>
      intro hs
      have hs' : s < ℓ := hs
      have hjD : D - e s + e s = D := Nat.sub_add_cancel (he s)
      have hnode := node_children a hp (m := ℓ * D) (l := s * D) (l1 := s * D + (D - e s))
        (l2 := (s + 1) * D) (j := D - e s) (e := e s) (k := k) rfl
        (by rw [hjD, Nat.succ_mul]) (lv0 hs'.le) (lvTm hs' (Nat.sub_le D (e s))) (lv0 hs)
        (lvT s D (D - e s)) (lvS s D) A H (Rtop s)
        (fun x hx => le_of_eq (hAtop s hs' x hx).symm) (hHc s hs') (by rw [hjD]; exact hk)
      have h1 := card_nodes_step_ge a (lvS s D) (lv0 hs) SS (Rtop s * a ^ e s) hnode
      rw [prod_range_succ]
      exact (Nat.mul_le_mul_right _ (ih hs'.le)).trans h1
  have hAc : A.card ≤ ∏ t ∈ range ℓ, (Rtop t * Rbot t) := by
    rw [← card_nodes_self a (lv0 (D := D) (le_refl ℓ)) rfl A]; exact hup ℓ le_rfl
  have hSc : ∏ t ∈ range ℓ, (Rtop t * a ^ e t) ≤ SS.card := by
    rw [← card_nodes_self a (lv0 (D := D) (le_refl ℓ)) rfl SS]; exact hlow ℓ le_rfl
  calc A.card * ∏ s ∈ range ℓ, a ^ e s
      ≤ (∏ t ∈ range ℓ, (Rtop t * Rbot t)) * ∏ s ∈ range ℓ, a ^ e s :=
        Nat.mul_le_mul_right _ hAc
    _ = (∏ t ∈ range ℓ, (Rtop t * a ^ e t)) * ∏ s ∈ range ℓ, Rbot s := by
        rw [prod_mul_distrib, prod_mul_distrib]; ring
    _ ≤ SS.card * ∏ s ∈ range ℓ, Rbot s := Nat.mul_le_mul_right _ hSc

/-! ## Consistency of the truncated model across levels -/

/-- Projection: the level-`(l+d)` masses inside the ball `y` add up to
`μ_l(y)·Σ_{v ∈ GS A d} ρ^{|v|}` (the mass of `d` further gaps). So `μ_m/M_A^m` is a probability
whose ball masses are the normalised `μ_l`, and `localisation` is the hypothesis `hloc` of
`jensen_tree` for it. -/
theorem sum_ball_mu (ha : Odd a) (A : ℕ) (ρ : ℝ) (l d : ℕ) (y : ZMod (a ^ l)) :
    ∑ z ∈ univ.filter (fun z : ZMod (a ^ (l + d)) => red a (Nat.le_add_right l d) z = y),
      mu a A ρ (l + d) z = mu a A ρ l y * ∑ v ∈ GS A d, ρ ^ (gw v).length := by
  rw [sum_congr rfl (fun z hz => mu_ball a ha A ρ l d y z (mem_filter.mp hz).2), sum_comm]
  have hmu : mu a A ρ l y = ∑ u ∈ (GS A l).filter (fun u => X a l u = y), ρ ^ (gw u).length := by
    unfold mu gfun; rw [sum_filter]
  rw [hmu, sum_mul]
  refine sum_congr rfl (fun u hu => ?_)
  rw [← mul_sum]
  congr 1
  unfold fcopy gfun
  rw [sum_comm]
  refine sum_congr rfl (fun v _ => ?_)
  rw [sum_ite_eq]
  have hin : X a (l + d) u + (a : ZMod (a ^ (l + d))) ^ l * hh a (l + d) ^ (gw u).length *
      X a (l + d) v ∈ univ.filter (fun z : ZMod (a ^ (l + d)) => red a (Nat.le_add_right l d) z = y) := by
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rw [map_add, map_mul, map_mul, map_pow, map_natCast, apow_self, zero_mul, zero_mul, add_zero,
      red_X a ha]
    exact (mem_filter.mp hu).2
  simp only [hin, ↓reduceIte]

/-! ## Lemma 2 of l2dim §2 (branching of norm-carrying trees; one Jensen inequality)

Stated for an arbitrary probability `f` on `ZMod (a^m)` satisfying Lemma 1 (exact localisation)
at the given levels: critic-364 §2 shows this is the only input from self-similarity. -/

section Jensen

/-- The mass of the level-`l` ball `x` under `f`. -/
noncomputable def M {m l : ℕ} (h : l ≤ m) (f : ZMod (a ^ m) → ℝ) (x : ZMod (a ^ l)) : ℝ :=
  ∑ z ∈ univ.filter (fun z => red a h z = x), f z

lemma M_children {m l l' : ℕ} (h : l ≤ l') (h' : l' ≤ m) (f : ZMod (a ^ m) → ℝ)
    (x : ZMod (a ^ l)) :
    ∑ y ∈ univ.filter (fun y => red a h y = x), M a h' f y = M a (h.trans h') f x := by
  unfold M
  rw [← sum_fiberwise_of_maps_to (s := univ.filter (fun z => red a (h.trans h') z = x))
    (t := univ.filter (fun y => red a h y = x)) (g := red a h') ?_]
  · refine sum_congr rfl (fun y hy => sum_congr ?_ (fun _ _ => rfl))
    have hy' := (mem_filter.mp hy).2
    ext z
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · intro hz; refine ⟨?_, hz⟩; rw [← red_red a h h', hz, hy']
    · exact fun hz => hz.2
  · intro z hz
    simp only [mem_filter, mem_univ, true_and] at hz ⊢
    rw [red_red]; exact hz

lemma M_nonneg {m l : ℕ} (h : l ≤ m) {f : ZMod (a ^ m) → ℝ} (hf : ∀ z, 0 ≤ f z)
    (x : ZMod (a ^ l)) : 0 ≤ M a h f x :=
  sum_nonneg (fun z _ => hf z)

lemma f_le_M {m l : ℕ} (h : l ≤ m) {f : ZMod (a ^ m) → ℝ} (hf : ∀ z, 0 ≤ f z) (u : ZMod (a ^ m)) :
    f u ≤ M a h f (red a h u) :=
  single_le_sum (f := f) (fun z _ => hf z) (mem_filter.mpr ⟨mem_univ _, rfl⟩)

lemma M_top {m l : ℕ} (h : l ≤ m) (hl : l = m) (f : ZMod (a ^ m) → ℝ) (u : ZMod (a ^ m)) :
    M a h f (red a h u) = f u := by
  subst hl
  have : red a h = RingHom.id _ := RingHom.ext_zmod _ _
  unfold M; rw [this]
  simp [Finset.filter_eq']

lemma M_bottom {m l : ℕ} (h : l ≤ m) (hl : l = 0) (f : ZMod (a ^ m) → ℝ) (x : ZMod (a ^ l)) :
    M a h f x = ∑ z, f z := by
  subst hl
  have hs : Subsingleton (ZMod (a ^ 0)) :=
    Fintype.card_le_one_iff_subsingleton.mp (by rw [ZMod.card]; simp)
  unfold M
  rw [filter_true_of_mem (fun z _ => Subsingleton.elim _ _)]

/-- Concavity of `log` (via `log t ≤ t − 1`): `Σ_Y log q ≤ |Y|·log(Σ_Y q/|Y|)`. -/
lemma sum_log_le {ι : Type*} (Y : Finset ι) (q : ι → ℝ) (hq : ∀ y ∈ Y, 0 < q y)
    (hY : Y.Nonempty) :
    ∑ y ∈ Y, Real.log (q y) ≤ Y.card * Real.log ((∑ y ∈ Y, q y) / Y.card) := by
  set S := ∑ y ∈ Y, q y
  set r : ℝ := (Y.card : ℝ)
  have hS : 0 < S := sum_pos hq hY
  have hr : 0 < r := by simp only [r]; exact_mod_cast hY.card_pos
  have key : ∀ y ∈ Y, Real.log (q y) + Real.log (r / S) ≤ q y * (r / S) - 1 := by
    intro y hy
    rw [← Real.log_mul (hq y hy).ne' (div_pos hr hS).ne']
    exact Real.log_le_sub_one_of_pos (mul_pos (hq y hy) (div_pos hr hS))
  have hsum := sum_le_sum key
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, sum_sub_distrib, ← sum_mul, sum_const,
    nsmul_eq_mul, mul_one] at hsum
  have h1 : S * (r / S) = r := by field_simp
  rw [h1] at hsum
  have h2 : Real.log (S / r) = - Real.log (r / S) := by
    rw [← Real.log_inv, inv_div]
  rw [h2]
  linarith

/-- **The per-node Jensen bound.** `r ≥ 1` children with masses `p_y > 0`, `Σ p_y ≤ P`,
`Σ p_y² ≤ P²Λ`: `Σ_y log(P/p_y) ≥ r·max(log r, (log r + log(1/Λ))/2)`. -/
lemma node_jensen {ι : Type*} (Y : Finset ι) (p : ι → ℝ) (P Λ : ℝ) (hp : ∀ y ∈ Y, 0 < p y)
    (hY : Y.Nonempty) (hP : 0 < P) (hΛ : 0 < Λ) (h1 : ∑ y ∈ Y, p y ≤ P)
    (h2 : ∑ y ∈ Y, p y ^ 2 ≤ P ^ 2 * Λ) :
    (Y.card : ℝ) * max (Real.log Y.card) ((Real.log Y.card + Real.log (1 / Λ)) / 2) ≤
      ∑ y ∈ Y, Real.log (P / p y) := by
  set r : ℝ := (Y.card : ℝ)
  have hr : 0 < r := by simp only [r]; exact_mod_cast hY.card_pos
  have hsplit : ∑ y ∈ Y, Real.log (P / p y) = r * Real.log P - ∑ y ∈ Y, Real.log (p y) := by
    rw [← nsmul_eq_mul, ← sum_const, ← sum_sub_distrib]
    exact sum_congr rfl (fun y hy => Real.log_div hP.ne' (hp y hy).ne')
  have hS : 0 < ∑ y ∈ Y, p y := sum_pos hp hY
  -- the first bound
  have hA : r * Real.log r ≤ ∑ y ∈ Y, Real.log (P / p y) := by
    have j1 := sum_log_le Y p hp hY
    have j2 : Real.log ((∑ y ∈ Y, p y) / r) ≤ Real.log (P / r) :=
      Real.log_le_log (div_pos hS hr) (div_le_div_of_nonneg_right h1 hr.le)
    rw [hsplit, Real.log_div hP.ne' hr.ne'] at *
    nlinarith
  -- the second bound
  have hB : r * ((Real.log r + Real.log (1 / Λ)) / 2) ≤ ∑ y ∈ Y, Real.log (P / p y) := by
    have hp2 : ∀ y ∈ Y, 0 < p y ^ 2 := fun y hy => pow_pos (hp y hy) 2
    have j1 := sum_log_le Y (fun y => p y ^ 2) hp2 hY
    have hS2 : 0 < ∑ y ∈ Y, p y ^ 2 := sum_pos hp2 hY
    have j2 : Real.log ((∑ y ∈ Y, p y ^ 2) / r) ≤ Real.log (P ^ 2 * Λ / r) :=
      Real.log_le_log (div_pos hS2 hr) (div_le_div_of_nonneg_right h2 hr.le)
    have e1 : ∑ y ∈ Y, Real.log (p y ^ 2) = 2 * ∑ y ∈ Y, Real.log (p y) := by
      rw [mul_sum]; exact sum_congr rfl (fun y _ => by rw [Real.log_pow]; norm_num)
    have e2 : Real.log (P ^ 2 * Λ / r) = 2 * Real.log P + Real.log Λ - Real.log r := by
      rw [Real.log_div (by positivity) hr.ne', Real.log_mul (by positivity) hΛ.ne', Real.log_pow]
      norm_num
    have e3 : Real.log (1 / Λ) = - Real.log Λ := by rw [one_div, Real.log_inv]
    rw [e1] at j1
    rw [e2] at j2
    rw [hsplit, e3]
    nlinarith
  rw [mul_max_of_nonneg _ _ hr.le]
  exact max_le hA hB

lemma two_max_half (x y : ℝ) : 2 * max x ((x + y) / 2) = x + max x y := by
  rcases le_total x y with h | h
  · rw [max_eq_right (by linarith : x ≤ (x + y) / 2), max_eq_right h]; ring
  · rw [max_eq_left (by linarith : (x + y) / 2 ≤ x), max_eq_left h]; ring

/-- **Lemma 2 of l2dim §2.** Levels `0 = L 0 ≤ L 1 ≤ ⋯ ≤ L n = m`; `f` a probability on
`ZMod (a^m)` satisfying exact localisation at these levels with constants `Λ_i`
(`Σ_{children} M(y)² ≤ M(x)²·Λ_i`); `A` uniform with `r_i` children at the step `i`;
`f ∈ (α/2, α]` on `A`; `Σ_A f² ≥ θ·Λ_m`. Then
`Σ_i max(log r_i, log(1/Λ_i)) ≤ log(1/Λ_m) + log(4/θ)`. -/
theorem jensen_tree {m n : ℕ} (L : ℕ → ℕ) (hle : ∀ i, L i ≤ m) (hmono : ∀ i, L i ≤ L (i + 1))
    (hL0 : L 0 = 0) (hLn : L n = m) (f : ZMod (a ^ m) → ℝ) (hf0 : ∀ z, 0 ≤ f z)
    (hf1 : ∑ z, f z = 1) (Λ : ℕ → ℝ) (hΛ : ∀ i, 0 < Λ i)
    (hloc : ∀ i < n, ∀ x : ZMod (a ^ L i),
      ∑ y ∈ univ.filter (fun y => red a (hmono i) y = x), M a (hle (i + 1)) f y ^ 2 ≤
        M a (hle i) f x ^ 2 * Λ i)
    (A : Finset (ZMod (a ^ m))) (r : ℕ → ℕ)
    (hunif : ∀ i < n, ∀ x ∈ nodes a (hle i) A,
      (children a (hmono i) (hle (i + 1)) A x).card = r i)
    {α θ Λm : ℝ} (hθ : 0 < θ) (hΛm : 0 < Λm)
    (hα : ∀ u ∈ A, α / 2 < f u ∧ f u ≤ α) (hnorm : θ * Λm ≤ ∑ u ∈ A, f u ^ 2) :
    ∑ i ∈ range n, max (Real.log (r i)) (Real.log (1 / Λ i)) ≤
      Real.log (1 / Λm) + Real.log (4 / θ) := by
  classical
  have hAne : A.Nonempty := by
    rw [nonempty_iff_ne_empty]; intro hA; rw [hA, sum_empty] at hnorm
    nlinarith [mul_pos hθ hΛm]
  obtain ⟨u0, hu0⟩ := hAne
  have hαpos : 0 < α := by have := hα u0 hu0; linarith
  have hfpos : ∀ u ∈ A, 0 < f u := fun u hu => by have := hα u hu; linarith
  have hMpos : ∀ {l : ℕ} (h : l ≤ m), ∀ x ∈ nodes a h A, 0 < M a h f x := by
    intro l h x hx
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hx
    exact lt_of_lt_of_le (hfpos u hu) (f_le_M a h hf0 u)
  have hch_ne : ∀ i, ∀ x ∈ nodes a (hle i) A,
      (children a (hmono i) (hle (i + 1)) A x).Nonempty := by
    intro i x hx
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hx
    exact ⟨red a (hle (i + 1)) u, mem_filter.mpr ⟨mem_image_of_mem _ hu, red_red a _ _ u⟩⟩
  have hNne : ∀ i, (nodes a (hle i) A).Nonempty := fun i => ⟨_, mem_image_of_mem _ hu0⟩
  have hr1 : ∀ i < n, 1 ≤ r i := by
    intro i hi
    obtain ⟨x, hx⟩ := hNne i
    rw [← hunif i hi x hx]; exact (hch_ne i x hx).card_pos
  -- the number of nodes
  have hcard : ∀ i ≤ n, ((nodes a (hle i) A).card : ℝ) = ∏ t ∈ range i, (r t : ℝ) := by
    intro i
    induction i with
    | zero =>
      intro _
      have h1 := card_le_univ (nodes a (hle 0) A)
      rw [ZMod.card] at h1
      have h1' : (nodes a (hle 0) A).card ≤ 1 := le_of_le_of_eq h1 (by rw [hL0, pow_zero])
      have h2 := (hNne 0).card_pos
      have : (nodes a (hle 0) A).card = 1 := by omega
      rw [this]; simp
    | succ i ih =>
      intro hi
      have hi' : i < n := hi
      rw [card_nodes_eq_sum a (hmono i) (hle (i + 1)) A, prod_range_succ, ← ih hi'.le]
      rw [sum_congr rfl (fun x hx => hunif i hi' x hx), sum_const, smul_eq_mul]
      push_cast; ring
  -- the potential `S_i = Σ_{x ∈ N_i} log(1/M x)`
  set c : ℕ → ℝ := fun t => max (Real.log (r t)) ((Real.log (r t) + Real.log (1 / Λ t)) / 2)
  have hS : ∀ i ≤ n, (∏ t ∈ range i, (r t : ℝ)) * ∑ t ∈ range i, c t ≤
      ∑ x ∈ nodes a (hle i) A, Real.log (1 / M a (hle i) f x) := by
    intro i
    induction i with
    | zero =>
      intro _
      simp only [range_zero, prod_empty, sum_empty, mul_zero]
      refine le_of_eq (sum_eq_zero (fun x _ => ?_)).symm
      rw [M_bottom a (hle 0) hL0 f x, hf1]; simp
    | succ i ih =>
      intro hi
      have hi' : i < n := hi
      have hfib : ∑ y ∈ nodes a (hle (i + 1)) A, Real.log (1 / M a (hle (i + 1)) f y) =
          ∑ x ∈ nodes a (hle i) A, ∑ y ∈ children a (hmono i) (hle (i + 1)) A x,
            Real.log (1 / M a (hle (i + 1)) f y) := by
        rw [← sum_fiberwise_of_maps_to (g := red a (hmono i)) (t := nodes a (hle i) A)]
        · rfl
        · intro y hy
          obtain ⟨u, hu, rfl⟩ := mem_image.mp hy
          exact mem_image.mpr ⟨u, hu, (red_red a _ _ u).symm⟩
      have hnode : ∀ x ∈ nodes a (hle i) A,
          (r i : ℝ) * Real.log (1 / M a (hle i) f x) + (r i : ℝ) * c i ≤
            ∑ y ∈ children a (hmono i) (hle (i + 1)) A x,
              Real.log (1 / M a (hle (i + 1)) f y) := by
        intro x hx
        set Y := children a (hmono i) (hle (i + 1)) A x
        have hYc : (Y.card : ℝ) = r i := by rw [hunif i hi' x hx]
        have hPx := hMpos (hle i) x hx
        have hpy : ∀ y ∈ Y, 0 < M a (hle (i + 1)) f y :=
          fun y hy => hMpos (hle (i + 1)) y (mem_filter.mp hy).1
        have hsubY : Y ⊆ univ.filter (fun y => red a (hmono i) y = x) :=
          fun y hy => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hy).2⟩
        have h1 : ∑ y ∈ Y, M a (hle (i + 1)) f y ≤ M a (hle i) f x := by
          refine (sum_le_sum_of_subset_of_nonneg hsubY
            (fun y _ _ => M_nonneg a _ hf0 y)).trans (le_of_eq ?_)
          exact M_children a (hmono i) (hle (i + 1)) f x
        have h2 : ∑ y ∈ Y, M a (hle (i + 1)) f y ^ 2 ≤ M a (hle i) f x ^ 2 * Λ i :=
          (sum_le_sum_of_subset_of_nonneg hsubY (fun y _ _ => sq_nonneg _)).trans (hloc i hi' x)
        have hj := node_jensen Y (M a (hle (i + 1)) f) (M a (hle i) f x) (Λ i) hpy
          (hch_ne i x hx) hPx (hΛ i) h1 h2
        rw [hYc] at hj
        have hsplit : ∑ y ∈ Y, Real.log (1 / M a (hle (i + 1)) f y) =
            (r i : ℝ) * Real.log (1 / M a (hle i) f x) +
              ∑ y ∈ Y, Real.log (M a (hle i) f x / M a (hle (i + 1)) f y) := by
          rw [← hYc, ← nsmul_eq_mul, ← sum_const, ← sum_add_distrib]
          refine sum_congr rfl (fun y hy => ?_)
          rw [← Real.log_mul (by positivity) (div_pos hPx (hpy y hy)).ne']
          congr 1; field_simp
        rw [hsplit]
        have : (r i : ℝ) * c i ≤ ∑ y ∈ Y, Real.log (M a (hle i) f x / M a (hle (i + 1)) f y) := hj
        linarith
      rw [hfib]
      have hsum := sum_le_sum hnode
      rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, hcard i hi'.le] at hsum
      have ih' := ih hi'.le
      have hr0 : (0 : ℝ) ≤ r i := Nat.cast_nonneg _
      rw [prod_range_succ, sum_range_succ]
      nlinarith [mul_le_mul_of_nonneg_left ih' hr0]
  -- the top level
  have hPn : (0 : ℝ) < ∏ t ∈ range n, (r t : ℝ) :=
    prod_pos (fun t ht => by have := hr1 t (mem_range.mp ht); exact_mod_cast this)
  have htop : ∑ x ∈ nodes a (hle n) A, Real.log (1 / M a (hle n) f x) ≤
      (nodes a (hle n) A).card * Real.log (2 / α) := by
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum (fun x hx => ?_)
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hx
    rw [M_top a (hle n) hLn f u]
    have := hα u hu
    refine Real.log_le_log (by have := hfpos u hu; positivity) ?_
    rw [div_le_div_iff₀ (hfpos u hu) hαpos]; linarith
  have hC : ∑ t ∈ range n, c t ≤ Real.log (2 / α) := by
    have h1 := (hS n le_rfl).trans htop
    rw [hcard n le_rfl] at h1
    exact le_of_mul_le_mul_left h1 hPn
  -- the norm hypothesis
  have hAcard : ((A.card : ℕ) : ℝ) = ∏ t ∈ range n, (r t : ℝ) := by
    rw [← hcard n le_rfl, card_nodes_self a (hle n) hLn A]
  have hnorm' : θ * Λm ≤ (∏ t ∈ range n, (r t : ℝ)) * α ^ 2 := by
    refine hnorm.trans ?_
    rw [← hAcard, ← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum (fun u hu => ?_)
    have := hα u hu; have := hfpos u hu
    nlinarith
  have hlogP : Real.log (∏ t ∈ range n, (r t : ℝ)) = ∑ t ∈ range n, Real.log (r t) := by
    rw [Real.log_prod]
    intro t ht; have := hr1 t (mem_range.mp ht); exact_mod_cast (by omega : r t ≠ 0)
  have hlog1 : Real.log θ + Real.log Λm ≤ Real.log (∏ t ∈ range n, (r t : ℝ)) + 2 * Real.log α := by
    rw [← Real.log_mul hθ.ne' hΛm.ne',
      show 2 * Real.log α = Real.log (α ^ 2) by rw [Real.log_pow]; norm_num,
      ← Real.log_mul hPn.ne' (by positivity)]
    exact Real.log_le_log (mul_pos hθ hΛm) hnorm'
  have h2c : 2 * ∑ t ∈ range n, c t =
      ∑ t ∈ range n, Real.log (r t) + ∑ t ∈ range n, max (Real.log (r t)) (Real.log (1 / Λ t)) := by
    rw [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl (fun t _ => two_max_half _ _)
  have e1 : Real.log (2 / α) = Real.log 2 - Real.log α := Real.log_div (by norm_num) hαpos.ne'
  have e2 : Real.log (1 / Λm) = - Real.log Λm := by rw [one_div, Real.log_inv]
  have e3 : Real.log (4 / θ) = 2 * Real.log 2 - Real.log θ := by
    rw [Real.log_div (by norm_num) hθ.ne', show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  rw [e2, e3]
  rw [hlogP] at hlog1
  linarith

end Jensen

end CollatzConjecture.Ledger.AdicL2Trees
