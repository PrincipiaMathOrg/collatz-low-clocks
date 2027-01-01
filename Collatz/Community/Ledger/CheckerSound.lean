import Collatz.Community.Ledger.CheckerCore
import Mathlib.Tactic

/-!
# Checker soundness: one induction per checker shape

Soundness of the three generic checkers of `Collatz.Community.Ledger.CheckerCore`.

* `SplitTree.sound`: a class property that holds at accepted leaves and passes from the
  subclasses of a split to the class holds at the root (`SplitTree.sound_dep` when the
  conclusion mentions the tree). `SplitTree.sound_affine` and
  `SplitTree.sound_dyadic` are the two instances every cover tree in the ledger uses, with
  conclusion `∀ k, P (a + s * k)` and `∀ k, P (r + 2 ^ h * k)`.
* `OnProg.two`, `OnProg.three`, `OnDyadic.two`: the split step itself, re-proved in the ledger
  as `splitTwo`, `splitThree`, `fork`, `halves`, `thirds`.
* `allFrom_iff`, `allFrom_add`, `allIdx_getElem?`, `allIdx_append`, `RangeFacts.get`,
  `all_of_forall_getElem!`: the glue that turns per-chunk `decide` proofs into a statement about
  the whole table, re-proved as `scan_sound`, `scan_append`, `check_get`, `append_get`,
  `range_at`, `from_entries`.
* `chainCheck_sound`: an accepted chain relates its start to the target, for any transitive
  relation; `chainCheck_label` is the case of a label that agrees along the chain.

To use one of these for an existing checker, prove that the checker *is* the generic one
(an induction closed by `rfl`), then apply the theorem.
-/

namespace CollatzConjecture.Checker

/-! ## Cover trees -/

theorem SplitTree.check_two {ι L : Type} {S : Splitter ι} {leaf : L → ι → Bool}
    {l r : SplitTree L} {i : ι} (hl : l.check S leaf (S.two i).1 = true)
    (hr : r.check S leaf (S.two i).2 = true) : (SplitTree.two l r).check S leaf i = true := by
  simp only [SplitTree.check, Bool.and_eq_true]
  exact ⟨hl, hr⟩

theorem SplitTree.check_three {ι L : Type} {S : Splitter ι} {leaf : L → ι → Bool}
    {l m r : SplitTree L} {i : ι} (hl : l.check S leaf (S.three i).1 = true)
    (hm : m.check S leaf (S.three i).2.1 = true) (hr : r.check S leaf (S.three i).2.2 = true) :
    (SplitTree.three l m r).check S leaf i = true := by
  simp only [SplitTree.check, Bool.and_eq_true]
  exact ⟨⟨hl, hm⟩, hr⟩

/-- The one soundness induction for cover trees, with a conclusion that may mention the tree
(a list of requests read off the leaves, the cylinders of a trie, …). -/
theorem SplitTree.sound_dep {ι L : Type} {S : Splitter ι} {leaf : L → ι → Bool}
    {C : SplitTree L → ι → Prop}
    (hleaf : ∀ x i, leaf x i = true → C (.leaf x) i)
    (h2 : ∀ l r i, C l (S.two i).1 → C r (S.two i).2 → C (.two l r) i)
    (h3 : ∀ l m r i, C l (S.three i).1 → C m (S.three i).2.1 → C r (S.three i).2.2 →
      C (.three l m r) i)
    (t : SplitTree L) (i : ι) (ok : t.check S leaf i = true) : C t i := by
  induction t generalizing i with
  | leaf x => exact hleaf x i ok
  | two l r ihl ihr =>
    simp only [SplitTree.check, Bool.and_eq_true] at ok
    exact h2 l r i (ihl _ ok.1) (ihr _ ok.2)
  | three l m r ihl ihm ihr =>
    simp only [SplitTree.check, Bool.and_eq_true] at ok
    exact h3 l m r i (ihl _ ok.1.1) (ihm _ ok.1.2) (ihr _ ok.2)

/-- The soundness induction for a class property: it holds at accepted leaves and passes from
the subclasses of a split to the class, so it holds at the root. -/
theorem SplitTree.sound {ι L : Type} {S : Splitter ι} {leaf : L → ι → Bool} {C : ι → Prop}
    (hleaf : ∀ x i, leaf x i = true → C i)
    (h2 : ∀ i, C (S.two i).1 → C (S.two i).2 → C i)
    (h3 : ∀ i, C (S.three i).1 → C (S.three i).2.1 → C (S.three i).2.2 → C i)
    (t : SplitTree L) (i : ι) (ok : t.check S leaf i = true) : C i :=
  SplitTree.sound_dep (C := fun _ => C) hleaf (fun _ _ => h2) (fun _ _ _ => h3) t i ok

/-- `P` holds on the whole progression `a + s * k`. -/
def OnProg (P : ℕ → Prop) (p : ℕ × ℕ) : Prop :=
  ∀ k, P (p.1 + p.2 * k)

/-- `P` holds on the whole progression `r + 2 ^ h * k`. -/
def OnDyadic (P : ℕ → Prop) (p : ℕ × ℕ) : Prop :=
  ∀ k, P (p.1 + 2 ^ p.2 * k)

/-- A progression is covered by its two halves. -/
theorem OnProg.two {P : ℕ → Prop} {a s : ℕ} (h0 : OnProg P (a, 2 * s))
    (h1 : OnProg P (a + s, 2 * s)) : OnProg P (a, s) := by
  intro k
  show P (a + s * k)
  rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
  · have h : P (a + 2 * s * j) := h0 j
    rwa [show a + 2 * s * j = a + s * (2 * j) by ring] at h
  · have h : P (a + s + 2 * s * j) := h1 j
    rwa [show a + s + 2 * s * j = a + s * (2 * j + 1) by ring] at h

/-- A progression is covered by its three thirds. -/
theorem OnProg.three {P : ℕ → Prop} {a s : ℕ} (h0 : OnProg P (a, 3 * s))
    (h1 : OnProg P (a + s, 3 * s)) (h2 : OnProg P (a + 2 * s, 3 * s)) : OnProg P (a, s) := by
  intro k
  show P (a + s * k)
  obtain ⟨j, hj⟩ : ∃ j, k = 3 * j ∨ k = 3 * j + 1 ∨ k = 3 * j + 2 := ⟨k / 3, by omega⟩
  rcases hj with rfl | rfl | rfl
  · have h : P (a + 3 * s * j) := h0 j
    rwa [show a + 3 * s * j = a + s * (3 * j) by ring] at h
  · have h : P (a + s + 3 * s * j) := h1 j
    rwa [show a + s + 3 * s * j = a + s * (3 * j + 1) by ring] at h
  · have h : P (a + 2 * s + 3 * s * j) := h2 j
    rwa [show a + 2 * s + 3 * s * j = a + s * (3 * j + 2) by ring] at h

/-- A dyadic class is covered by its two halves. -/
theorem OnDyadic.two {P : ℕ → Prop} {r h : ℕ} (h0 : OnDyadic P (r, h + 1))
    (h1 : OnDyadic P (r + 2 ^ h, h + 1)) : OnDyadic P (r, h) := by
  intro k
  show P (r + 2 ^ h * k)
  rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
  · have e : P (r + 2 ^ (h + 1) * j) := h0 j
    rwa [show r + 2 ^ (h + 1) * j = r + 2 ^ h * (2 * j) by ring] at e
  · have e : P (r + 2 ^ h + 2 ^ (h + 1) * j) := h1 j
    rwa [show r + 2 ^ h + 2 ^ (h + 1) * j = r + 2 ^ h * (2 * j + 1) by ring] at e

/-- Soundness of a cover tree over progressions `a + s * k`: if every accepted leaf proves
`P` on its class, the tree proves `P` on the root class. -/
theorem SplitTree.sound_affine {L : Type} {leaf : L → ℕ × ℕ → Bool} {P : ℕ → Prop}
    (hleaf : ∀ x a s, leaf x (a, s) = true → ∀ k, P (a + s * k))
    (t : SplitTree L) (a s : ℕ) (ok : t.check Splitter.affine leaf (a, s) = true) (k : ℕ) :
    P (a + s * k) := by
  have key : OnProg P (a, s) := by
    refine SplitTree.sound (C := OnProg P) ?_ ?_ ?_ t (a, s) ok
    · intro x i h
      exact hleaf x i.1 i.2 h
    · intro i h0 h1
      exact OnProg.two (a := i.1) (s := i.2) h0 h1
    · intro i h0 h1 h2
      exact OnProg.three (a := i.1) (s := i.2) h0 h1 h2
  exact key k

/-- Soundness of a cover tree over dyadic classes `r + 2 ^ h * k`. -/
theorem SplitTree.sound_dyadic {L : Type} {leaf : L → ℕ × ℕ → Bool} {P : ℕ → Prop}
    (hleaf : ∀ x r h, leaf x (r, h) = true → ∀ k, P (r + 2 ^ h * k))
    (t : SplitTree L) (r h : ℕ) (ok : t.check Splitter.dyadic leaf (r, h) = true) (k : ℕ) :
    P (r + 2 ^ h * k) := by
  have key : OnDyadic P (r, h) := by
    refine SplitTree.sound (C := OnDyadic P) ?_ ?_ ?_ t (r, h) ok
    · intro x i e
      exact hleaf x i.1 i.2 e
    · intro i h0 h1
      exact OnDyadic.two (r := i.1) (h := i.2) h0 h1
    · intro i h0 _ _
      exact h0
  exact key k

/-! ## Scans -/

theorem allFrom_iff {p : ℕ → Bool} {lo n : ℕ} :
    allFrom p lo n = true ↔ ∀ i < n, p (lo + i) = true := by
  induction n generalizing lo with
  | zero => simp [allFrom]
  | succ n ih =>
    simp only [allFrom, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h0, h⟩ i hi
      rcases i with _ | i
      · simpa using h0
      · have e := h i (by omega)
        rwa [show lo + 1 + i = lo + (i + 1) by omega] at e
    · intro h
      refine ⟨by simpa using h 0 (by omega), fun i hi => ?_⟩
      have e := h (i + 1) (by omega)
      rwa [show lo + (i + 1) = lo + 1 + i by omega] at e

theorem allFrom_add (p : ℕ → Bool) (lo m n : ℕ) :
    allFrom p lo (m + n) = (allFrom p lo m && allFrom p (lo + m) n) := by
  induction m generalizing lo with
  | zero => simp [allFrom]
  | succ m ih =>
    rw [show m + 1 + n = m + n + 1 by omega, show lo + (m + 1) = lo + 1 + m by omega]
    simp only [allFrom, ih, Bool.and_assoc]

theorem allFrom_eq_all_range' (p : ℕ → Bool) (lo n : ℕ) :
    allFrom p lo n = (List.range' lo n).all p := by
  induction n generalizing lo with
  | zero => rfl
  | succ n ih => simp [allFrom, ih, List.range'_succ]

theorem allIdx_getElem? {α : Type} {p : ℕ → α → Bool} {i : ℕ} {xs : List α}
    (h : allIdx p i xs = true) (k : ℕ) (x : α) (hx : xs[k]? = some x) : p (i + k) x = true := by
  induction xs generalizing i k with
  | nil => simp at hx
  | cons y ys ih =>
    simp only [allIdx, Bool.and_eq_true] at h
    rcases k with _ | k
    · simp only [List.getElem?_cons_zero, Option.some.injEq] at hx
      subst hx
      simpa using h.1
    · have e := ih h.2 k (by simpa using hx)
      rwa [show i + 1 + k = i + (k + 1) by omega] at e

theorem allIdx_append {α : Type} (p : ℕ → α → Bool) (i : ℕ) (xs ys : List α) :
    allIdx p i (xs ++ ys) = (allIdx p i xs && allIdx p (i + xs.length) ys) := by
  induction xs generalizing i with
  | nil => simp [allIdx]
  | cons x xs ih =>
    rw [List.length_cons, show i + (xs.length + 1) = i + 1 + xs.length by omega]
    simp only [List.cons_append, allIdx, ih, Bool.and_assoc]

theorem RangeFacts.get {f : ℕ → Bool} {base n : ℕ} (h : RangeFacts f base n) (i : ℕ)
    (hi : i < n) : f (base + i) = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with lt | rfl
    · exact ih h.2 lt
    · exact h.1

theorem RangeFacts.allFrom {f : ℕ → Bool} {base n : ℕ} (h : RangeFacts f base n) :
    allFrom f base n = true :=
  allFrom_iff.mpr h.get

/-- A list passes `all` once each of its entries, addressed by position, passes. This is the
assembly step for a table whose chunks are evaluated one theorem at a time. -/
theorem all_of_forall_getElem! {α : Type} [Inhabited α] {l : List α} {p : α → Bool}
    (h : ∀ i < l.length, p l[i]! = true) : l.all p = true := by
  apply List.all_eq_true.mpr
  intro x mem
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp mem
  have e := h j hj
  rwa [getElem!_pos l j hj] at e

/-- A concatenation of decoded chunks passes once every chunk does. -/
theorem all_flatMap_of_forall {α β : Type} {cs : List α} {dec : α → List β} {p : β → Bool}
    (h : ∀ c ∈ cs, (dec c).all p = true) : (cs.flatMap dec).all p = true := by
  apply List.all_eq_true.mpr
  intro x mem
  obtain ⟨c, hc, hx⟩ := List.mem_flatMap.mp mem
  exact List.all_eq_true.mp (h c hc) x hx

/-! ## Chains -/

/-- An accepted chain relates its start to the target, for any transitive relation that every
accepted link and the accepted closing step satisfy. -/
theorem chainCheck_sound {σ τ : Type} {link : σ → τ → Bool} {next : σ → τ → σ}
    {close : σ → Bool} {R : σ → σ → Prop} {target : σ}
    (trans : ∀ {a b c}, R a b → R b c → R a c)
    (hlink : ∀ s t, link s t = true → R s (next s t))
    (hclose : ∀ s, close s = true → R s target)
    (path : List τ) (s : σ) (ok : chainCheck link next close s path = true) : R s target := by
  induction path generalizing s with
  | nil => exact hclose s ok
  | cons t ts ih =>
    simp only [chainCheck, Bool.and_eq_true] at ok
    exact trans (hlink s t ok.1) (ih _ ok.2)

/-- The label form: if every accepted link and the closing step preserve `P ∘ value`, an
accepted chain gives `P (value start) ↔ P (value target)`. -/
theorem chainCheck_label {σ τ α : Type} {link : σ → τ → Bool} {next : σ → τ → σ}
    {close : σ → Bool} {value : σ → α} {P : α → Prop} {target : σ}
    (hlink : ∀ s t, link s t = true → (P (value s) ↔ P (value (next s t))))
    (hclose : ∀ s, close s = true → (P (value s) ↔ P (value target)))
    (path : List τ) (s : σ) (ok : chainCheck link next close s path = true) :
    P (value s) ↔ P (value target) :=
  chainCheck_sound (R := fun u v => P (value u) ↔ P (value v)) Iff.trans hlink hclose path s ok

#print axioms SplitTree.check_two
#print axioms SplitTree.check_three
#print axioms SplitTree.sound_dep
#print axioms SplitTree.sound
#print axioms OnProg.two
#print axioms OnProg.three
#print axioms OnDyadic.two
#print axioms SplitTree.sound_affine
#print axioms SplitTree.sound_dyadic
#print axioms allFrom_iff
#print axioms allFrom_add
#print axioms allFrom_eq_all_range'
#print axioms allIdx_getElem?
#print axioms allIdx_append
#print axioms RangeFacts.get
#print axioms RangeFacts.allFrom
#print axioms all_of_forall_getElem!
#print axioms all_flatMap_of_forall
#print axioms chainCheck_sound
#print axioms chainCheck_label

end CollatzConjecture.Checker
