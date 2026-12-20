import Collatz.Community.Ledger.AffineHelperChain

/-! # Two-sided binary matching: the abstract payment interface

A caller `B` is paid when a chain of shortcut-orbit meetings runs from `B` to `9B − 1` through
helpers `D`, each entered on one arm (`D` or `9D − 1`) and left on the other. This is the
mechanism behind `AffineHelperChain.Chain.pay`, stated without affine forms or a decidable
certificate: the hypotheses are bare meetings `∃ i j, T^[i] x = T^[j] y` with `T = shortcutStep`.

* `Meet.iff`: a meeting transports every shortcut-invariant `P`.
* `path_iff`: a path transports `P` once `P D ↔ P (9D − 1)` holds at every helper.
* `pay`: the caller's comparison from `TriplingAgreementBelowWith W P B`, given helpers
  `0 < D`, `D % 9 = 1`, `W D < W B`, at any rank `W`.
* `two_sided`: the two-helper case `B ~ D₀ | 9D₀ − 1 ~ D₁ | 9D₁ − 1 ~ 9B − 1`.
* `Tree.cover` / `leaves_paid`: a finite dyadic splitting of a parameter class `r + 2^k m`
  covers it, so a path at every leaf pays every caller of the root class.
* `filter`: callers with a cheap path (`Matched W`) can be removed from any callback criterion
  at the same rank, with every other source restriction retained verbatim.

No helper family is exhibited here and no callback is discharged. Dry run: check ec8fe68c.
-/

namespace CollatzConjecture.Row314TwoSidedMatching

/-- Two numbers meet when their shortcut orbits share a value. -/
def Meet (x y : ℕ) : Prop := ∃ i j : ℕ, shortcutStep^[i] x = shortcutStep^[j] y

theorem iter_iff {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    ∀ (i x : ℕ), P x ↔ P (shortcutStep^[i] x)
  | 0, _ => Iff.rfl
  | i + 1, x => (inv x).trans (iter_iff inv i (shortcutStep x))

theorem Meet.iff {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {x y : ℕ}
    (m : Meet x y) : P x ↔ P y := by
  obtain ⟨i, j, e⟩ := m
  calc P x ↔ P (shortcutStep^[i] x) := iter_iff inv i x
    _ ↔ P (shortcutStep^[j] y) := by rw [e]
    _ ↔ P y := (iter_iff inv j y).symm

theorem Meet.refl (x : ℕ) : Meet x x := ⟨0, 0, rfl⟩

theorem Meet.symm {x y : ℕ} (m : Meet x y) : Meet y x := by
  obtain ⟨i, j, e⟩ := m
  exact ⟨j, i, e.symm⟩

/-- A number meets each of its own iterates. -/
theorem Meet.iterate (x i : ℕ) : Meet x (shortcutStep^[i] x) := ⟨i, 0, rfl⟩

/-- The two arms of a helper `D`: `D` (lower, `false`) and `9D − 1` (upper, `true`). -/
def arm (D : ℕ) : Bool → ℕ
  | false => D
  | true => 9 * D - 1

/-- A helper and the arm the path enters it on; it leaves on the other arm. -/
structure Helper where
  value : ℕ
  up : Bool

def Helper.entry (h : Helper) : ℕ := arm h.value h.up

def Helper.exit (h : Helper) : ℕ := arm h.value (!h.up)

/-- `Path x hs y`: `x` meets the entry of the first helper, each exit meets the next entry,
and the last exit meets `y` (with no helpers: `x` meets `y`). -/
def Path : ℕ → List Helper → ℕ → Prop
  | x, [], y => Meet x y
  | x, h :: hs, y => Meet x h.entry ∧ Path h.exit hs y

theorem Helper.iff {P : ℕ → Prop} (h : Helper) (q : P h.value ↔ P (9 * h.value - 1)) :
    P h.entry ↔ P h.exit := by
  obtain ⟨v, u⟩ := h
  cases u
  · exact q
  · exact q.symm

/-- **A path transports `P`** once every helper's comparison holds. -/
theorem path_iff {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    ∀ (hs : List Helper) (x y : ℕ), (∀ h ∈ hs, P h.value ↔ P (9 * h.value - 1)) →
      Path x hs y → (P x ↔ P y) := by
  intro hs
  induction hs with
  | nil =>
    intro x y _ p
    exact Meet.iff inv p
  | cons h hs ih =>
    intro x y q p
    simp only [Path] at p
    obtain ⟨m, rest⟩ := p
    exact (Meet.iff inv m).trans ((Helper.iff h (q h (by simp))).trans
      (ih _ _ (fun g hg => q g (by simp [hg])) rest))

/-- **Paying the caller from cheaper helpers** at any rank `W`. -/
theorem pay {W : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {B : ℕ} {hs : List Helper} (path : Path B hs (9 * B - 1))
    (helpers : ∀ h ∈ hs, 0 < h.value ∧ h.value % 9 = 1 ∧ W h.value < W B)
    (below : TriplingAgreementBelowWith W P B) : P B ↔ P (9 * B - 1) :=
  path_iff inv hs B (9 * B - 1)
    (fun h hm => let ⟨p, m, w⟩ := helpers h hm; below _ p m w) path

/-- **Two-sided binary matching.** `B` meets `D₀`, `9D₀ − 1` meets `D₁`, and `9D₁ − 1` meets
`9B − 1`; both helpers are `≡ 1 (mod 9)`, positive and cheaper than `B` at `W`. -/
theorem two_sided {W : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {B D₀ D₁ : ℕ} (m₀ : Meet B D₀) (m₁ : Meet (9 * D₀ - 1) D₁)
    (m₂ : Meet (9 * D₁ - 1) (9 * B - 1))
    (h₀ : 0 < D₀ ∧ D₀ % 9 = 1 ∧ W D₀ < W B) (h₁ : 0 < D₁ ∧ D₁ % 9 = 1 ∧ W D₁ < W B)
    (below : TriplingAgreementBelowWith W P B) : P B ↔ P (9 * B - 1) := by
  have path : Path B [⟨D₀, false⟩, ⟨D₁, false⟩] (9 * B - 1) := by
    show Meet B D₀ ∧ Meet (9 * D₀ - 1) D₁ ∧ Meet (9 * D₁ - 1) (9 * B - 1)
    exact ⟨m₀, m₁, m₂⟩
  refine pay inv path ?_ below
  intro h hm
  simp at hm
  rcases hm with rfl | rfl
  · exact h₀
  · exact h₁

/-- A caller with a path through positive, unit, `W`-cheaper helpers. -/
def Matched (W : ℕ → ℕ) (b : ℕ) : Prop :=
  ∃ hs : List Helper, Path b hs (9 * b - 1) ∧
    ∀ h ∈ hs, 0 < h.value ∧ h.value % 9 = 1 ∧ W h.value < W b

theorem Matched.pay {W : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {b : ℕ} (mt : Matched W b) (below : TriplingAgreementBelowWith W P b) :
    P b ↔ P (9 * b - 1) := by
  obtain ⟨hs, path, helpers⟩ := mt
  exact Row314TwoSidedMatching.pay inv path helpers below

/-- **Removing matched callers from a callback criterion.** Any source restriction `ask` and any
parent map are retained verbatim; only callers with a `W`-cheap path are dropped. -/
theorem filter {W : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (ask : ℕ → Prop) (parent : ℕ → ℕ) :
    (∀ h, ask h → TriplingAgreementBelowWith W P (parent h) →
      (P (parent h) ↔ P (9 * parent h - 1))) ↔
    (∀ h, ask h → ¬Matched W (parent h) → TriplingAgreementBelowWith W P (parent h) →
      (P (parent h) ↔ P (9 * parent h - 1))) := by
  constructor
  · exact fun full h a _ => full h a
  intro rest h a
  by_cases mt : Matched W (parent h)
  · exact mt.pay inv
  · exact rest h a mt

/-! ## Dyadic leaves -/

/-- A finite binary splitting of a parameter class: a node splits `r + 2^k m` into
`r + 2^(k+1) m` (even `m`) and `(r + 2^k) + 2^(k+1) m` (odd `m`). -/
inductive Tree where
  | leaf : Tree
  | node (lo hi : Tree) : Tree

/-- The leaf classes `(residue, exponent)` of `t` rooted at `r + 2^k m`. -/
def Tree.leaves : Tree → ℕ → ℕ → List (ℕ × ℕ)
  | .leaf, r, k => [(r, k)]
  | .node lo hi, r, k => lo.leaves r (k + 1) ++ hi.leaves (r + 2 ^ k) (k + 1)

/-- **The leaves cover the root class.** -/
theorem Tree.cover : ∀ (t : Tree) (r k m : ℕ),
    ∃ l ∈ t.leaves r k, ∃ m', r + 2 ^ k * m = l.1 + 2 ^ l.2 * m' := by
  intro t
  induction t with
  | leaf =>
    intro r k m
    exact ⟨(r, k), by simp [Tree.leaves], m, rfl⟩
  | node lo hi ihlo ihhi =>
    intro r k m
    obtain ⟨m', rfl | rfl⟩ := Nat.even_or_odd' m
    · obtain ⟨l, hl, m'', e⟩ := ihlo r (k + 1) m'
      refine ⟨l, ?_, m'', ?_⟩
      · show l ∈ lo.leaves r (k + 1) ++ hi.leaves (r + 2 ^ k) (k + 1)
        exact List.mem_append.2 (Or.inl hl)
      · rw [← e, pow_succ]; ring
    · obtain ⟨l, hl, m'', e⟩ := ihhi (r + 2 ^ k) (k + 1) m'
      refine ⟨l, ?_, m'', ?_⟩
      · show l ∈ lo.leaves r (k + 1) ++ hi.leaves (r + 2 ^ k) (k + 1)
        exact List.mem_append.2 (Or.inr hl)
      · rw [← e, pow_succ]; ring

/-- **Dyadic leaves pay the root.** For a caller family `B` indexed by a parameter, a path with
`W`-cheap helpers at every caller of every leaf class pays every caller of the root class. -/
theorem leaves_paid {W : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (B : ℕ → ℕ) (t : Tree) (r k : ℕ)
    (leaf : ∀ l ∈ t.leaves r k, ∀ m, Matched W (B (l.1 + 2 ^ l.2 * m)))
    (m : ℕ) (below : TriplingAgreementBelowWith W P (B (r + 2 ^ k * m))) :
    P (B (r + 2 ^ k * m)) ↔ P (9 * B (r + 2 ^ k * m) - 1) := by
  obtain ⟨l, hl, m', e⟩ := t.cover r k m
  rw [e] at below ⊢
  exact (leaf l hl m').pay inv below

#print axioms path_iff
#print axioms pay
#print axioms two_sided
#print axioms filter
#print axioms Tree.cover
#print axioms leaves_paid

end CollatzConjecture.Row314TwoSidedMatching
