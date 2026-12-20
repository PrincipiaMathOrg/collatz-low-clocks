set_option maxRecDepth 10000
/- Binary splitting-tree catalogue bridge for
shortcut-invariant predicates.

SubcubeBridge (n-d76d28fe0f) treats dyadic blocks,
RefinementBridge (n-f9c373f5c5) staged refinement,
PartitionBridge (n-d0e7b5773b) partitions,
ComplementBridge (n-b86ad830de) residuals, and
GeneratingBridge (n-2629e92268) weighted evaluation.
This file is the splitting-tree interface: a
catalogue is presented as a binary tree whose leaves
are residue classes, each leaf marked covered
(`full`) or uncovered (`empty`), internal nodes
splitting the class interval in two.  Standalone,
no imports.

* `leaves t` / `covered t` count leaves / covered
  leaves; `catOf t` is the induced residue catalogue
  (left subtree first), and
  `count (catOf t) (leaves t) = covered t`
  (`count_catOf`): the tree presents exactly the
  catalogue it claims.
* `covered t <= leaves t`, with equality iff every
  leaf is full (`covered_eq_leaves_iff`); a short
  tree has an empty leaf (`hasEmpty_of_covered_lt`)
  and leaves a concrete uncovered residue
  (`exists_uncovered_of_covered_lt`, Guarded-40 form
  for a 40-leaf tree).
* Uniform refinement `refine` splits every leaf in
  two: leaves and covered both double
  (`leaves_refine`, `covered_refine`), so the
  covered density is unchanged
  (`covered_refine_density`) -- refinement alone
  manufactures no coverage.  Mirroring preserves
  leaves/covered/fullness; pruning collapses
  `split full full` / `split empty empty` and
  preserves fullness and emptiness.
* `leaves t <= 2 ^ height t` (`leaves_le_pow_height`):
  a shallow tree presents few classes, so depth is
  a real cost.
* Payment assembly `q_of_tree_full`: a full tree
  (covered = leaves) with every presented residue
  class paid pays every parameter, with Guarded
  (`82 + 576 * u`, including the 40-leaf form) and
  affine Unified-style row forms.

`Paid B` is the mixed-mode payment disjunction of
MixedCatalogueBridge (arrival / equal-clock merged /
helper), and `hinv` is an explicit binder on every
theorem that needs it (no `variable (inv ...)`).

This is an assembly/interface lemma only.  It
exhibits no concrete Guarded/Unified tree, pays no
residue class, does not prove Guarded 40/40 or
Unified 40/40, discharges neither callback, and
does not prove Collatz. -/

namespace TreeBridge

/-- Shortcut Collatz step. -/
def T (n : Nat) : Nat := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- `iter k n` is the k-fold shortcut iterate. -/
def iter : Nat → Nat → Nat
  | 0, n => n
  | k + 1, n => T (iter k n)

/-- The comparison statement for a buyer index `B`. -/
def Q (P : Nat → Prop) (B : Nat) : Prop :=
  P B ↔ P (9 * B - 1)

/-- The three catalogue payment modes for one buyer `B`
(as in MixedCatalogueBridge). -/
def Paid (B : Nat) : Prop :=
  ((∃ a : Nat, iter a B = 1) ∧ (∃ b : Nat, iter b (9 * B - 1) = 1)) ∨
  (∃ k : Nat, iter k B = iter k (9 * B - 1)) ∨
  (∃ H a c b d : Nat,
    iter a B = iter c H ∧ iter b (9 * B - 1) = iter d H)

/-- Every parameter of family `f` in residue class `r` mod `M`
is paid. -/
def ClassPaid (f : Nat → Nat) (r M : Nat) : Prop :=
  ∀ u : Nat, u % M = r → Paid (f u)

theorem p_iter {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) (k n : Nat) :
    P n ↔ P (iter k n) := by
  induction k with
  | zero => exact Iff.rfl
  | succ k ih =>
    show P n ↔ P (T (iter k n))
    exact ih.trans (hinv (iter k n))

theorem q_of_paid {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) {B : Nat} (h : Paid B) :
    Q P B := by
  rcases h with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ | ⟨k, hk⟩ | ⟨H, a, c, b, d, ha, hb⟩
  · have hb' := p_iter hinv b (9 * B - 1)
    rw [hb] at hb'
    exact (p_iter hinv a B).trans (by rw [ha]; exact hb'.symm)
  · exact (p_iter hinv k B).trans
      (by rw [hk]; exact (p_iter hinv k (9 * B - 1)).symm)
  · have hb' := p_iter hinv b (9 * B - 1)
    rw [hb] at hb'
    exact (p_iter hinv a B).trans
      (by rw [ha]
          exact ((p_iter hinv c H).symm.trans
            ((p_iter hinv d H).trans hb'.symm)))

/-- `count p M` is the number of residues `r < M` with `p r`. -/
def count (p : Nat → Bool) : Nat → Nat
  | 0 => 0
  | M + 1 => count p M + (if p M then 1 else 0)

theorem count_congr_below {p q : Nat → Bool} {M : Nat}
    (h : ∀ r : Nat, r < M → p r = q r) :
    count p M = count q M := by
  induction M with
  | zero => rfl
  | succ n ih =>
    show count p n + (if p n then 1 else 0)
        = count q n + (if q n then 1 else 0)
    rw [ih (fun r hr => h r (by omega)), h n (by omega)]

/-- Counting over a concatenated interval splits. -/
theorem count_add (p : Nat → Bool) (m n : Nat) :
    count p (m + n)
      = count p m + count (fun r => p (m + r)) n := by
  induction n with
  | zero => simp [count]
  | succ k ih =>
    have h1 : m + (k + 1) = (m + k) + 1 := by omega
    rw [h1]
    show count p (m + k) + (if p (m + k) then 1 else 0)
        = count p m
          + (count (fun r => p (m + r)) k
            + (if p (m + k) then 1 else 0))
    rw [ih]; omega

theorem count_eq_of_full {p : Nat → Bool} {M : Nat}
    (hfull : ∀ r : Nat, r < M → p r = true) :
    count p M = M := by
  induction M with
  | zero => rfl
  | succ n ih =>
    show count p n + (if p n then 1 else 0) = n + 1
    rw [ih (fun r hr => hfull r (by omega)), hfull n (by omega)]
    simp

/-- A short count leaves a concrete uncovered residue. -/
theorem exists_false_of_count_lt {p : Nat → Bool} {M : Nat}
    (h : count p M < M) :
    ∃ r : Nat, r < M ∧ p r = false := by
  by_cases hc : ∃ r : Nat, r < M ∧ p r = false
  · exact hc
  · exfalso
    have hfull : ∀ r : Nat, r < M → p r = true := by
      intro r hr
      cases hp : p r with
      | true => rfl
      | false => exact absurd ⟨r, hr, hp⟩ hc
    have hcount : count p M = M := count_eq_of_full hfull
    omega

/-- A binary splitting tree presenting a catalogue:
leaves are residue classes, marked covered or not. -/
inductive CatTree where
  | empty : CatTree
  | full : CatTree
  | split : CatTree → CatTree → CatTree

open CatTree

/-- Number of leaves (presented residue classes). -/
def leaves : CatTree → Nat
  | empty => 1
  | full => 1
  | split l r => leaves l + leaves r

/-- Number of covered leaves. -/
def covered : CatTree → Nat
  | empty => 0
  | full => 1
  | split l r => covered l + covered r

/-- Tree height: leaves have height `0`. -/
def height : CatTree → Nat
  | empty => 0
  | full => 0
  | split l r => 1 + max (height l) (height r)

/-- Every leaf is covered. -/
def FullTree : CatTree → Prop
  | empty => False
  | full => True
  | split l r => FullTree l ∧ FullTree r

/-- Some leaf is uncovered. -/
def HasEmpty : CatTree → Prop
  | empty => True
  | full => False
  | split l r => HasEmpty l ∨ HasEmpty r

/-- The residue catalogue presented by a tree, left
subtree first: residue `r` is covered iff the `r`-th
leaf is full. -/
def catOf : CatTree → Nat → Bool
  | empty, _ => false
  | full, r => decide (r = 0)
  | split l r, s =>
      if s < leaves l then catOf l s
      else catOf r (s - leaves l)

theorem leaves_pos (t : CatTree) : 0 < leaves t := by
  induction t with
  | empty => decide
  | full => decide
  | split l r ihl _ => show 0 < leaves l + leaves r; omega

theorem covered_le_leaves (t : CatTree) :
    covered t ≤ leaves t := by
  induction t with
  | empty => decide
  | full => decide
  | split l r ihl ihr =>
    show covered l + covered r ≤ leaves l + leaves r
    omega

/-- The tree presents exactly the catalogue it claims:
the presented catalogue's count is the covered count. -/
theorem count_catOf (t : CatTree) :
    count (catOf t) (leaves t) = covered t := by
  induction t with
  | empty => rfl
  | full => rfl
  | split l r ihl ihr =>
    show count (catOf (split l r)) (leaves l + leaves r)
        = covered l + covered r
    rw [count_add]
    have hleft : count (catOf (split l r)) (leaves l)
        = covered l := by
      rw [← ihl]
      apply count_congr_below
      intro s hs
      show catOf (split l r) s = catOf l s
      simp [catOf, hs]
    have hright :
        count (fun s => catOf (split l r) (leaves l + s))
            (leaves r) = covered r := by
      rw [← ihr]
      apply count_congr_below
      intro s _
      show catOf (split l r) (leaves l + s) = catOf r s
      have hnot : ¬ (leaves l + s < leaves l) := by omega
      simp [catOf, hnot]
    rw [hleft, hright]

/-- Covered equals leaves iff every leaf is full. -/
theorem covered_eq_leaves_iff (t : CatTree) :
    covered t = leaves t ↔ FullTree t := by
  induction t with
  | empty => simp [covered, leaves, FullTree]
  | full => simp [covered, leaves, FullTree]
  | split l r ihl ihr =>
    constructor
    · intro h
      have hl := covered_le_leaves l
      have hr := covered_le_leaves r
      show FullTree l ∧ FullTree r
      constructor
      · exact ihl.mp (by
          show covered l = leaves l
          simp only [covered, leaves] at h
          omega)
      · exact ihr.mp (by
          show covered r = leaves r
          simp only [covered, leaves] at h
          omega)
    · intro h
      have hl : covered l = leaves l := ihl.mpr h.1
      have hr : covered r = leaves r := ihr.mpr h.2
      show covered l + covered r = leaves l + leaves r
      omega

theorem fullTree_of_covered_eq {t : CatTree}
    (h : covered t = leaves t) : FullTree t :=
  (covered_eq_leaves_iff t).mp h

/-- A full tree presents a full catalogue. -/
theorem catOf_true_of_full {t : CatTree} (h : FullTree t) :
    ∀ r : Nat, r < leaves t → catOf t r = true := by
  induction t with
  | empty => intro r _; exact absurd h (by simp [FullTree])
  | full =>
    intro r hr
    have : r = 0 := by
      have h1 : leaves full = 1 := rfl
      omega
    subst this; rfl
  | split l r ihl ihr =>
    intro s hs
    show catOf (split l r) s = true
    by_cases hlt : s < leaves l
    · simp [catOf, hlt]
      exact ihl h.1 s hlt
    · simp [catOf, hlt]
      apply ihr h.2
      have hleaves : leaves (split l r) = leaves l + leaves r := rfl
      omega

/-- An empty leaf makes the tree short. -/
theorem covered_lt_of_hasEmpty {t : CatTree}
    (h : HasEmpty t) : covered t < leaves t := by
  induction t with
  | empty => decide
  | full => exact absurd h (by simp [HasEmpty])
  | split l r ihl ihr =>
    have hl := covered_le_leaves l
    have hr := covered_le_leaves r
    show covered l + covered r < leaves l + leaves r
    rcases h with h | h
    · have := ihl h; omega
    · have := ihr h; omega

/-- A short tree has an empty leaf. -/
theorem hasEmpty_of_covered_lt {t : CatTree}
    (h : covered t < leaves t) : HasEmpty t := by
  induction t with
  | empty => trivial
  | full =>
    exfalso
    have : covered full = leaves full := rfl
    omega
  | split l r ihl ihr =>
    have hl := covered_le_leaves l
    have hr := covered_le_leaves r
    show HasEmpty l ∨ HasEmpty r
    by_cases hcl : covered l < leaves l
    · exact Or.inl (ihl hcl)
    · have hcr : covered r < leaves r := by
        simp only [covered, leaves] at h
        omega
      exact Or.inr (ihr hcr)

/-- A short tree leaves a concrete uncovered residue. -/
theorem exists_uncovered_of_covered_lt {t : CatTree}
    (h : covered t < leaves t) :
    ∃ r : Nat, r < leaves t ∧ catOf t r = false := by
  apply exists_false_of_count_lt
  rw [count_catOf]; exact h

/-- Guarded-40 form: a short 40-leaf tree leaves an
uncovered class among the 40. -/
theorem exists_uncovered_guarded40_of_covered_lt
    {t : CatTree} (h40 : leaves t = 40)
    (h : covered t < 40) :
    ∃ r : Nat, r < 40 ∧ catOf t r = false := by
  have h' : covered t < leaves t := by omega
  rcases exists_uncovered_of_covered_lt h' with ⟨r, hr, hfr⟩
  exact ⟨r, by omega, hfr⟩

/-- Uniform refinement: split every leaf in two. -/
def refine : CatTree → CatTree
  | empty => split empty empty
  | full => split full full
  | split l r => split (refine l) (refine r)

theorem leaves_refine (t : CatTree) :
    leaves (refine t) = 2 * leaves t := by
  induction t with
  | empty => rfl
  | full => rfl
  | split l r ihl ihr =>
    show leaves (refine l) + leaves (refine r)
        = 2 * (leaves l + leaves r)
    omega

theorem covered_refine (t : CatTree) :
    covered (refine t) = 2 * covered t := by
  induction t with
  | empty => rfl
  | full => rfl
  | split l r ihl ihr =>
    show covered (refine l) + covered (refine r)
        = 2 * (covered l + covered r)
    omega

/-- Refinement preserves covered density exactly:
it manufactures no coverage. -/
theorem covered_refine_density (t : CatTree) :
    covered (refine t) * leaves t
      = covered t * leaves (refine t) := by
  rw [leaves_refine, covered_refine]
  ac_rfl

theorem fullTree_refine_iff (t : CatTree) :
    FullTree (refine t) ↔ FullTree t := by
  induction t with
  | empty => simp [refine, FullTree]
  | full => simp [refine, FullTree]
  | split l r ihl ihr =>
    show (FullTree (refine l) ∧ FullTree (refine r))
        ↔ (FullTree l ∧ FullTree r)
    constructor
    · intro h; exact ⟨ihl.mp h.1, ihr.mp h.2⟩
    · intro h; exact ⟨ihl.mpr h.1, ihr.mpr h.2⟩

/-- Mirror image of a tree. -/
def mirror : CatTree → CatTree
  | empty => empty
  | full => full
  | split l r => split (mirror r) (mirror l)

theorem leaves_mirror (t : CatTree) :
    leaves (mirror t) = leaves t := by
  induction t with
  | empty => rfl
  | full => rfl
  | split l r ihl ihr =>
    show leaves (mirror r) + leaves (mirror l)
        = leaves l + leaves r
    omega

theorem covered_mirror (t : CatTree) :
    covered (mirror t) = covered t := by
  induction t with
  | empty => rfl
  | full => rfl
  | split l r ihl ihr =>
    show covered (mirror r) + covered (mirror l)
        = covered l + covered r
    omega

theorem fullTree_mirror_iff (t : CatTree) :
    FullTree (mirror t) ↔ FullTree t := by
  induction t with
  | empty => simp [mirror, FullTree]
  | full => simp [mirror, FullTree]
  | split l r ihl ihr =>
    show (FullTree (mirror r) ∧ FullTree (mirror l))
        ↔ (FullTree l ∧ FullTree r)
    constructor
    · intro h; exact ⟨ihl.mp h.2, ihr.mp h.1⟩
    · intro h; exact ⟨ihr.mpr h.2, ihl.mpr h.1⟩

/-- Pruning: collapse a split of two equal leaves. -/
def prune : CatTree → CatTree
  | empty => empty
  | full => full
  | split empty empty => empty
  | split full full => full
  | split l r => split (prune l) (prune r)

theorem fullTree_prune_iff (t : CatTree) :
    FullTree (prune t) ↔ FullTree t := by
  induction t with
  | empty => simp [prune, FullTree]
  | full => simp [prune, FullTree]
  | split l r ihl ihr =>
    cases l with
    | empty =>
      cases r with
      | empty => simp [prune, FullTree]
      | full => simp [prune, FullTree]
      | split a b =>
        show (FullTree empty ∧ FullTree (prune (split a b)))
            ↔ (FullTree empty ∧ FullTree (split a b))
        simp [FullTree]
    | full =>
      cases r with
      | empty => simp [prune, FullTree]
      | full => simp [prune, FullTree]
      | split a b =>
        show (FullTree full ∧ FullTree (prune (split a b)))
            ↔ (FullTree full ∧ FullTree (split a b))
        simp only [FullTree, true_and]
        exact ihr
    | split a b =>
      cases r with
      | empty =>
        show (FullTree (prune (split a b)) ∧ FullTree empty)
            ↔ (FullTree (split a b) ∧ FullTree empty)
        simp [FullTree]
      | full =>
        show (FullTree (prune (split a b)) ∧ FullTree full)
            ↔ (FullTree (split a b) ∧ FullTree full)
        simp only [FullTree, and_true]
        exact ihl
      | split c d =>
        show (FullTree (prune (split a b))
              ∧ FullTree (prune (split c d)))
            ↔ (FullTree (split a b) ∧ FullTree (split c d))
        constructor
        · intro h; exact ⟨ihl.mp h.1, ihr.mp h.2⟩
        · intro h; exact ⟨ihl.mpr h.1, ihr.mpr h.2⟩

theorem hasEmpty_prune_iff (t : CatTree) :
    HasEmpty (prune t) ↔ HasEmpty t := by
  induction t with
  | empty => simp [prune, HasEmpty]
  | full => simp [prune, HasEmpty]
  | split l r ihl ihr =>
    cases l with
    | empty =>
      cases r with
      | empty => simp [prune, HasEmpty]
      | full => simp [prune, HasEmpty]
      | split a b =>
        show (HasEmpty empty ∨ HasEmpty (prune (split a b)))
            ↔ (HasEmpty empty ∨ HasEmpty (split a b))
        simp [HasEmpty]
    | full =>
      cases r with
      | empty => simp [prune, HasEmpty]
      | full => simp [prune, HasEmpty]
      | split a b =>
        show (HasEmpty full ∨ HasEmpty (prune (split a b)))
            ↔ (HasEmpty full ∨ HasEmpty (split a b))
        simp only [HasEmpty, false_or]
        exact ihr
    | split a b =>
      cases r with
      | empty =>
        show (HasEmpty (prune (split a b)) ∨ HasEmpty empty)
            ↔ (HasEmpty (split a b) ∨ HasEmpty empty)
        simp [HasEmpty]
      | full =>
        show (HasEmpty (prune (split a b)) ∨ HasEmpty full)
            ↔ (HasEmpty (split a b) ∨ HasEmpty full)
        simp only [HasEmpty, or_false]
        exact ihl
      | split c d =>
        show (HasEmpty (prune (split a b))
              ∨ HasEmpty (prune (split c d)))
            ↔ (HasEmpty (split a b) ∨ HasEmpty (split c d))
        constructor
        · intro h
          rcases h with h | h
          · exact Or.inl (ihl.mp h)
          · exact Or.inr (ihr.mp h)
        · intro h
          rcases h with h | h
          · exact Or.inl (ihl.mpr h)
          · exact Or.inr (ihr.mpr h)

/-- Depth is a real cost: a tree of height `h`
presents at most `2 ^ h` classes. -/
theorem leaves_le_pow_height (t : CatTree) :
    leaves t ≤ 2 ^ height t := by
  induction t with
  | empty => decide
  | full => decide
  | split l r ihl ihr =>
    show leaves l + leaves r
        ≤ 2 ^ (1 + max (height l) (height r))
    have hpow : 2 ^ (1 + max (height l) (height r))
        = 2 ^ max (height l) (height r)
          + 2 ^ max (height l) (height r) := by
      rw [Nat.add_comm 1 _, Nat.pow_succ]; omega
    rw [hpow]
    have hl : 2 ^ height l ≤ 2 ^ max (height l) (height r) :=
      Nat.pow_le_pow_right (by decide) (Nat.le_max_left _ _)
    have hr : 2 ^ height r ≤ 2 ^ max (height l) (height r) :=
      Nat.pow_le_pow_right (by decide) (Nat.le_max_right _ _)
    omega

/-- Payment assembly: a full tree with every presented
residue class paid pays every parameter. -/
theorem q_of_tree_full {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n))
    {f : Nat → Nat} {t : CatTree}
    (hfull : covered t = leaves t)
    (hp : ∀ r : Nat, r < leaves t → catOf t r = true →
      ClassPaid f r (leaves t)) :
    ∀ u : Nat, Q P (f u) := by
  intro u
  have hM : 0 < leaves t := leaves_pos t
  have hr : u % leaves t < leaves t := Nat.mod_lt u hM
  exact q_of_paid hinv
    (hp (u % leaves t) hr
      (catOf_true_of_full (fullTree_of_covered_eq hfull)
        (u % leaves t) hr) u rfl)

/-- Guarded form: family `82 + 576 * u`. -/
theorem q_guarded_of_tree_full {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n))
    {t : CatTree}
    (hfull : covered t = leaves t)
    (hp : ∀ r : Nat, r < leaves t → catOf t r = true →
      ClassPaid (fun u => 82 + 576 * u) r (leaves t)) :
    ∀ u : Nat, Q P (82 + 576 * u) :=
  q_of_tree_full hinv hfull hp

/-- Guarded-40 form: a full 40-leaf tree. -/
theorem q_guarded40_of_tree {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n))
    {t : CatTree} (h40 : leaves t = 40)
    (hfull : covered t = 40)
    (hp : ∀ r : Nat, r < 40 → catOf t r = true →
      ClassPaid (fun u => 82 + 576 * u) r 40) :
    ∀ u : Nat, Q P (82 + 576 * u) := by
  apply q_of_tree_full hinv (t := t) (by omega)
  intro r hr hcr
  rw [h40] at hr
  have := hp r hr hcr
  rwa [h40]

/-- Affine Unified-style row form: family `a + b * u`. -/
theorem q_affine_of_tree_full {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n))
    {a b : Nat} {t : CatTree}
    (hfull : covered t = leaves t)
    (hp : ∀ r : Nat, r < leaves t → catOf t r = true →
      ClassPaid (fun u => a + b * u) r (leaves t)) :
    ∀ u : Nat, Q P (a + b * u) :=
  q_of_tree_full hinv hfull hp

/-- Gap localization: if some parameter is not paid, its
residue class (mod the leaf count) is not paid. -/
theorem exists_unpaid_class_of_not_paid {f : Nat → Nat}
    {t : CatTree} (h : ∃ u : Nat, ¬ Paid (f u)) :
    ∃ r : Nat, r < leaves t ∧ ¬ ClassPaid f r (leaves t) := by
  rcases h with ⟨u, hu⟩
  exact ⟨u % leaves t, Nat.mod_lt u (leaves_pos t),
    fun hcp => hu (hcp u rfl)⟩

end TreeBridge
