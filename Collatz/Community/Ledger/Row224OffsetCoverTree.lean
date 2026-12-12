import Collatz.Community.Ledger.Row224OffsetWalks

/-! A binary/ternary residue tree proves the same cover as checking every
offset in the original finite grid. -/
namespace CollatzConjecture.Row224OffsetCoverTree

open Row224OffsetWalks Row224OptimizedIntervalAudit
open private hit from Collatz.Community.Ledger.Row224OffsetWalks

inductive Tree where
  | leaf
  | two (left right : Tree)
  | three (left middle right : Tree)

def Tree.check (leafOK : ℕ → ℕ → Bool) : Tree → ℕ → ℕ → Bool
  | .leaf, a, s => leafOK a s
  | .two l r, a, s => l.check leafOK a (2*s) && r.check leafOK (a+s) (2*s)
  | .three l m r, a, s =>
    l.check leafOK a (3*s) &&
      (m.check leafOK (a+s) (3*s) && r.check leafOK (a+2*s) (3*s))

private theorem splitOffset (a s k r m : ℕ) (hr : m % k = r) :
    a + s*m = (a+s*r) + (k*s)*(m/k) := by
  conv_lhs => rw [← Nat.mod_add_div m k, hr]
  ring

private theorem Tree.sound {leafOK : ℕ → ℕ → Bool} {P : ℕ → Prop}
    (leaves : ∀ a s, leafOK a s = true → ∀ m, P (a+s*m))
    (tree : Tree) (a s : ℕ) (ok : tree.check leafOK a s = true) (m : ℕ) :
    P (a+s*m) := by
  induction tree generalizing a s m with
  | leaf => exact leaves a s ok m
  | two l r il ir =>
    simp only [Tree.check, Bool.and_eq_true] at ok
    by_cases hm : m % 2 = 0
    · rw [splitOffset a s 2 0 m hm]
      simpa using il a (2*s) ok.1 (m/2)
    · rw [splitOffset a s 2 1 m (by omega)]
      simpa using ir (a+s) (2*s) ok.2 (m/2)
  | three l u r il iu ir =>
    simp only [Tree.check, Bool.and_eq_true] at ok
    by_cases hm : m % 3 = 0
    · rw [splitOffset a s 3 0 m hm]
      simpa using il a (3*s) ok.1 (m/3)
    by_cases hm' : m % 3 = 1
    · rw [splitOffset a s 3 1 m hm']
      simpa using iu (a+s) (3*s) ok.2.1 (m/3)
    · rw [splitOffset a s 3 2 m (by omega)]
      simpa only [Nat.mul_comm s 2] using ir (a+2*s) (3*s) ok.2.2 (m/3)

private def leafHit (root D grid a s period residue : ℕ) : Bool :=
  decide (period ∣ D*s) && hit (root+D*a) (D*grid) period residue

private theorem leafHit_sound {root D grid a s period residue : ℕ}
    (h : leafHit root D grid a s period residue = true) (m : ℕ) :
    hit (root+D*(a+s*m)) (D*grid) period residue = true := by
  simp only [leafHit, hit, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  refine ⟨h.2.1, ?_⟩
  rw [show root+D*(a+s*m) = (root+D*a)+(D*s)*m by ring,
    Nat.add_mod, Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left h.1 m),
    Nat.add_zero, Nat.mod_mod]
  exact h.2.2

private def leafCheck (j d : ℕ) (row : Row) (a s : ℕ) : Bool :=
  let D := 9*2^d
  row.fresh.any (fun c => leafHit row.root D row.grid a s c.period c.residue) ||
    (row.old j d).children.any (fun c => leafHit row.root D row.grid a s c.period c.residue)

private def offsetCovered (j d : ℕ) (row : Row) (q : ℕ) : Bool :=
  let D := 9*2^d
  row.fresh.any (fun c => hit (row.root+D*q) (D*row.grid) c.period c.residue) ||
    (row.old j d).children.any (fun c => hit (row.root+D*q) (D*row.grid) c.period c.residue)

private theorem leafCheck_sound (j d : ℕ) (row : Row) (a s : ℕ)
    (h : leafCheck j d row a s = true) (m : ℕ) :
    offsetCovered j d row (a+s*m) = true := by
  simp only [leafCheck, offsetCovered, Bool.or_eq_true, List.any_eq_true] at h ⊢
  rcases h with ⟨c, hc, hhit⟩ | ⟨c, hc, hhit⟩
  · exact Or.inl ⟨c, hc, leafHit_sound hhit m⟩
  · exact Or.inr ⟨c, hc, leafHit_sound hhit m⟩

def treeCheck (j d : ℕ) (row : Row) (tree : Tree) : Bool :=
  row.fresh.all (Cell.check j) &&
    if row.complete then
      fastSlices j d (row.root, row.grid, row.oldCodes) &&
      decide (0 < row.grid) && tree.check (leafCheck j d row) 0 1
    else true

theorem check_of_tree (j d : ℕ) (row : Row) (tree : Tree)
    (ok : treeCheck j d row tree = true) : row.check j d = true := by
  by_cases h : row.complete = true
  · simp only [treeCheck, Row.check, h, ite_true, Bool.and_eq_true] at ok ⊢
    refine ⟨ok.1, ok.2.1, List.all_eq_true.mpr ?_⟩
    intro q _
    simpa [offsetCovered] using
      tree.sound (P := fun i => offsetCovered j d row i = true)
        (leafCheck_sound j d row) 0 1 ok.2.2 q
  · simpa [treeCheck, Row.check, h] using ok

#print axioms check_of_tree

end CollatzConjecture.Row224OffsetCoverTree
