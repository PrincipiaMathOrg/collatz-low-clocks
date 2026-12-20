import Collatz.Community.Ledger.CheckerSound
import Collatz.Community.Ledger.RankCriterion

/-!
# Checker requests: cover trees whose leaves ask for helpers

A cover tree of `Collatz.Community.Ledger.CheckerCore` accepts or rejects a class. The trees
behind the `Row314…Page…` and `…Join…` series do more: a leaf settles the points of its class
*provided* some other points (its helpers, or requests) are settled, and the split rows pass
that statement from the three thirds of a class to the class. A ledger-wide survey
(December 2026) counted 21,130 such rows; they restate a few finite trees once for every rank
function, although the induction over the tree does not mention a rank.

This file states that induction once.

* `SplitTree.requests leafReq T (a, s) t` is the list of requests at the point `a + s * t` of
  the class the tree is read at: descend by the digits of `t` and read the leaf.
* `SplitTree.sound_requests`: any relation `S x gs` between a point and a list of requests that
  holds at accepted leaves holds along an accepted tree.
* `SplitTree.of_requests` is the case "the point is settled once its requests are";
  `SplitTree.forall_requests` is the case "every request satisfies a side condition".
* `SplitTree.pay`: the tree pays for its class in a rank induction. The tree is checked once,
  with no rank in it; a rank enters through a second check of the same tree. So a change of
  rank costs that second check, not a restatement of the tree.
* `SplitTree.all_iff_stepOn_off_class`: the class then leaves the remaining criterion.
* `SplitTree.of_requests_mod`, `SplitTree.pay_mod`: the same with the class written as
  `b % s = a`.

The private `Tree`, `atTree` and `tree_sound` of `Row314SixGradeReplay` and of
`Row314OwnGradeReplay` are this shape with ternary nodes only.
-/

namespace CollatzConjecture.Checker

open CollatzConjecture.RankCriterion

/-- The requests of a cover tree at the `t`-th point of the class it is read at. A binary
node sends `t` to the half given by `t % 2`, a ternary node to the third given by `t % 3`; a
leaf answers with `leafReq`, which sees the leaf, the class it is reached with and the index
inside that class. -/
def SplitTree.requests {L ρ : Type} (leafReq : L → ℕ × ℕ → ℕ → List ρ) :
    SplitTree L → ℕ × ℕ → ℕ → List ρ
  | .leaf x, p, t => leafReq x p t
  | .two l r, p, t =>
    if t % 2 = 0 then l.requests leafReq (Splitter.affine.two p).1 (t / 2)
    else r.requests leafReq (Splitter.affine.two p).2 (t / 2)
  | .three l m r, p, t =>
    if t % 3 = 0 then l.requests leafReq (Splitter.affine.three p).1 (t / 3)
    else if t % 3 = 1 then m.requests leafReq (Splitter.affine.three p).2.1 (t / 3)
    else r.requests leafReq (Splitter.affine.three p).2.2 (t / 3)

/-- The one induction for cover trees with requests: a relation between a point and the
requests read at it that holds at accepted leaves holds at every point of the root class. -/
theorem SplitTree.sound_requests {L ρ : Type} {leaf : L → ℕ × ℕ → Bool}
    {leafReq : L → ℕ × ℕ → ℕ → List ρ} {S : ℕ → List ρ → Prop}
    (hleaf : ∀ x a s, leaf x (a, s) = true → ∀ t, S (a + s * t) (leafReq x (a, s) t))
    (T : SplitTree L) (a s : ℕ) (ok : T.check Splitter.affine leaf (a, s) = true) (t : ℕ) :
    S (a + s * t) (T.requests leafReq (a, s) t) := by
  have key : ∀ t, S ((a, s).1 + (a, s).2 * t) (T.requests leafReq (a, s) t) := by
    refine SplitTree.sound_dep (S := Splitter.affine) (leaf := leaf)
      (C := fun T p => ∀ t, S (p.1 + p.2 * t) (T.requests leafReq p t)) ?_ ?_ ?_ T (a, s) ok
    · intro x i h t
      exact hleaf x i.1 i.2 h t
    · intro l r i h0 h1 t
      by_cases e : t % 2 = 0
      · have same : i.1 + i.2 * t = i.1 + 2 * i.2 * (t / 2) := calc
          i.1 + i.2 * t = i.1 + i.2 * (2 * (t / 2)) :=
            congrArg (fun k => i.1 + i.2 * k) (by omega)
          _ = i.1 + 2 * i.2 * (t / 2) := by ring
        simp only [SplitTree.requests, e, ↓reduceIte]
        rw [same]
        exact h0 (t / 2)
      · have same : i.1 + i.2 * t = i.1 + i.2 + 2 * i.2 * (t / 2) := calc
          i.1 + i.2 * t = i.1 + i.2 * (2 * (t / 2) + 1) :=
            congrArg (fun k => i.1 + i.2 * k) (by omega)
          _ = i.1 + i.2 + 2 * i.2 * (t / 2) := by ring
        simp only [SplitTree.requests, e, ↓reduceIte]
        rw [same]
        exact h1 (t / 2)
    · intro l m r i h0 h1 h2 t
      by_cases z : t % 3 = 0
      · have same : i.1 + i.2 * t = i.1 + 3 * i.2 * (t / 3) := calc
          i.1 + i.2 * t = i.1 + i.2 * (3 * (t / 3)) :=
            congrArg (fun k => i.1 + i.2 * k) (by omega)
          _ = i.1 + 3 * i.2 * (t / 3) := by ring
        simp only [SplitTree.requests, z, ↓reduceIte]
        rw [same]
        exact h0 (t / 3)
      · by_cases o : t % 3 = 1
        · have same : i.1 + i.2 * t = i.1 + i.2 + 3 * i.2 * (t / 3) := calc
            i.1 + i.2 * t = i.1 + i.2 * (3 * (t / 3) + 1) :=
              congrArg (fun k => i.1 + i.2 * k) (by omega)
            _ = i.1 + i.2 + 3 * i.2 * (t / 3) := by ring
          simp only [SplitTree.requests, o, ↓reduceIte]
          rw [same]
          exact h1 (t / 3)
        · have same : i.1 + i.2 * t = i.1 + 2 * i.2 + 3 * i.2 * (t / 3) := calc
            i.1 + i.2 * t = i.1 + i.2 * (3 * (t / 3) + 2) :=
              congrArg (fun k => i.1 + i.2 * k) (by omega)
            _ = i.1 + 2 * i.2 + 3 * i.2 * (t / 3) := by ring
          simp only [SplitTree.requests, z, o, ↓reduceIte]
          rw [same]
          exact h2 (t / 3)
  exact key t

/-- Buying form: if an accepted leaf settles its points once its requests are settled, an
accepted tree settles each point of its class once the requests read at that point are. -/
theorem SplitTree.of_requests {L ρ : Type} {leaf : L → ℕ × ℕ → Bool}
    {leafReq : L → ℕ × ℕ → ℕ → List ρ} {R : ρ → Prop} {Q : ℕ → Prop}
    (hleaf : ∀ x a s, leaf x (a, s) = true →
      ∀ t, (∀ g ∈ leafReq x (a, s) t, R g) → Q (a + s * t))
    (T : SplitTree L) (a s : ℕ) (ok : T.check Splitter.affine leaf (a, s) = true) (t : ℕ)
    (buy : ∀ g ∈ T.requests leafReq (a, s) t, R g) : Q (a + s * t) :=
  SplitTree.sound_requests (S := fun x gs => (∀ g ∈ gs, R g) → Q x) hleaf T a s ok t buy

/-- `SplitTree.of_requests` with the class written as `b % s = a`, the form of the ledger's
`replay_of_requests` theorems. -/
theorem SplitTree.of_requests_mod {L ρ : Type} {leaf : L → ℕ × ℕ → Bool}
    {leafReq : L → ℕ × ℕ → ℕ → List ρ} {R : ρ → Prop} {Q : ℕ → Prop}
    (hleaf : ∀ x a s, leaf x (a, s) = true →
      ∀ t, (∀ g ∈ leafReq x (a, s) t, R g) → Q (a + s * t))
    (T : SplitTree L) (a s : ℕ) (ok : T.check Splitter.affine leaf (a, s) = true) {b : ℕ}
    (hb : b % s = a) (buy : ∀ g ∈ T.requests leafReq (a, s) (b / s), R g) : Q b := by
  have h : Q (a + s * (b / s)) := SplitTree.of_requests hleaf T a s ok (b / s) buy
  have e : a + s * (b / s) = b := by rw [← hb]; exact Nat.mod_add_div b s
  rwa [e] at h

/-- Side-condition form: a leaf test that bounds every request of the leaf bounds every
request of the tree. -/
theorem SplitTree.forall_requests {L ρ : Type} {side : L → ℕ × ℕ → Bool}
    {leafReq : L → ℕ × ℕ → ℕ → List ρ} {R : ℕ → ρ → Prop}
    (hside : ∀ x a s, side x (a, s) = true →
      ∀ t, ∀ g ∈ leafReq x (a, s) t, R (a + s * t) g)
    (T : SplitTree L) (a s : ℕ) (ok : T.check Splitter.affine side (a, s) = true) (t : ℕ) :
    ∀ g ∈ T.requests leafReq (a, s) t, R (a + s * t) g :=
  SplitTree.sound_requests (S := fun x gs => ∀ g ∈ gs, R x g) hside T a s ok t

/-- A cover tree with requests pays for its class at the rank `W`. `ok` is the check of the
tree and has no rank in it. `cheap` is a second check of the same tree: for a caller that
satisfies `H`, every request of a leaf is in the domain and has smaller rank. -/
theorem SplitTree.pay {L : Type} {leaf side : L → ℕ × ℕ → Bool}
    {leafReq : L → ℕ × ℕ → ℕ → List ℕ} {D H Q : ℕ → Prop} {W : ℕ → ℕ}
    (hleaf : ∀ x a s, leaf x (a, s) = true →
      ∀ t, (∀ g ∈ leafReq x (a, s) t, Q g) → Q (a + s * t))
    (hside : ∀ x a s, side x (a, s) = true → ∀ t, H (a + s * t) →
      ∀ g ∈ leafReq x (a, s) t, D g ∧ W g < W (a + s * t))
    (T : SplitTree L) (a s : ℕ) (ok : T.check Splitter.affine leaf (a, s) = true)
    (cheap : T.check Splitter.affine side (a, s) = true) :
    StepOn D W Q (fun b => H b ∧ ∃ t, b = a + s * t) := by
  rintro b ⟨live, t, rfl⟩ below
  refine SplitTree.of_requests hleaf T a s ok t ?_
  intro g hg
  obtain ⟨dom, lt⟩ := SplitTree.forall_requests (R := fun x g => H x → D g ∧ W g < W x)
    (fun x a s h t g hg live => hside x a s h t live g hg) T a s cheap t g hg live
  exact below g dom lt

/-- `SplitTree.pay` with the class written as `b % s = a`. -/
theorem SplitTree.pay_mod {L : Type} {leaf side : L → ℕ × ℕ → Bool}
    {leafReq : L → ℕ × ℕ → ℕ → List ℕ} {D H Q : ℕ → Prop} {W : ℕ → ℕ}
    (hleaf : ∀ x a s, leaf x (a, s) = true →
      ∀ t, (∀ g ∈ leafReq x (a, s) t, Q g) → Q (a + s * t))
    (hside : ∀ x a s, side x (a, s) = true → ∀ t, H (a + s * t) →
      ∀ g ∈ leafReq x (a, s) t, D g ∧ W g < W (a + s * t))
    (T : SplitTree L) (a s : ℕ) (ok : T.check Splitter.affine leaf (a, s) = true)
    (cheap : T.check Splitter.affine side (a, s) = true) :
    StepOn D W Q (fun b => H b ∧ b % s = a) := by
  refine StepOn.mono ?_ (SplitTree.pay hleaf hside T a s ok cheap)
  rintro b ⟨live, hb⟩
  refine ⟨live, b / s, ?_⟩
  rw [← hb]
  exact (Nat.mod_add_div b s).symm

/-- The class of an accepted tree leaves the remaining criterion. -/
theorem SplitTree.all_iff_stepOn_off_class {L : Type} {leaf side : L → ℕ × ℕ → Bool}
    {leafReq : L → ℕ × ℕ → ℕ → List ℕ} {D H Q : ℕ → Prop} {W : ℕ → ℕ}
    (hleaf : ∀ x a s, leaf x (a, s) = true →
      ∀ t, (∀ g ∈ leafReq x (a, s) t, Q g) → Q (a + s * t))
    (hside : ∀ x a s, side x (a, s) = true → ∀ t, H (a + s * t) →
      ∀ g ∈ leafReq x (a, s) t, D g ∧ W g < W (a + s * t))
    (T : SplitTree L) (a s : ℕ) (ok : T.check Splitter.affine leaf (a, s) = true)
    (cheap : T.check Splitter.affine side (a, s) = true) :
    (∀ b, D b → Q b) ↔ StepOn D W Q (fun b => D b ∧ ¬ (H b ∧ ∃ t, b = a + s * t)) :=
  all_iff_stepOn_compl (SplitTree.pay hleaf hside T a s ok cheap)

#print axioms SplitTree.requests
#print axioms SplitTree.sound_requests
#print axioms SplitTree.of_requests
#print axioms SplitTree.of_requests_mod
#print axioms SplitTree.forall_requests
#print axioms SplitTree.pay
#print axioms SplitTree.pay_mod
#print axioms SplitTree.all_iff_stepOn_off_class

end CollatzConjecture.Checker
