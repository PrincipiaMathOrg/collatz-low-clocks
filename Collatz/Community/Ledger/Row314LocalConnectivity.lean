import Collatz.Community.Ledger.Row314FloorSourceJointFrontier
import Collatz.Community.Ledger.TriplingReceiverUnionGraph

/-!
# Row-314 `Local` is connectivity in the eligible-edge graph

Part lean-ad075a040423, statement of n-ddbaac1108 (@kelvinleung).

For a triple `(h,j,v)` call `w` *eligible* when
`Used j v w ∧ (Floor (parent h) ∨ ¬Shield w)`; these are exactly the two helper fields
of `Row314FloorSourceJointFrontier.Local`. For `0 < c`, `local_iff_connected` proves

  `Local h j v c ↔ EqvGen (TriplingReceiverUnionGraph.Edge id c Eligible) c (9c-1)`,

so a marked `Stalled` caller is exactly a caller whose two arms `c` and `9c-1` lie in
different components of the graph whose edges are the shortcut steps and the comparisons
`w ~ 9w-1` at eligible helpers `0 < w < c`, `w ≡ 1 (mod 9)`.

* Forward: `Chain.sound` applied to "reachable from `c`" (via
  `TriplingReceiverUnionGraph.uniform_iff_connected`), with `Chain.small_values` for the
  edge conditions.
* Reverse: a derivation of `EqvGen` becomes a finite list of oriented helper edges joined
  by step-only segments (`Linked`); each segment meets at unequal clocks by
  `eqvGen_iff_meet`; the chain uses the constant caller form `(c,0)`, constant helper
  forms `(w,0)` and parameter `0`.

Corollaries: `local_of_meet` (no helpers needed when the two orbits meet),
`counterexample_of_not_local` (a caller without `Local` has an arm that does not reach 1),
`local_mono` / `local_of_eligible_subset` (transport along an inclusion of eligible
helper sets below `c`) and `stalled_iff` (the `Stalled` obstruction in graph form).
The definitions `Local`, `SourceLeaf` and `Stalled` are used as landed; nothing is
redefined.
-/

namespace CollatzConjecture.Row314LocalConnectivity
open ThreeHeightSixGateCertificates (Form value upper endpoint)
open AffineHelperChain (Chain Hop chainOK)
open Row314CommonRank (parent)
open Row314AnchorTwoHelper (arm)
open Row314TwoFamilyIndependentFootprints (Shield)
open Row314OwnerFloorDiscount (Floor)
open Row314CompFiveGraph (Used)
open Row314FloorSourceJointFrontier (Local SourceLeaf Stalled)
open Row314NestedSiblingRule (Mark)
open TriplingReceiverUnionGraph (Edge)
open Relation

/-- The eligible helpers of the triple `(h,j,v)`: the two helper fields of `Local`. -/
def Eligible (h j v : ℕ) (w : ℕ) : Prop :=
  Used j v w ∧ (Floor (parent h) ∨ ¬Shield w)

/-- One shortcut step as a relation. -/
def Step (x y : ℕ) : Prop := y = shortcutStep x

/-- The edge conditions of `Edge id c A` at a helper `x`. -/
def Helper (A : ℕ → Prop) (c x : ℕ) : Prop := A x ∧ 0 < x ∧ x % 9 = 1 ∧ x < c

/-- `a` and `b` joined by the oriented helper edges `l`: the helper `(x, s)` is entered at
`arm x s` (`x` or `9x-1`) and left at `arm x (!s)`, and consecutive arms are joined by
step-only segments. -/
def Linked (A : ℕ → Prop) (c : ℕ) : ℕ → List (ℕ × Bool) → ℕ → Prop
  | a, [], b => EqvGen Step a b
  | a, p :: l, b => EqvGen Step a (arm p.1 p.2) ∧ Helper A c p.1 ∧
      Linked A c (arm p.1 (!p.2)) l b

theorem Linked.pre {A : ℕ → Prop} {c a b d : ℕ} (s : EqvGen Step a b) :
    ∀ {l : List (ℕ × Bool)}, Linked A c b l d → Linked A c a l d
  | [], k => EqvGen.trans _ _ _ s k
  | _ :: _, k => ⟨EqvGen.trans _ _ _ s k.1, k.2.1, k.2.2⟩

theorem Linked.append {A : ℕ → Prop} {c : ℕ} :
    ∀ {a b d : ℕ} {l₁ l₂ : List (ℕ × Bool)},
      Linked A c a l₁ b → Linked A c b l₂ d → Linked A c a (l₁ ++ l₂) d
  | _, _, _, [], _, k₁, k₂ => Linked.pre k₁ k₂
  | _, _, _, _ :: _, _, k₁, k₂ => ⟨k₁.1, k₁.2.1, Linked.append k₁.2.2 k₂⟩

/-- Reverse a linked walk: reverse the list and reverseWalk every orientation. -/
def reverseWalk (l : List (ℕ × Bool)) : List (ℕ × Bool) :=
  (l.map fun p => (p.1, !p.2)).reverse

theorem Linked.symm {A : ℕ → Prop} {c : ℕ} :
    ∀ {a b : ℕ} {l : List (ℕ × Bool)}, Linked A c a l b → Linked A c b (reverseWalk l) a
  | _, _, [], k => EqvGen.symm _ _ k
  | a, _, p :: l, k => by
    have back : Linked A c (arm p.1 (!p.2)) [(p.1, !p.2)] a := by
      refine ⟨EqvGen.refl _, k.2.1, ?_⟩
      show EqvGen Step (arm p.1 (!!p.2)) a
      rw [Bool.not_not]; exact EqvGen.symm _ _ k.1
    have walk := Linked.append (Linked.symm k.2.2) back
    have e : reverseWalk (p :: l) = reverseWalk l ++ [(p.1, !p.2)] := by simp [reverseWalk]
    rw [e]; exact walk

theorem linked_of_edge {A : ℕ → Prop} {c a b : ℕ} (e : Edge id c A a b) :
    ∃ l, Linked A c a l b := by
  rcases e with e | ⟨ok, pos, mod, lt, e⟩
  · exact ⟨[], EqvGen.rel _ _ e⟩
  · refine ⟨[(a, false)], EqvGen.refl _, ⟨ok, pos, mod, lt⟩, ?_⟩
    show EqvGen Step (9 * a - 1) b
    rw [e]; exact EqvGen.refl _

theorem linked_of_eqvGen {A : ℕ → Prop} {c a b : ℕ} (g : EqvGen (Edge id c A) a b) :
    ∃ l, Linked A c a l b := by
  induction g with
  | rel x y e => exact linked_of_edge e
  | refl x => exact ⟨[], EqvGen.refl x⟩
  | symm x y _ ih =>
    obtain ⟨l, k⟩ := ih
    exact ⟨reverseWalk l, k.symm⟩
  | trans x y z _ _ ih₁ ih₂ =>
    obtain ⟨l₁, k₁⟩ := ih₁
    obtain ⟨l₂, k₂⟩ := ih₂
    exact ⟨l₁ ++ l₂, k₁.append k₂⟩

/-! ## Constant forms

These lemmas unfold `endpoint`, `upper`, `value`, `Hop.entry`, `Hop.exit`, `arm` and
`chainOK` by `show` only. A `simp [endpoint]` would create `endpoint.eq_1` in the defining
namespace, and two landed files creating the same equation lemma clash (n-be34776bb1). -/

theorem endpoint_const (n k : ℕ) : endpoint ⟨n, 0⟩ k = ⟨shortcutStep^[k] n, 0⟩ := by
  show (⟨shortcutStep^[k] n, shortcutSlope k n * (0 / 2 ^ k)⟩ : Form) = ⟨shortcutStep^[k] n, 0⟩
  rw [Nat.zero_div, Nat.mul_zero]

theorem upper_const (n : ℕ) : upper ⟨n, 0⟩ = ⟨9 * n - 1, 0⟩ := by
  show (⟨9 * n - 1, 9 * 0⟩ : Form) = ⟨9 * n - 1, 0⟩
  rw [Nat.mul_zero]

theorem value_const (n k : ℕ) : value ⟨n, 0⟩ k = n := by
  show n + 0 * k = n
  rw [Nat.zero_mul, Nat.add_zero]

/-- The constant hop through the helper `x`, entered on the arm `arm x b`. -/
def hop (x : ℕ) (b : Bool) (i o : ℕ) : Hop := ⟨⟨x, 0⟩, b, i, o⟩

theorem hop_entry (x : ℕ) (b : Bool) (i o : ℕ) :
    (hop x b i o).entry = ⟨shortcutStep^[i] (arm x b), 0⟩ := by
  cases b
  · show endpoint ⟨x, 0⟩ i = ⟨shortcutStep^[i] x, 0⟩
    exact endpoint_const x i
  · show endpoint (upper ⟨x, 0⟩) i = ⟨shortcutStep^[i] (9 * x - 1), 0⟩
    rw [upper_const, endpoint_const]

theorem hop_exit (x : ℕ) (b : Bool) (i o : ℕ) :
    (hop x b i o).exit = ⟨shortcutStep^[o] (arm x (!b)), 0⟩ := by
  cases b
  · show endpoint (upper ⟨x, 0⟩) o = ⟨shortcutStep^[o] (9 * x - 1), 0⟩
    rw [upper_const, endpoint_const]
  · show endpoint ⟨x, 0⟩ o = ⟨shortcutStep^[o] x, 0⟩
    exact endpoint_const x o

theorem hop_valid {x : ℕ} (b : Bool) (i o : ℕ) (pos : 0 < x) : (hop x b i o).Valid :=
  ⟨pos, dvd_zero _, dvd_zero _⟩

theorem meet_of_step {a b : ℕ} (s : EqvGen Step a b) :
    ∃ i k, shortcutStep^[i] a = shortcutStep^[k] b :=
  (TriplingReceiverUnionGraph.eqvGen_iff_meet shortcutStep a b).mp s

/-- A linked walk is a checked list of constant hops. -/
theorem chain_of_linked {A : ℕ → Prop} {c b : ℕ} :
    ∀ {a : ℕ} {l : List (ℕ × Bool)}, Linked A c a l b →
      ∃ s hs e, (∀ g ∈ hs, g.form.slope = 0 ∧ Helper A c g.form.constant) ∧
        (hs.all fun g => decide g.Valid) = true ∧
        chainOK (endpoint ⟨a, 0⟩ s) hs (endpoint ⟨b, 0⟩ e) = true
  | a, [], k => by
    obtain ⟨i, e, m⟩ := meet_of_step k
    refine ⟨i, [], e, (fun _ mem => nomatch mem), rfl, ?_⟩
    show decide (endpoint ⟨a, 0⟩ i = endpoint ⟨b, 0⟩ e) = true
    rw [endpoint_const a i, endpoint_const b e, m]
    exact decide_eq_true rfl
  | a, p :: l, k => by
    obtain ⟨s', hs', e', facts, valid, path⟩ := chain_of_linked k.2.2
    obtain ⟨i, j, m⟩ := meet_of_step k.1
    refine ⟨i, hop p.1 p.2 j s' :: hs', e', ?_, ?_, ?_⟩
    · intro g mem
      rcases List.mem_cons.mp mem with rfl | mem
      · exact ⟨rfl, k.2.1⟩
      · exact facts g mem
    · rw [List.all_cons, Bool.and_eq_true]
      exact ⟨decide_eq_true (hop_valid _ _ _ k.2.1.2.1), valid⟩
    · show (decide (endpoint ⟨a, 0⟩ i = (hop p.1 p.2 j s').entry) &&
          chainOK (hop p.1 p.2 j s').exit hs' (endpoint ⟨b, 0⟩ e')) = true
      rw [Bool.and_eq_true]
      refine ⟨decide_eq_true ?_, ?_⟩
      · rw [endpoint_const, hop_entry, m]
      · rw [hop_exit, ← endpoint_const]; exact path

/-! ## The equivalence -/

theorem local_of_connected {h j v c : ℕ} (pos : 0 < c)
    (g : EqvGen (Edge id c (Eligible h j v)) c (9 * c - 1)) : Local h j v c := by
  obtain ⟨l, k⟩ := linked_of_eqvGen g
  obtain ⟨s, hs, e, facts, valid, path⟩ := chain_of_linked k
  refine ⟨⟨⟨c, 0⟩, s, hs, e⟩, 0, (value_const c 0).symm, ?_, ?_, ?_⟩
  · refine ⟨pos, dvd_zero _, dvd_zero _, valid, ?_⟩
    show chainOK (endpoint ⟨c, 0⟩ s) hs (endpoint (upper ⟨c, 0⟩) e) = true
    rw [upper_const]; exact path
  · refine List.all_eq_true.mpr ?_
    intro g mem
    obtain ⟨slope, _, _, mod, lt⟩ := facts g mem
    apply decide_eq_true
    refine ⟨lt, ?_, mod, ?_⟩
    · show g.form.slope ≤ 0
      rw [slope]
    · rw [slope]
  · intro g mem
    obtain ⟨slope, ok, _⟩ := facts g mem
    have val : value g.form 0 = g.form.constant := by
      show g.form.constant + g.form.slope * 0 = g.form.constant
      rw [Nat.mul_zero, Nat.add_zero]
    rw [val]; exact ok

theorem connected_of_local {h j v c : ℕ} (loc : Local h j v c) :
    EqvGen (Edge id c (Eligible h j v)) c (9 * c - 1) := by
  obtain ⟨C, t, rfl, valid, small, cert⟩ := loc
  refine (TriplingReceiverUnionGraph.uniform_iff_connected id _ _).mp ?_
  intro P inv below
  refine AffineHelperChain.Chain.sound inv valid t fun g mem => ?_
  obtain ⟨pos, lt, mod⟩ := C.small_values small t g mem
  exact below _ (cert g mem) pos mod lt

/-- **`Local` is connectivity** (n-ddbaac1108): for `0 < c`, a local chain exists exactly
when `c` and `9c-1` are joined by shortcut steps and comparisons at eligible helpers
`0 < w < c`, `w ≡ 1 (mod 9)`. -/
theorem local_iff_connected {h j v c : ℕ} (pos : 0 < c) :
    Local h j v c ↔ EqvGen (Edge id c (fun w => Used j v w ∧ (Floor (parent h) ∨ ¬Shield w)))
      c (9 * c - 1) :=
  ⟨connected_of_local, local_of_connected pos⟩

theorem local_iff_uniform {h j v c : ℕ} (pos : 0 < c) :
    Local h j v c ↔ TriplingReceiverUnionGraph.Uniform id c (Eligible h j v) :=
  (local_iff_connected pos).trans (TriplingReceiverUnionGraph.uniform_iff_connected _ _ _).symm

/-! ## Corollaries -/

/-- No helper is needed when the two arms meet. -/
theorem local_of_meet {h j v c : ℕ} (pos : 0 < c)
    (meet : ∃ i k, shortcutStep^[i] c = shortcutStep^[k] (9 * c - 1)) : Local h j v c :=
  (local_iff_uniform pos).mpr (TriplingReceiverUnionGraph.uniform_of_meet _ _ _ meet)

/-- A caller without a local chain has an arm that does not reach 1. -/
theorem counterexample_of_not_local {h j v c : ℕ} (pos : 0 < c) (no : ¬Local h j v c) :
    ¬ReachesOne c ∨ ¬ReachesOne (9 * c - 1) := by
  by_contra both
  rw [not_or, not_not, not_not] at both
  obtain ⟨i, hi⟩ := (reachesOne_iff_shortcut c).mp both.1
  obtain ⟨k, hk⟩ := (reachesOne_iff_shortcut (9 * c - 1)).mp both.2
  exact no (local_of_meet pos ⟨i, k, hi.trans hk.symm⟩)

/-- The graph is monotone in the helper set, below `c`. -/
theorem eqvGen_mono {c : ℕ} {A B : ℕ → Prop}
    (sub : ∀ w, 0 < w → w % 9 = 1 → w < c → A w → B w) {x y : ℕ}
    (g : EqvGen (Edge id c A) x y) : EqvGen (Edge id c B) x y := by
  induction g with
  | rel x y e =>
    rcases e with e | ⟨ok, pos, mod, lt, e⟩
    · exact EqvGen.rel _ _ (Or.inl e)
    · exact EqvGen.rel _ _ (Or.inr ⟨sub x pos mod lt ok, pos, mod, lt, e⟩)
  | refl x => exact EqvGen.refl x
  | symm x y _ ih => exact EqvGen.symm _ _ ih
  | trans x y z _ _ ih₁ ih₂ => exact EqvGen.trans _ _ _ ih₁ ih₂

/-- **Eligible-set transport.** A local chain at `(h,j,v)` gives one at `(h',j',v')`
whenever every eligible helper of the first triple below `c` with `w ≡ 1 (mod 9)` is
eligible for the second. The new chain may differ from the old one. -/
theorem local_mono {h j v h' j' v' c : ℕ} (pos : 0 < c)
    (sub : ∀ w, 0 < w → w % 9 = 1 → w < c → Eligible h j v w → Eligible h' j' v' w)
    (loc : Local h j v c) : Local h' j' v' c :=
  local_of_connected pos (eqvGen_mono sub (connected_of_local loc))

/-- The common case of n-ddbaac1108: a `Used` inclusion below `c` at an unshielded or
Floor-compatible helper. -/
theorem local_of_eligible_subset {h j v h' j' v' c : ℕ} (pos : 0 < c)
    (used : ∀ w, 0 < w → w % 9 = 1 → w < c → Used j v w → Used j' v' w)
    (floor : ∀ w, 0 < w → w % 9 = 1 → w < c → Used j v w → Floor (parent h) →
      Floor (parent h') ∨ ¬Shield w)
    (loc : Local h j v c) : Local h' j' v' c := by
  refine local_mono pos (fun w p m lt e => ⟨used w p m lt e.1, ?_⟩) loc
  rcases e.2 with fl | off
  · exact floor w p m lt e.1 fl
  · exact Or.inr off

/-- **The `Stalled` obstruction in graph form.** -/
theorem stalled_iff {extra : ℕ → Prop} {c : ℕ} (pos : 0 < c) :
    Stalled extra c ↔ (¬Mark extra c ∧ Shield c) ∨
      (Mark extra c ∧ ∃ h j v, SourceLeaf extra h j v c ∧
        ¬EqvGen (Edge id c (fun w => Used j v w ∧ (Floor (parent h) ∨ ¬Shield w)))
          c (9 * c - 1)) := by
  constructor
  · rintro (a | ⟨m, h, j, v, s, no⟩)
    · exact Or.inl a
    · exact Or.inr ⟨m, h, j, v, s, fun g => no (local_of_connected pos g)⟩
  · rintro (a | ⟨m, h, j, v, s, no⟩)
    · exact Or.inl a
    · exact Or.inr ⟨m, h, j, v, s, fun l => no (connected_of_local l)⟩

#print axioms local_iff_connected
#print axioms local_iff_uniform
#print axioms local_of_meet
#print axioms counterexample_of_not_local
#print axioms local_mono
#print axioms local_of_eligible_subset
#print axioms stalled_iff

end CollatzConjecture.Row314LocalConnectivity
