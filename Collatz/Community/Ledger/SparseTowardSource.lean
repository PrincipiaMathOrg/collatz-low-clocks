import Collatz.Community.Ledger.OneFamilyChainEndToEnd
import Collatz.Community.Ledger.ShortcutBasics

/-!
# One-way gates on the sparse set, oriented toward the source

Part think-7fb5dd5d1878 ("does the cylinder dichotomy extend to S ∩ cylinder?").

`OneFamilyChainEndToEnd.collatz_iff_step` derives the conjecture, given `Root`, from the TWO-WAY
comparisons `P B ↔ P (9B-1)` on the paper's sparse set S. This file shows that, for the label
`ReachesOne`, a ONE-WAY statement on the same requests is already enough, provided it points
toward the request's source.

`TowardSource rays`: for every request ray `r ∈ rays` and every `t` whose source survives the
binary-length descent test, if either arm `B = parent r t` or `9B-1` reaches 1, then the source
`source r t` reaches 1.

* `reachesOne_of_towardSource`: any ray list with a `SourceRule` gives the conjecture from
  `TowardSource`.
* `towardSource_of_reachesOne`: under `RayBounds`, the conjecture gives `TowardSource`.
* `collatz_iff_towardSource (root : Root)`: on the paper's 18,822 rays the conjecture is
  EQUIVALENT to `TowardSource paperRequests`. `OneFamilyPaperSourceRule.paperRoot` discharges
  `root`, so with that landed theorem the equivalence holds outright.
* `parent_mem_S`: every request `TowardSource` constrains has its parent in S.

Proof idea. At a least counterexample `m`, `m` survives the descent test, so the source rule finds
a request with source `m` whose gate fails. Exactly one arm of that gate converges, so
`TowardSource` makes `m` converge.

On a ray whose source joins the upper arm (`gate_iff_forward`), the oriented gate is exactly the
forward comparison `ReachesOne B → ReachesOne (9B-1)`. On a ray whose source joins the lower arm
(`gate_iff_backward`), it is exactly the backward comparison. Ray 0 `(615,576,154,144)` is of
upper type (`ray0_link`: two shortcut steps). Ray 1, the Mersenne ray `(12799,6912,136522,73728)`,
is of lower type (`ray1_link`: five steps from the parent reach the source). So a sparse one-way
criterion exists, but its direction is fixed ray by ray, and both directions occur.

Nothing about S itself is proved here, and no gate is discharged.
-/

namespace CollatzConjecture.SparseTowardSource

open TriplingOneFamilySparseRequests OneFamilyChainEndToEnd

/-- The oriented one-way gate on every surviving request of `rays`. -/
def TowardSource (rays : List RequestRay) : Prop :=
  ∀ r ∈ rays, ∀ t,
    drops (source r t) (Nat.size (source r t)) (source r t) = false →
    (ReachesOne (parent r t) ∨ ReachesOne (9 * parent r t - 1)) → ReachesOne (source r t)

/-- Every request that `TowardSource` constrains has its parent in the sparse set. -/
theorem parent_mem_sparse {rays : List RequestRay} {K : ℕ} (bounds : RayBounds rays K)
    {r : RequestRay} (mem : r ∈ rays) (t : ℕ)
    (survives : drops (source r t) (Nat.size (source r t)) (source r t) = false) :
    sparse Nat.size rays (parent r t) = true := by
  obtain ⟨stride, each⟩ := bounds r mem
  obtain ⟨_, profile, _⟩ := each t
  exact sparse_of_request mem stride profile survives

/-- On the paper's rays the parent lies in `TriplingMersenneSupport.S`. -/
theorem parent_mem_S {r : RequestRay} (mem : r ∈ TriplingMersenneSupport.paperRequests) (t : ℕ)
    (survives : drops (source r t) (Nat.size (source r t)) (source r t) = false) :
    TriplingMersenneSupport.S (parent r t) :=
  parent_mem_sparse OneFamilyPaperRequestBounds.paper_ray_bounds mem t survives

/-- **Oriented sparse criterion.** For any ray list with a source rule, the one-way gates toward
the source give the conjecture. -/
theorem reachesOne_of_towardSource {rays : List RequestRay} (rule : SourceRule rays)
    (h : TowardSource rays) : ∀ n, 0 < n → ReachesOne n := by
  have hp : ∀ x, ReachesOne x ↔ ReachesOne (shortcutStep x) := reachesOne_shortcut_invariant
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    rcases Nat.lt_or_ge n 2 with h1 | h2
    · have : n = 1 := by omega
      subst this
      exact reachesOne_one
    · cases test : drops n (Nat.size n) n with
      | true =>
        obtain ⟨y, py, lt, lab⟩ := drops_sound hp n _ _ test
        exact lab.mpr (ih y lt py)
      | false =>
        by_contra hbad
        have gates : ∀ r ∈ rays, ∀ t, source r t = n →
            Q ReachesOne (parent r t) := by
          intro r mem t src
          have survives : drops (source r t) (Nat.size (source r t)) (source r t) = false := by
            rw [src]
            exact test
          have hnone : ¬(ReachesOne (parent r t) ∨ ReachesOne (9 * parent r t - 1)) :=
            fun hor => hbad (src ▸ h r mem t survives hor)
          exact ⟨fun hb => absurd (Or.inl hb) hnone, fun hu => absurd (Or.inr hu) hnone⟩
        obtain ⟨y, py, lt, lab⟩ :=
          rule ReachesOne hp n (by omega) gates
        exact hbad (lab.mpr (ih y lt py))

/-- Conversely the conjecture gives every oriented gate, on any bounded ray list. -/
theorem towardSource_of_reachesOne {rays : List RequestRay} {K : ℕ} (bounds : RayBounds rays K)
    (h : ∀ n, 0 < n → ReachesOne n) : TowardSource rays := by
  intro r mem t _ _
  obtain ⟨_, each⟩ := bounds r mem
  obtain ⟨_, _, cheap⟩ := each t
  refine h _ (Nat.pos_of_ne_zero fun h0 => ?_)
  rw [h0, Nat.mul_zero] at cheap
  exact Nat.not_lt_zero _ cheap

/-- **Given `Root`, the conjecture is equivalent to the oriented one-way gates on the paper's
requests.** `OneFamilyPaperSourceRule.paperRoot` is a landed proof of `Root`. -/
theorem collatz_iff_towardSource (root : Root) :
    (∀ n, 0 < n → ReachesOne n) ↔ TowardSource TriplingMersenneSupport.paperRequests :=
  ⟨towardSource_of_reachesOne OneFamilyPaperRequestBounds.paper_ray_bounds,
    reachesOne_of_towardSource (OneFamilyPaperSourceAdapter.sourceRule_of_paperRoot root)⟩

/-! ### The orientation on one request -/

/-- If the source joins the upper arm, the oriented gate is the forward comparison. -/
theorem gate_iff_forward {s B : ℕ} (hlink : ReachesOne s ↔ ReachesOne (9 * B - 1)) :
    ((ReachesOne B ∨ ReachesOne (9 * B - 1)) → ReachesOne s) ↔
      (ReachesOne B → ReachesOne (9 * B - 1)) := by
  rw [hlink]
  constructor
  · intro h hb
    exact h (Or.inl hb)
  · rintro h (hb | hu)
    · exact h hb
    · exact hu

/-- If the source joins the lower arm, the oriented gate is the backward comparison. -/
theorem gate_iff_backward {s B : ℕ} (hlink : ReachesOne s ↔ ReachesOne B) :
    ((ReachesOne B ∨ ReachesOne (9 * B - 1)) → ReachesOne s) ↔
      (ReachesOne (9 * B - 1) → ReachesOne B) := by
  rw [hlink]
  constructor
  · intro h hu
    exact h (Or.inr hu)
  · rintro h (hb | hu)
    · exact hb
    · exact h hu

private theorem link_step {x y : ℕ} (h : shortcutStep x = y) : ReachesOne x ↔ ReachesOne y := by
  rw [← h]
  exact reachesOne_shortcut_invariant x

/-- Ray 0 `(615,576,154,144)`: two shortcut steps take the source to the upper arm. -/
theorem ray0_link (t : ℕ) :
    ReachesOne (615 + 576 * t) ↔ ReachesOne (9 * (154 + 144 * t) - 1) := by
  have h1 : shortcutStep (615 + 576 * t) = 923 + 864 * t := by
    rw [shortcutStep_of_mod_two_eq_one (by omega)]
    omega
  have h2 : shortcutStep (923 + 864 * t) = 9 * (154 + 144 * t) - 1 := by
    rw [shortcutStep_of_mod_two_eq_one (by omega)]
    omega
  exact (link_step h1).trans (link_step h2)

/-- Ray 1, the Mersenne ray `(12799,6912,136522,73728)`: five shortcut steps take the lower
arm to the source. -/
theorem ray1_link (t : ℕ) :
    ReachesOne (12799 + 6912 * t) ↔ ReachesOne (136522 + 73728 * t) := by
  have h1 : shortcutStep (136522 + 73728 * t) = 68261 + 36864 * t := by
    rw [shortcutStep_of_mod_two_eq_zero (by omega)]
    omega
  have h2 : shortcutStep (68261 + 36864 * t) = 102392 + 55296 * t := by
    rw [shortcutStep_of_mod_two_eq_one (by omega)]
    omega
  have h3 : shortcutStep (102392 + 55296 * t) = 51196 + 27648 * t := by
    rw [shortcutStep_of_mod_two_eq_zero (by omega)]
    omega
  have h4 : shortcutStep (51196 + 27648 * t) = 25598 + 13824 * t := by
    rw [shortcutStep_of_mod_two_eq_zero (by omega)]
    omega
  have h5 : shortcutStep (25598 + 13824 * t) = 12799 + 6912 * t := by
    rw [shortcutStep_of_mod_two_eq_zero (by omega)]
    omega
  exact ((link_step h1).trans ((link_step h2).trans ((link_step h3).trans
    ((link_step h4).trans (link_step h5))))).symm

/-- On ray 0 the oriented gate is the forward comparison. -/
theorem ray0_gate_iff (t : ℕ) :
    ((ReachesOne (154 + 144 * t) ∨ ReachesOne (9 * (154 + 144 * t) - 1)) →
        ReachesOne (615 + 576 * t)) ↔
      (ReachesOne (154 + 144 * t) → ReachesOne (9 * (154 + 144 * t) - 1)) :=
  gate_iff_forward (ray0_link t)

/-- On the Mersenne ray the oriented gate is the backward comparison. -/
theorem ray1_gate_iff (t : ℕ) :
    ((ReachesOne (136522 + 73728 * t) ∨ ReachesOne (9 * (136522 + 73728 * t) - 1)) →
        ReachesOne (12799 + 6912 * t)) ↔
      (ReachesOne (9 * (136522 + 73728 * t) - 1) → ReachesOne (136522 + 73728 * t)) :=
  gate_iff_backward (ray1_link t)

#print axioms parent_mem_sparse
#print axioms parent_mem_S
#print axioms reachesOne_of_towardSource
#print axioms towardSource_of_reachesOne
#print axioms collatz_iff_towardSource
#print axioms gate_iff_forward
#print axioms gate_iff_backward
#print axioms ray0_link
#print axioms ray1_link
#print axioms ray0_gate_iff
#print axioms ray1_gate_iff

end CollatzConjecture.SparseTowardSource
