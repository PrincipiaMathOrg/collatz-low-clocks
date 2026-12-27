import Mathlib.Tactic

-- P=ReachesOne-only escape from payable_iff, staged core
-- (lean-d8a31f37d224).
-- Abstract transfer/meeting lemmas for a ReachesOne predicate,
-- monotonicity of payability in the predicate, an explicit finite
-- countermodel showing restriction to ReachesOne can break a
-- payable equivalence that held for the unrestricted predicate,
-- and the contact-candidate dichotomy (eliminated / not in G /
-- genuinely ReachesOne transfer).
-- NOT established: the concrete F and G-intersection family,
-- price at the actual buyer, accepts/two-gate/r2 identification
-- for the guarded Remaining comparison, or that 64B buys strict
-- gain at Row314ResidualBuyerRank.rank.
-- Collatz not proved; noDivergentOrbit/noNontrivialCycle remain open.

namespace CollatzConjecture.ReachesOneEscapeCore

/-- Abstract reaches-one predicate for a step function `f`. -/
def ReachesOne (f : ℕ → ℕ) (x : ℕ) : Prop := ∃ n, f^[n] x = 1

theorem reachesOne_one (f : ℕ → ℕ) : ReachesOne f 1 := ⟨0, rfl⟩

theorem reachesOne_of_step {f : ℕ → ℕ} {x : ℕ}
    (h : ReachesOne f (f x)) : ReachesOne f x := by
  obtain ⟨n, hn⟩ := h
  exact ⟨n + 1, by rw [Function.iterate_succ_apply]; exact hn⟩

theorem reachesOne_step {f : ℕ → ℕ} {x : ℕ}
    (h : ReachesOne f x) (hx : x ≠ 1) : ReachesOne f (f x) := by
  obtain ⟨n, hn⟩ := h
  cases n with
  | zero => exact absurd hn hx
  | succ n =>
      refine ⟨n, ?_⟩
      rw [Function.iterate_succ_apply] at hn
      exact hn

/-- Meeting transfer: if an iterate of `x` equals an iterate of
    `y` and `y` reaches one, so does `x`.  In particular both arms
    meeting at `1` gives a path for each arm. -/
theorem reachesOne_of_meeting {f : ℕ → ℕ} {x y : ℕ} {m n : ℕ}
    (hf1 : f 1 = 1)
    (hmeet : f^[m] x = f^[n] y) (hy : ReachesOne f y) :
    ReachesOne f x := by
  obtain ⟨k, hk⟩ := hy
  refine ⟨m + k, ?_⟩
  have h1 : ∀ j, f^[j] 1 = 1 := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih => rw [Function.iterate_succ_apply', ih, hf1]
  calc f^[m + k] x = f^[k] (f^[m] x) := by rw [Nat.add_comm m k]; exact Function.iterate_add_apply f k m x
    _ = f^[k] (f^[n] y) := by rw [hmeet]
    _ = f^[n] (f^[k] y) := by
        rw [← Function.iterate_add_apply, ← Function.iterate_add_apply,
          Nat.add_comm k n]
    _ = 1 := by rw [hk]; exact h1 n

theorem reachesOne_of_both_meet_one {f : ℕ → ℕ} {x y : ℕ} {m n : ℕ}
    (hx : f^[m] x = 1) (hy : f^[n] y = 1) :
    ReachesOne f x ∧ ReachesOne f y := ⟨⟨m, hx⟩, ⟨n, hy⟩⟩

/-- Abstract payability at predicate `P` and price function. -/
def Payable (P : ℕ → Prop) (price : ℕ → ℕ) (x : ℕ) : Prop :=
  ∃ y, P y ∧ price y < price x

theorem payable_mono {P Q : ℕ → Prop} {price : ℕ → ℕ} {x : ℕ}
    (hPQ : ∀ y, P y → Q y) (h : Payable P price x) :
    Payable Q price x := by
  obtain ⟨y, hy, hlt⟩ := h
  exact ⟨y, hPQ y hy, hlt⟩

/-- Restricting to ReachesOne can only lose payability. -/
theorem payable_reachesOne_imp_unrestricted {f : ℕ → ℕ}
    {price : ℕ → ℕ} {x : ℕ}
    (h : Payable (ReachesOne f) price x) :
    Payable (fun _ => True) price x :=
  payable_mono (fun _ _ => trivial) h

/-- Explicit countermodel: with `f = id`, ReachesOne holds only at
    `1`; at the price below, `2` is payable for the unrestricted
    predicate (via `3`) but not for ReachesOne (only `1`, priced
    above `2`).  Hence a payable equivalence for the unrestricted
    predicate does not formally restrict to ReachesOne. -/
def counterPrice : ℕ → ℕ := fun x => if x = 1 then 5 else if x = 3 then 0 else x

theorem reachesOne_id_iff {x : ℕ} : ReachesOne id x ↔ x = 1 := by
  constructor
  · rintro ⟨n, hn⟩
    simpa using hn
  · intro h; rw [h]; exact reachesOne_one id

theorem restriction_breaks_payable :
    Payable (fun _ => True) counterPrice 2 ∧
    ¬ Payable (ReachesOne id) counterPrice 2 := by
  constructor
  · exact ⟨3, trivial, by decide⟩
  · rintro ⟨y, hy, hlt⟩
    rw [reachesOne_id_iff] at hy
    subst hy
    norm_num [counterPrice] at hlt

/-- Contact-candidate dichotomy: every candidate in a uniform
    family is either not in `G` (eliminated), or in `G` with a
    genuine ReachesOne transfer witness.  The three named routes
    (accepts / two-gate / r2) enter as explicit hypotheses. -/
theorem contact_dichotomy {f : ℕ → ℕ} {G : ℕ → Prop}
    {candidate : ℕ → ℕ} {price : ℕ → ℕ}
    (hroute : ∀ z, G (candidate z) →
      Payable (ReachesOne f) price (candidate z)) :
    ∀ z, ¬ G (candidate z) ∨
      (G (candidate z) ∧ Payable (ReachesOne f) price (candidate z)) := by
  intro z
  by_cases hz : G (candidate z)
  · exact Or.inr ⟨hz, hroute z hz⟩
  · exact Or.inl hz

/-- If every G-candidate is eliminated by one of the three routes,
    no candidate is both in G and ReachesOne-payable at a price
    that the elimination bounds below. -/
theorem no_escape_of_eliminated {f : ℕ → ℕ} {G : ℕ → Prop}
    {candidate : ℕ → ℕ} {price : ℕ → ℕ} {bound : ℕ}
    (helim : ∀ z, G (candidate z) → bound ≤ price (candidate z))
    (hprice : ∀ z, price (candidate z) < bound) :
    ∀ z, ¬ G (candidate z) := by
  intro z hz
  exact absurd (helim z hz) (not_le_of_gt (hprice z))

/-- Strict gain arithmetic form: a transfer priced strictly below
    the buyer price, with the 64B factor kept explicit. -/
theorem strict_gain_of_transfer {price buyer : ℕ}
    (h : price < buyer) : 64 * price < 64 * buyer :=
  by omega

end CollatzConjecture.ReachesOneEscapeCore
