import Mathlib.Tactic

/-!
# The eleven-doubling low-root finite replay for post-crest inverse-only routes

This file formalises the finite object of Principia findings `n-f141a2902b`
("Arbitrary inverse runs still fail when the total number of doublings is
bounded") and `n-4e8b5ee8c9`, at the lower-selected clock-three profile
`(g;d,D) = (3;1,3)`, with the doubling cap `M = 11`, residual threshold
`R = 10`, first odd depth `n₀ = 41` and ternary precision `N = 17`.

## What the finite object is

After the first crest the post-crest sites of the small-residual (low-root)
tree are `a * (3/2)^r * X - 1` with `a ∈ {1, 1/2}` and `0 ≤ r < R`.  Write a
site's successor-of-one as `alpha * X + c`, where `alpha` is the slope relative
to `X`.  The two letters of the grammar act by

* `D` (a doubling, `x ↦ 2x`):  `alpha ↦ 2*alpha`, `alpha*X + c ↦ 2*(alpha*X+c) - 1`;
* `I` (an ordinary odd inverse, `x ↦ (2x-1)/3`, legal iff `3 ∣ x+1`):
  `alpha ↦ 2*alpha/3`, `alpha*X + c ↦ (2/3)*(alpha*X+c)`.

At the exact positive ternary specialisation `X = 200` (the class
`X ≡ 200 mod 3^17` of the germ) the successor-of-one of a site is the rational
`alpha*200 + c`.  It is always `3`-integral and its dyadic denominator divides
`2^7`, so the whole replay is integer arithmetic once the successor-of-one is
carried as `shadow = 128 * (alpha*200 + c)`.  A state of the replay is then

* `sNum / sDen`, the slope `alpha` as a reduced fraction of naturals,
* `shadow`, and
* `dUsed`, the number of `D` letters used so far (capped by `dCap = 11`).

Legality of `I` is `3 ∣ shadow`, which is the legality of the physical letter on
every lift in the stabilised class; that identification is the prose
stabilisation argument of `n-f141a2902b` and is NOT proved here.

## What is proved here

`onlyReversePurchase`: over every word of the grammar reachable from any of the
twenty roots (`a ∈ {1, 1/2}`, `0 ≤ r < 10`), with at most eleven `D` letters and
arbitrarily many legal `I` letters in any order, the ONLY price candidate that
sits inside the original budget (slope at most `16/(27*38)` for a 38-interval
endpoint, `16/27` for a direct gate `G`, `16/3` for a reverse gate `R`) is the
reverse gate of slope exactly `16/3` at ternary input `1061`.
`noStrictCandidate`: that one candidate is a tie and not strict, so no endpoint
of the replay pays the strict original wallet.
`reverseCandidateBuysParent` and `reverseCandidateFailsStrictRank`: the gate
that candidate buys is the parent `B = 2*u` itself, so strict `Below` rejects it
even at face price.  The surviving endpoint is `(16*X - 17)/3 = 9*B - 1`, which
is the self-purchase already isolated for the single mixed block by
`Collatz.Community.Ledger.TriplingFace128LowerFork.firstContactReplay`
(findings `n-7544727f35`); the two arithmetic lemmas restate that module's
`reverseCandidateBuysParent` / `reverseCandidateFailsStrictRank` for the shape
`27*u + 7 = 8*X` used by `TriplingClockThreeLowerSelectedFaceRank`, and the
credit for them belongs there.

The search is certified COMPLETE by its own return value: `explore` answers
`false` whenever its fuel runs out, so `explore 40 s = true` says both that the
whole subtree below `s` was visited and that every candidate in it is the
reverse purchase.  The twenty-root walk visits 22586 nodes.  `reach_root` shows
why that is more than the published state count: `I` sends the residual-`r+1`
root to the residual-`r` root, so the roots form two nested chains and the whole
replay is the union of the two subtrees at `r = 9`.  `replayCounts` checks those
two subtrees have 1543 + 2001 = 3544 nodes and
3544 + 383 + 53 = 3980 interval/gate price candidates, the two counts published
in `n-f141a2902b`.  That the 3544 nodes carry 3544 pairwise DISTINCT
`(slope, shadow)` states is checked outside Lean.

This result is NEGATIVE.  It closes a grammar, it does not close the profile.
-/

namespace CollatzConjecture.TriplingElevenDoublingLowRootReplay

set_option maxRecDepth 4000000

/-- Total doubling cap `M` of findings `n-f141a2902b`. -/
def dCap : Nat := 11

/-- The successor-of-one is carried as `128 *` its exact value at `X = 200`. -/
def shadowScale : Nat := 128

/-- A state of the low-root replay. -/
structure St where
  /-- numerator of the reduced slope relative to `X`. -/
  sNum : Nat
  /-- denominator of the reduced slope relative to `X`. -/
  sDen : Nat
  /-- `128 *` the successor-of-one of the site at the specialisation `X = 200`. -/
  shadow : Nat
  /-- number of `D` letters already used. -/
  dUsed : Nat
deriving DecidableEq

/-- A price candidate found in the replay. `kind` is `0` for a 38-interval
endpoint, `1` for a direct gate `G`, `2` for a reverse gate `R`; `strict` says
whether the slope is strictly inside the original wallet. -/
structure Hit where
  /-- `0` interval endpoint, `1` direct gate `G`, `2` reverse gate `R`. -/
  kind : Nat
  /-- `true` iff the slope is STRICTLY inside the original budget. -/
  strict : Bool
  /-- numerator of the reduced slope. -/
  sNum : Nat
  /-- denominator of the reduced slope. -/
  sDen : Nat
  /-- `128 *` the successor-of-one at `X = 200`. -/
  shadow : Nat
deriving DecidableEq

/-- The root of the low-root tree with scale `a = s2/2` and residual `r`:
slope `a*(3/2)^r`, successor-of-one `200*a*(3/2)^r`. -/
def root (s2 r : Nat) : St := ⟨3 ^ r, 2 ^ (r + 1) / s2, 25600 * s2 * 3 ^ r / 2 ^ (r + 1), 0⟩

/-- `I` is legal exactly when the stabilised ternary shadow is divisible by 3. -/
def legalI (s : St) : Bool := s.shadow % 3 == 0

/-- One doubling. -/
def stepD (s : St) : St :=
  if s.sDen % 2 = 0 then ⟨s.sNum, s.sDen / 2, 2 * s.shadow - shadowScale, s.dUsed + 1⟩
  else ⟨2 * s.sNum, s.sDen, 2 * s.shadow - shadowScale, s.dUsed + 1⟩

/-- One ordinary odd inverse. -/
def stepI (s : St) : St :=
  let n : Nat := if s.sDen % 2 = 0 then s.sNum else 2 * s.sNum
  let d : Nat := if s.sDen % 2 = 0 then s.sDen / 2 else s.sDen
  if n % 3 = 0 then ⟨n / 3, d, 2 * s.shadow / 3, s.dUsed⟩
  else ⟨n, 3 * d, 2 * s.shadow / 3, s.dUsed⟩

/-- The price candidates at one state. The budget slope is `b = 16/27`; the
38-interval endpoint needs `L ≤ b/38`, a direct gate `L ≤ b`, a reverse gate
`L ≤ 9b = 16/3`. The ternary guards are `shadow/128 - 1 > 0` for the interval,
`≡ 1 mod 9` for `G` and `≡ 8 mod 81` for `R`, written on `shadow` itself
(`128` is invertible modulo every power of three). -/
def hitsAt (s : St) : List Hit :=
  (if s.sNum * (27 * 38) ≤ 16 * s.sDen ∧ shadowScale < s.shadow then
      [(⟨0, decide (s.sNum * (27 * 38) < 16 * s.sDen), s.sNum, s.sDen, s.shadow⟩ : Hit)]
    else []) ++
  (if s.sNum * 27 ≤ 16 * s.sDen ∧ s.shadow % 9 = 4 then
      [(⟨1, decide (s.sNum * 27 < 16 * s.sDen), s.sNum, s.sDen, s.shadow⟩ : Hit)]
    else []) ++
  (if s.sNum * 3 ≤ 16 * s.sDen ∧ s.shadow % 81 = 18 then
      [(⟨2, decide (s.sNum * 3 < 16 * s.sDen), s.sNum, s.sDen, s.shadow⟩ : Hit)]
    else [])

/-- The reverse self-purchase: slope `16/3`, successor-of-one `1062` at
`X = 200`, i.e. the endpoint `1061 = (16*200 - 17)/3`. It is not strict. -/
def reversePurchase : Hit := ⟨2, false, 16, 3, 135936⟩

/-- No price candidate can pass even the loosest cap once the reverse cap fails. -/
theorem hitsAt_of_capFail {s : St} (h : ¬ s.sNum * 3 ≤ 16 * s.sDen) : hitsAt s = [] := by
  have k0 : ¬ (s.sNum * (27 * 38) ≤ 16 * s.sDen ∧ shadowScale < s.shadow) := by
    rintro ⟨hc, -⟩; exact h (by omega)
  have k1 : ¬ (s.sNum * 27 ≤ 16 * s.sDen ∧ s.shadow % 9 = 4) := by
    rintro ⟨hc, -⟩; exact h (by omega)
  have k2 : ¬ (s.sNum * 3 ≤ 16 * s.sDen ∧ s.shadow % 81 = 18) := by
    rintro ⟨hc, -⟩; exact h hc
  simp only [hitsAt, if_neg k0, if_neg k1, if_neg k2, List.append_nil]

/-- Every candidate at a state is the reverse self-purchase. The reverse cap is
checked first so that the overwhelming majority of nodes cost one multiplication. -/
def nodeClean (s : St) : Bool :=
  if s.sNum * 3 ≤ 16 * s.sDen then (hitsAt s).all (fun x => x == reversePurchase) else true

theorem eq_reversePurchase_of_nodeClean {s : St} (h : nodeClean s = true) {x : Hit}
    (hx : x ∈ hitsAt s) : x = reversePurchase := by
  unfold nodeClean at h
  split at h
  · have h' := List.all_eq_true.mp h x hx
    simpa using h'
  · rename_i hc
    rw [hitsAt_of_capFail hc] at hx
    simp at hx

/-- The fuelled Boolean walk. `explore f s = true` certifies BOTH that the whole
subtree below `s` was explored inside the fuel `f` (running out returns `false`)
AND that every price candidate in that subtree is the reverse self-purchase. -/
def explore : Nat → St → Bool
  | 0, _ => false
  | f + 1, s =>
    nodeClean s
      && (bif legalI s then explore f (stepI s) else true)
      && (bif decide (s.dUsed < dCap) then explore f (stepD s) else true)

/-- One legal move of the post-crest inverse-only grammar, in head form. -/
inductive Reach : St → St → Prop
  /-- the empty word. -/
  | refl (s : St) : Reach s s
  /-- prepend a legal ordinary odd inverse. -/
  | byI {s t : St} (hl : legalI s = true) (h : Reach (stepI s) t) : Reach s t
  /-- prepend a doubling, inside the budget of eleven. -/
  | byD {s t : St} (hd : s.dUsed < dCap) (h : Reach (stepD s) t) : Reach s t

private theorem explore_zero (s : St) : explore 0 s = false := rfl

private theorem explore_pos {f : Nat} {s : St} (h : explore f s = true) : ∃ g, f = g + 1 := by
  cases f with
  | zero => rw [explore_zero] at h; exact absurd h (by simp)
  | succ g => exact ⟨g, rfl⟩

private theorem explore_succ {f : Nat} {s : St} (h : explore (f + 1) s = true) :
    nodeClean s = true ∧
      (legalI s = true → explore f (stepI s) = true) ∧
      (s.dUsed < dCap → explore f (stepD s) = true) := by
  rw [explore, Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨h1, ?_, ?_⟩
  · intro hl; rwa [hl, cond_true] at h2
  · intro hd; rwa [decide_eq_true hd, cond_true] at h3

/-- Soundness of the walk: a `true` verdict at `s` transfers to every state the
grammar reaches from `s`, with no bound on the word length. -/
theorem nodeClean_of_reach {s t : St} (hr : Reach s t) :
    ∀ {f : Nat}, explore f s = true → nodeClean t = true := by
  induction hr with
  | refl s => intro f h; obtain ⟨g, rfl⟩ := explore_pos h; exact (explore_succ h).1
  | byI hl _ ih => intro f h; obtain ⟨g, rfl⟩ := explore_pos h; exact ih ((explore_succ h).2.1 hl)
  | byD hd _ ih => intro f h; obtain ⟨g, rfl⟩ := explore_pos h; exact ih ((explore_succ h).2.2 hd)

/-- The kernel computation: the whole replay, from all twenty roots. -/
theorem rootsClean : ∀ s2 ∈ [1, 2], ∀ r < 10, explore 40 (root s2 r) = true := by
  decide +kernel

/-- **Main result.** In the eleven-doubling low-root replay of the
lower-selected clock-three `(3;1,3)` germ, every price candidate inside the
original budget, at every state reachable from every root by any word with at
most eleven `D` letters and arbitrarily many legal `I` letters in any order, is
the reverse self-purchase of slope `16/3` at ternary input `1061`. -/
theorem onlyReversePurchase {s2 r : Nat} (hs2 : s2 = 1 ∨ s2 = 2) (hr : r < 10)
    {t : St} (hreach : Reach (root s2 r) t) {x : Hit} (hx : x ∈ hitsAt t) :
    x = reversePurchase := by
  have hmem : s2 ∈ [1, 2] := by rcases hs2 with rfl | rfl <;> simp
  exact eq_reversePurchase_of_nodeClean
    (nodeClean_of_reach hreach (rootsClean s2 hmem r hr)) hx

/-- No endpoint of the replay pays the STRICT original wallet: the one
candidate inside the budget is a tie. -/
theorem noStrictCandidate {s2 r : Nat} (hs2 : s2 = 1 ∨ s2 = 2) (hr : r < 10)
    {t : St} (hreach : Reach (root s2 r) t) {x : Hit} (hx : x ∈ hitsAt t) :
    x.strict = false := by
  rw [onlyReversePurchase hs2 hr hreach hx]
  decide

/-- The replay is not vacuous: the tie really occurs, at the word `D D D I`
from the root `a = 1`, `r = 0`. -/
theorem reversePurchaseReachable :
    Reach (root 2 0) (stepI (stepD (stepD (stepD (root 2 0))))) :=
  Reach.byD (by decide) (Reach.byD (by decide) (Reach.byD (by decide)
    (Reach.byI (by decide) (Reach.refl _))))

theorem reversePurchaseOccurs :
    hitsAt (stepI (stepD (stepD (stepD (root 2 0))))) = [reversePurchase] := by decide

/-- The surviving slope and shadow are exactly the endpoint `(16*X - 17)/3` at
the specialisation `X = 200`: `3 * 1061 + 17 = 16 * 200`. -/
theorem reversePurchaseIsNineBMinusOne :
    reversePurchase.sNum = 16 ∧ reversePurchase.sDen = 3 ∧
      3 * (reversePurchase.shadow / shadowScale - 1) + 17 = 16 * 200 := by decide

/-- The gate the surviving candidate buys is the parent `B = 2*u` itself.
Shape of the lower-selected `(3;1,3)` germ: `27*u + 7 = 8*X` with `B = 2*u`;
the candidate endpoint is `y` with `3*y + 17 = 16*X`, and the gate it buys is
`c` with `y + 1 = 9*c`.  Restated from
`Collatz.Community.Ledger.TriplingFace128LowerFork.reverseCandidateBuysParent`,
whose author owns it. -/
theorem reverseCandidateBuysParent {X u y c : Nat}
    (shape : 27 * u + 7 = 8 * X) (line : 3 * y + 17 = 16 * X) (gate : y + 1 = 9 * c) :
    c = 2 * u ∧ ¬ c < 2 * u := by omega

/-- Hence strict `Below` rejects the surviving candidate for every rank `W`,
even at face price. -/
theorem reverseCandidateFailsStrictRank {W : Nat → Nat} {X u y c : Nat}
    (shape : 27 * u + 7 = 8 * X) (line : 3 * y + 17 = 16 * X) (gate : y + 1 = 9 * c) :
    ¬ W c < W (2 * u) := by
  rw [(reverseCandidateBuysParent shape line gate).1]
  exact Nat.lt_irrefl _

/-! ## Why 22586 nodes carry only 3544 states

`I` sends the residual-`r+1` root to the residual-`r` root, so the twenty roots
form two nested chains and the whole replay is the union of the two subtrees at
`r = 9`.  Those two subtrees have 1543 and 2001 nodes, which is where the
published 3544 low-shadow states come from, and their price counts are
3544 interval + 383 direct + 53 reverse = 3980, the published price count.
That the 3544 nodes carry 3544 PAIRWISE DISTINCT `(slope, shadow)` states is
checked outside Lean; what is kernel-checked below is the node count and the
residue-eligible counts. -/

private def iterI : Nat → St → St
  | 0, s => s
  | n + 1, s => iterI n (stepI s)

theorem Reach.trans {a b c : St} (h1 : Reach a b) : Reach b c → Reach a c := by
  induction h1 with
  | refl => exact id
  | byI hl _ ih => exact fun h2 => Reach.byI hl (ih h2)
  | byD hd _ ih => exact fun h2 => Reach.byD hd (ih h2)

private theorem reach_iterI (n : Nat) (s : St) (h : ∀ i < n, legalI (iterI i s) = true) :
    Reach s (iterI n s) := by
  induction n generalizing s with
  | zero => exact Reach.refl _
  | succ n ih =>
      exact Reach.byI (h 0 (by omega)) (ih (stepI s) (fun i hi => h (i + 1) (by omega)))

private theorem iterI_root : ∀ s2 ∈ [1, 2], ∀ r < 10,
    iterI (9 - r) (root s2 9) = root s2 r ∧
      ∀ i < 9 - r, legalI (iterI i (root s2 9)) = true := by
  decide +kernel

/-- Every root of the replay is reached from the maximal-residual root of its
own scale by a run of ordinary odd inverses. -/
theorem reach_root {s2 : Nat} (hs2 : s2 ∈ [1, 2]) {r : Nat} (hr : r < 10) :
    Reach (root s2 9) (root s2 r) := by
  obtain ⟨he, hl⟩ := iterI_root s2 hs2 r hr
  exact he ▸ reach_iterI (9 - r) (root s2 9) hl

/-- Hence the whole replay lives in the two subtrees at `r = 9`. -/
theorem reach_from_maximal {s2 : Nat} (hs2 : s2 ∈ [1, 2]) {r : Nat} (hr : r < 10) {t : St}
    (h : Reach (root s2 r) t) : Reach (root s2 9) t :=
  (reach_root hs2 hr).trans h

/-- Node count and price-candidate counts of one subtree. -/
structure Census where
  /-- number of nodes visited. -/
  nodes : Nat
  /-- nodes whose endpoint is a positive 38-interval candidate. -/
  interval : Nat
  /-- nodes admitting a direct gate `G` by its ternary residue. -/
  direct : Nat
  /-- nodes admitting a reverse gate `R` by its ternary residue. -/
  reverse : Nat
deriving DecidableEq

private def censusAt (s : St) : Census :=
  ⟨1, if shadowScale < s.shadow then 1 else 0, if s.shadow % 9 = 4 then 1 else 0,
    if s.shadow % 81 = 18 then 1 else 0⟩

private def Census.add (a b : Census) : Census :=
  ⟨a.nodes + b.nodes, a.interval + b.interval, a.direct + b.direct, a.reverse + b.reverse⟩

/-- The same fuelled walk, counting instead of judging. `none` again means the
fuel ran out, so a `some` answer certifies a complete traversal. -/
private def census : Nat → St → Option Census
  | 0, _ => none
  | f + 1, s =>
    (bif legalI s then census f (stepI s) else some ⟨0, 0, 0, 0⟩).bind fun a =>
      (bif decide (s.dUsed < dCap) then census f (stepD s) else some ⟨0, 0, 0, 0⟩).map fun b =>
        (censusAt s).add (a.add b)

theorem censusLowerScale : census 40 (root 1 9) = some ⟨1543, 1543, 164, 25⟩ := by decide +kernel

theorem censusUpperScale : census 40 (root 2 9) = some ⟨2001, 2001, 219, 28⟩ := by decide +kernel

/-- The published counts: 3544 nodes in the two maximal subtrees and
3544 + 383 + 53 = 3980 interval/gate price candidates on them. -/
theorem replayCounts :
    ∃ a b : Census, census 40 (root 1 9) = some a ∧ census 40 (root 2 9) = some b ∧
      a.nodes + b.nodes = 3544 ∧
      (a.interval + b.interval) + ((a.direct + b.direct) + (a.reverse + b.reverse)) = 3980 :=
  ⟨⟨1543, 1543, 164, 25⟩, ⟨2001, 2001, 219, 28⟩, censusLowerScale, censusUpperScale,
    by decide, by decide⟩

#print axioms rootsClean
#print axioms reach_root
#print axioms reach_from_maximal
#print axioms censusLowerScale
#print axioms censusUpperScale
#print axioms replayCounts
#print axioms onlyReversePurchase
#print axioms noStrictCandidate
#print axioms reversePurchaseReachable
#print axioms reversePurchaseOccurs
#print axioms reversePurchaseIsNineBMinusOne
#print axioms reverseCandidateBuysParent
#print axioms reverseCandidateFailsStrictRank

end CollatzConjecture.TriplingElevenDoublingLowRootReplay
