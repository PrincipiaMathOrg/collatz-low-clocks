import Collatz.Community.Ledger.DonorPriceCompression
import Collatz.Community.Ledger.Row314CircuitFrontier
import Collatz.Community.Ledger.FifthUniversalPrice

/-! # Each eligible nonrepresentative is priced at its component minimum plus one

Part lean-74c63d4e5596. On the genuine `W = Row314BuyerFootprints.weight L`, fix a protected base `C`.

* `rep L x`: for eligible `x`, the unique `R x` with `Link x (R x)` and `Representative L (R x)`
  (`Row314TransferComponents.exists_unique`). It is selected noncomputably, since two-arm meets need
  not be decidable; `rep` is a proven natural-valued choice, not an effective algorithm.
* `Marked C L x := C ≤ x ∧ Eligible x ∧ ¬Representative L x`, and
  `V C L = DonorPriceCompression.price (Marked C L) (rep L) W`, so `V x = W (R x) + 1` on marks and
  `V = W` elsewhere.
* `cheaper`: at a mark, `W (R x) < W x` (representative minimality, plus `x ≠ R x` and
  `Row314OrientedBook.weight_injective`). `eligible`: `R x` is positive and `≡ 1 (mod 9)`.
  `transport`: `Row314H2PortBank.transport` buys `x` from `R x`.
* `V_le`: `V ≤ W`. `V_rep`: `V (R x) = W (R x)`. `V_marked`: `V x = W (R x) + 1` on marks.
* `uniform`: `Uniform W x ↔ Uniform V x` at EVERY `x`. `below_off`: identical Below at every
  unmarked `x`, in particular at every Representative and every `x < C`.
* `frontier_iff`, `open_steps_iff`: the current `Row314CircuitFrontier` two-height criterion, with
  every original guard kept, holds at `W` iff it holds at `V`. So
  `(NoNontrivialCycle ∧ NoDivergentOrbit) ↔ HeightOneV ∧ HeightTwoV`.
* `fifth`: for the fifth-word `B = FifthCarryAxis.b t`, `D = FifthCarryAxis.d t` and `C ≤ B`: `B`
  is marked, `V B ≤ W D + 1`, and `11352 * V B < W B`. `D` need not be the cheapest representative.
-/

namespace CollatzConjecture.Row314RepresentativeCompression
open Row314TransferComponents (Representative)
open Row314OrientedBook (Eligible)
open Row314H2PortBank (Link)
open Row314BuyerFootprints (weight)
open Row314TariffBottom (parent Goal)
open Row314TwoFamilyIndependentFootprints (Shield)
open Row314OrientedTransfers (Sources)
open Row314CircuitFrontier (Outstanding)
open TriplingRankWall (Uniform)
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed

set_option exponentiation.threshold 2048
set_option maxRecDepth 40000

/-- The representative of the transfer component of an eligible `x` (`x` itself otherwise). -/
noncomputable def rep (L x : ℕ) : ℕ := by
  classical
  exact if hx : Eligible x then Classical.choose (Row314TransferComponents.exists_unique L hx).exists
    else x

theorem rep_spec {L x : ℕ} (hx : Eligible x) : Link x (rep L x) ∧ Representative L (rep L x) := by
  unfold rep
  rw [dif_pos hx]
  exact Classical.choose_spec (Row314TransferComponents.exists_unique L hx).exists

def Marked (C L x : ℕ) : Prop := C ≤ x ∧ Eligible x ∧ ¬Representative L x

noncomputable instance (C L : ℕ) : DecidablePred (Marked C L) := fun _ => Classical.propDecidable _

noncomputable def V (C L : ℕ) : ℕ → ℕ := DonorPriceCompression.price (Marked C L) (rep L) (weight L)

theorem unit_of_eligible {n : ℕ} (h : Eligible n) : 0 < n ∧ n % 9 = 1 := by
  rcases h with h | ⟨h, _⟩ <;> omega

theorem cheaper (C L : ℕ) : DonorPriceCompression.Cheaper (Marked C L) (rep L) (weight L) := by
  intro x ⟨_, hx, nrep⟩
  obtain ⟨link, r⟩ := rep_spec (L := L) hx
  have le : weight L (rep L x) ≤ weight L x := r.2 x hx (Row314TransferComponents.symm link)
  refine lt_of_le_of_ne le (fun eq => ?_)
  have same : rep L x = x := Row314OrientedBook.weight_injective _ L r.1 hx eq
  exact nrep (same ▸ r)

theorem eligible (C L : ℕ) : DonorPriceCompression.Eligible (Marked C L) (rep L) := by
  intro x ⟨_, hx, _⟩
  exact unit_of_eligible (rep_spec (L := L) hx).2.1

theorem transport (C L : ℕ) : DonorPriceCompression.Transport (Marked C L) (rep L) := by
  intro P inv x ⟨_, hx, _⟩ q
  exact Row314H2PortBank.transport inv (rep_spec (L := L) hx).1 q

theorem V_le (C L x : ℕ) : V C L x ≤ weight L x :=
  DonorPriceCompression.decreases (cheaper C L) x

theorem representative_unmarked {C L x : ℕ} (r : Representative L x) : ¬Marked C L x :=
  fun m => m.2.2 r

theorem small_unmarked {C L x : ℕ} (small : x < C) : ¬Marked C L x :=
  fun m => by have := m.1; omega

theorem V_off {C L x : ℕ} (off : ¬Marked C L x) : V C L x = weight L x := by
  unfold V DonorPriceCompression.price
  rw [if_neg off]

theorem V_marked {C L x : ℕ} (m : Marked C L x) : V C L x = weight L (rep L x) + 1 := by
  unfold V DonorPriceCompression.price
  rw [if_pos m]

theorem V_rep {C L x : ℕ} (hx : Eligible x) : V C L (rep L x) = weight L (rep L x) :=
  V_off (representative_unmarked (rep_spec hx).2)

theorem uniform (C L x : ℕ) : Uniform (weight L) x ↔ Uniform (V C L) x :=
  DonorPriceCompression.uniform (cheaper C L) (eligible C L) (transport C L) x

theorem below_off {C L x : ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (off : ¬Marked C L x) :
    TriplingAgreementBelowWith (weight L) P x ↔ TriplingAgreementBelowWith (V C L) P x :=
  DonorPriceCompression.off_budget (cheaper C L) (eligible C L) (transport C L) inv off

theorem goal_iff {C L h : ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (r : Representative L (parent h)) : Goal (weight L) P h ↔ Goal (V C L) P h := by
  have e := below_off (C := C) inv (representative_unmarked r)
  exact ⟨fun g b => g (e.mpr b), fun g b => g (e.mp b)⟩

/-- The current two-height frontier at the revised rank, with every original guard kept. -/
def HeightOneV (C L : ℕ) (P : ℕ → Prop) : Prop :=
  ∀ h, h%2=0 → Shield (parent h) → Row314BuyerTransfers.Guard L h → Representative L (parent h) →
    ¬Row314Cell28ThreeGates.Whole h → Outstanding L h → Goal (V C L) P h

def HeightTwoV (C L : ℕ) (P : ℕ → Prop) : Prop :=
  ∀ h, h%8=7 → Sources L h → Row314BuyerTransfers.Guard L h → Representative L (parent h) →
    ¬Row314H2Port.Replayed h → ¬Row314Cell28FloorCover.Covered h → Outstanding L h →
    Goal (V C L) P h

theorem frontier_iff {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (C L : ℕ) :
    (Row314CircuitFrontier.HeightOne L P ∧ Row314CircuitFrontier.HeightTwo L P) ↔
      HeightOneV C L P ∧ HeightTwoV C L P := by
  constructor
  · rintro ⟨one, two⟩
    exact ⟨fun h a b c r d e => (goal_iff inv r).mp (one h a b c r d e),
      fun h a b c r d e f => (goal_iff inv r).mp (two h a b c r d e f)⟩
  · rintro ⟨one, two⟩
    exact ⟨fun h a b c r d e => (goal_iff inv r).mpr (one h a b c r d e),
      fun h a b c r d e f => (goal_iff inv r).mpr (two h a b c r d e f)⟩

theorem open_steps_iff {L : ℕ} (big : 2^77<L) (C : ℕ) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ HeightOneV C L ReachesOne ∧ HeightTwoV C L ReachesOne :=
  (Row314CircuitFrontier.open_steps_iff_remaining big).trans (frontier_iff invariant C L)

/-! ## The fifth-word witness -/

theorem fifth_link (t : ℕ) : Link (FifthCarryAxis.b t) (FifthCarryAxis.d t) :=
  Or.inr ⟨⟨42, 0, FifthCarryAxis.lower t⟩, ⟨42, 0, FifthCarryAxis.upper t⟩⟩

theorem fifth {C L t : ℕ} (base : C ≤ FifthCarryAxis.b t) :
    Marked C L (FifthCarryAxis.b t) ∧
      V C L (FifthCarryAxis.b t) ≤ weight L (FifthCarryAxis.d t) + 1 ∧
      11352 * V C L (FifthCarryAxis.b t) < weight L (FifthCarryAxis.b t) := by
  obtain ⟨_, _, _, br, dr, _, _, lo, _⟩ := FifthCarryAxis.source t
  have eb : Eligible (FifthCarryAxis.b t) := Or.inl br
  have ed : Eligible (FifthCarryAxis.d t) := Or.inl dr
  have link := fifth_link t
  obtain ⟨wb, wd, _, _⟩ := FifthUniversalPrice.prices (Row314BuyerFootprints.Allowed L) L t
  have cheap : weight L (FifthCarryAxis.d t) < weight L (FifthCarryAxis.b t) :=
    FifthUniversalPrice.cheaper _ L t
  have notRep : ¬Representative L (FifthCarryAxis.b t) := fun r => by
    have := r.2 _ ed link
    omega
  have m : Marked C L (FifthCarryAxis.b t) := ⟨base, eb, notRep⟩
  obtain ⟨rl, rr⟩ := rep_spec (L := L) eb
  have repLe : weight L (rep L (FifthCarryAxis.b t)) ≤ weight L (FifthCarryAxis.d t) :=
    rr.2 _ ed (Row314TransferComponents.trans (Row314TransferComponents.symm rl) link)
  have vb : V C L (FifthCarryAxis.b t) ≤ weight L (FifthCarryAxis.d t) + 1 := by
    rw [V_marked m]; omega
  refine ⟨m, vb, ?_⟩
  have e30 : (2:ℕ)^30 = 1073741824 := by norm_num
  have wb' : weight L (FifthCarryAxis.b t) = 1073741824 * FifthCarryAxis.b t := by
    rw [← e30]; exact wb
  have wd' : weight L (FifthCarryAxis.d t) = 1073741824 * FifthCarryAxis.d t := by
    rw [← e30]; exact wd
  rw [wd'] at vb
  rw [wb']
  omega

#print axioms cheaper
#print axioms uniform
#print axioms below_off
#print axioms frontier_iff
#print axioms open_steps_iff
#print axioms fifth
end CollatzConjecture.Row314RepresentativeCompression
