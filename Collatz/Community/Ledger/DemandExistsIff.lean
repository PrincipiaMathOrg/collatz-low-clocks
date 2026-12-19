import Mathlib

/-! `demand_exists_iff` abstract interface (delegate
lean-365b55fd1819).

Concrete statement: `(∃ h, PowerReleasedFrontier.Demand h) ↔
(∃ h, Row314ResidualBuyerRank.Source h)`, recording that the
released price has a demand exactly when the original Source set
is non-empty, so repricing alone is not net elimination (audit
n-c4844419d2). The concrete proof compiles alone sorry-free but
its Community landing is blocked by the Ledger/Community
duplicate-environment clash in the PowerReleasedFrontier import
chain (n-986aca1e33).

Here `Demand`, `Source` and the two `Active` predicates are
explicit variables and the three concrete inputs enter as
hypotheses with exactly the shapes used in the concrete proof:

* `exact_demand` side: Demand exists iff some released-price
  Active exists;
* `active_exists_congr`: released-price Active exists iff
  original-price Active exists (price-free);
* `exact_source` side: Source exists iff some original-price
  Active exists.

What remains unproved / to identify concretely: instantiating
these predicates and discharging the three hypotheses from
`PowerReleasedFrontier.exact_demand`, `PriceFreeActive.
active_exists_congr` and `PowerDirectMatch.exact_source`, once
the import clash is resolved. This proves no link of
`open_steps_iff` by itself; neither open step is proved. -/

namespace CollatzConjecture.DemandExistsIff

variable {Demand Source ActiveReleased ActiveOriginal : ℕ → Prop}

/-- Demand exists iff Source exists, from the exact-demand,
price-free Active congruence, and exact-source inputs. -/
theorem demand_exists_iff
    (hexact_demand : (∃ h, Demand h) ↔ ∃ d, ActiveReleased d)
    (hcongr : (∃ d, ActiveReleased d) ↔ ∃ b, ActiveOriginal b)
    (hexact_source : (∃ h, Source h) ↔ ∃ b, ActiveOriginal b) :
    (∃ h, Demand h) ↔ (∃ h, Source h) :=
  hexact_demand.trans (hcongr.trans hexact_source.symm)

/-- Contrapositive form: no Source implies no Demand (repricing
creates no demand from an empty Source set), and conversely. -/
theorem no_demand_iff_no_source
    (hexact_demand : (∃ h, Demand h) ↔ ∃ d, ActiveReleased d)
    (hcongr : (∃ d, ActiveReleased d) ↔ ∃ b, ActiveOriginal b)
    (hexact_source : (∃ h, Source h) ↔ ∃ b, ActiveOriginal b) :
    (¬ ∃ h, Demand h) ↔ (¬ ∃ h, Source h) :=
  not_congr (demand_exists_iff hexact_demand hcongr hexact_source)

/-- Pointwise emptiness transfer: if no height is a Source then
no height is a Demand. -/
theorem no_demand_of_no_source
    (hexact_demand : (∃ h, Demand h) ↔ ∃ d, ActiveReleased d)
    (hcongr : (∃ d, ActiveReleased d) ↔ ∃ b, ActiveOriginal b)
    (hexact_source : (∃ h, Source h) ↔ ∃ b, ActiveOriginal b)
    (hsource : ∀ h, ¬ Source h) (h : ℕ) : ¬ Demand h := by
  intro hd
  obtain ⟨h', hs⟩ := (demand_exists_iff hexact_demand hcongr
    hexact_source).mp ⟨h, hd⟩
  exact hsource h' hs

end CollatzConjecture.DemandExistsIff
