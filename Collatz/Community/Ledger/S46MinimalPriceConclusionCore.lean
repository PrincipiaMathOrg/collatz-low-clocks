import Collatz.Community.Ledger.S46MinimalPriceCore

/- S46 minimal secondary price, conclusion slice
   (lean-5ddea903109d), deepening S46MinimalPriceCore:
   the LeastPrice / Protected / Same / Inv / Below
   conclusion at a price-minimal active obstructed
   address, uniqueness of the minimal price, and the
   exact negation of obstruction (an affordable U
   exists -- never a single bad U).
   NOT established: S46 Link/U/Affordable/LeastPrice/
   Protected/Same/Inv/Below identification, Gap A,
   Gap B. Collatz is not proved; remainder released
   open. -/

namespace S46MinimalPriceConclusionCore

open S46MinimalPriceCore

variable {Addr U Pt Price : Type} {V : Addr → ℕ}
  {Active : Addr → Prop} {UOf : U → Prop} {addrOf : U → Addr}
  {Affordable : U → Prop} {LeastPrice : Addr → Price → Prop}
  {Protected : Addr → Price → Pt → Prop}
  {Same : Addr → Pt → Pt → Prop} {Inv : (Pt → Prop) → Prop}
  {Below : (Pt → Prop) → Addr → Prop}

/-- The protected-pair conclusion at the minimizer:
    given the interface that minimality plus
    obstruction yields, for every least price and all
    protected r, s with Same, agreement of every
    invariant predicate below the address, there is a
    minimizer below any given active obstructed
    address carrying that conclusion. -/
theorem minimal_conclusion {b : Addr} (hb : Active b)
    (hob : Obstructed UOf addrOf Affordable b)
    (hinterface : ∀ d : Addr, Active d →
      Obstructed UOf addrOf Affordable d →
      (∀ d' : Addr, Active d' →
        Obstructed UOf addrOf Affordable d' → V d ≤ V d') →
      ∀ p : Price, LeastPrice d p →
        ∀ r s : Pt, Protected d p r → Protected d p s →
          Same d r s → ∀ P : Pt → Prop, Inv P → Below P d →
            (P r ↔ P s)) :
    ∃ d₀ : Addr, Active d₀ ∧ Obstructed UOf addrOf Affordable d₀ ∧
      V d₀ ≤ V b ∧
      ∀ p : Price, LeastPrice d₀ p →
        ∀ r s : Pt, Protected d₀ p r → Protected d₀ p s →
          Same d₀ r s → ∀ P : Pt → Prop, Inv P → Below P d₀ →
            (P r ↔ P s) := by
  obtain ⟨d₀, hact, hob₀, hle, hmin⟩ :=
    exists_minimal (V := V) hb hob
  exact ⟨d₀, hact, hob₀, hle, hinterface d₀ hact hob₀ hmin⟩

/-- Any two price-minimal active obstructed addresses
    have the same price. -/
theorem minimal_price_unique {d₁ d₂ : Addr}
    (h₁act : Active d₁) (h₁ob : Obstructed UOf addrOf Affordable d₁)
    (h₁min : ∀ d : Addr, Active d →
      Obstructed UOf addrOf Affordable d → V d₁ ≤ V d)
    (h₂act : Active d₂) (h₂ob : Obstructed UOf addrOf Affordable d₂)
    (h₂min : ∀ d : Addr, Active d →
      Obstructed UOf addrOf Affordable d → V d₂ ≤ V d) :
    V d₁ = V d₂ :=
  le_antisymm (h₁min d₂ h₂act h₂ob) (h₂min d₁ h₁act h₁ob)

/-- Negation of obstruction is exactly the existence
    of an affordable U at the address. -/
theorem not_obstructed_iff {d : Addr} :
    (¬ Obstructed UOf addrOf Affordable d) ↔
      ∃ u : U, UOf u ∧ addrOf u = d ∧ Affordable u := by
  classical
  constructor
  · intro h
    by_contra hcon
    apply h
    intro u hu haddr haff
    exact hcon ⟨u, hu, haddr, haff⟩
  · rintro ⟨u, hu, haddr, haff⟩ hob
    exact hob u hu haddr haff

/-- If some active obstructed address has price
    strictly below b, the minimizer does too; otherwise
    b itself is price-minimal among active obstructed
    addresses. -/
theorem minimal_lt_or_self_minimal {b : Addr} (hb : Active b)
    (hob : Obstructed UOf addrOf Affordable b) :
    (∃ d₀ : Addr, Active d₀ ∧ Obstructed UOf addrOf Affordable d₀ ∧
        V d₀ < V b ∧
        ∀ d : Addr, Active d → Obstructed UOf addrOf Affordable d →
          V d₀ ≤ V d) ∨
      ∀ d : Addr, Active d → Obstructed UOf addrOf Affordable d →
        V b ≤ V d := by
  obtain ⟨d₀, hact, hob₀, hle, hmin⟩ :=
    exists_minimal (V := V) hb hob
  rcases lt_or_eq_of_le hle with hlt | heq
  · exact Or.inl ⟨d₀, hact, hob₀, hlt, hmin⟩
  · refine Or.inr fun d hdact hdob => ?_
    have := hmin d hdact hdob
    omega

end S46MinimalPriceConclusionCore
