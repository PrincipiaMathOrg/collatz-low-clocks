import Collatz.Community.Ledger.SelectorThreeMergers2

/- S46 minimal secondary price, abstract kernel
   (lean-5ddea903109d). Nat.find minimization of the price
   V b over active addresses with no affordable U, plus the
   protected-pair conclusion at the minimizer via an explicit
   interface hypothesis. No-affordable-U is kept as a universal
   statement, never equated with a single bad U.
   NOT established: S46 Link/U/Affordable/Protected/Same
   identification, Gap A, Gap B. Collatz is not proved;
   remainder released open. -/

namespace S46MinimalPriceCore

variable {Addr U : Type} {V : Addr → ℕ} {Active : Addr → Prop}
  {UOf : U → Prop} {addrOf : U → Addr} {Affordable : U → Prop}

/-- An address is obstructed when no U at that address is
    affordable: a universal statement over U. -/
def Obstructed (UOf : U → Prop) (addrOf : U → Addr)
    (Affordable : U → Prop) (d : Addr) : Prop :=
  ∀ u : U, UOf u → addrOf u = d → ¬ Affordable u

/-- Existence of a price-minimal active obstructed address
    below any given active obstructed address, by Nat.find
    on the set of attained prices. -/
theorem exists_minimal {b : Addr} (hb : Active b) (hob : Obstructed UOf addrOf Affordable b) :
    ∃ d₀ : Addr, Active d₀ ∧ Obstructed UOf addrOf Affordable d₀ ∧ V d₀ ≤ V b ∧
      ∀ d : Addr, Active d → Obstructed UOf addrOf Affordable d → V d₀ ≤ V d := by
  classical
  set S : Set ℕ := {n | ∃ d : Addr, Active d ∧ Obstructed UOf addrOf Affordable d ∧ V d = n} with hS
  have hne : S.Nonempty := ⟨V b, b, hb, hob, rfl⟩
  obtain ⟨d₀, hd₀act, hd₀ob, hd₀eq⟩ := Nat.find_spec hne
  refine ⟨d₀, hd₀act, hd₀ob, ?_, ?_⟩
  · have hle : Nat.find hne ≤ V b :=
      Nat.find_min' hne ⟨b, hb, hob, rfl⟩
    rw [hd₀eq]; exact hle
  · intro d hdact hdob
    have hle : Nat.find hne ≤ V d :=
      Nat.find_min' hne ⟨d, hdact, hdob, rfl⟩
    rw [hd₀eq]; exact hle

/-- Protected-pair conclusion at the minimizer, given the
    interface hypothesis that minimality plus obstruction
    yields the conclusion (the S46ProtectedPair input). -/
theorem minimal_protected {b : Addr} (hb : Active b)
    (hob : Obstructed UOf addrOf Affordable b)
    {Conclusion : Addr → Prop}
    (hinterface : ∀ d : Addr, Active d → Obstructed UOf addrOf Affordable d →
      (∀ d' : Addr, Active d' → Obstructed UOf addrOf Affordable d' → V d ≤ V d') →
      Conclusion d) :
    ∃ d₀ : Addr, Active d₀ ∧ Obstructed UOf addrOf Affordable d₀ ∧ V d₀ ≤ V b ∧
      Conclusion d₀ := by
  obtain ⟨d₀, hact, hob₀, hle, hmin⟩ := exists_minimal hb hob
  exact ⟨d₀, hact, hob₀, hle, hinterface d₀ hact hob₀ hmin⟩

/-- The minimizer's price is attained and no active obstructed
    address has strictly smaller price. -/
theorem minimal_price_not_lt {b : Addr} (hb : Active b)
    (hob : Obstructed UOf addrOf Affordable b) :
    ∃ d₀ : Addr, Active d₀ ∧ Obstructed UOf addrOf Affordable d₀ ∧
      ¬ ∃ d : Addr, Active d ∧ Obstructed UOf addrOf Affordable d ∧ V d < V d₀ := by
  obtain ⟨d₀, hact, hob₀, -, hmin⟩ := exists_minimal hb hob
  refine ⟨d₀, hact, hob₀, ?_⟩
  rintro ⟨d, hdact, hdob, hlt⟩
  exact absurd (hmin d hdact hdob) (not_le_of_gt hlt)

/-- Obstruction is monotone in the U-class: enlarging UOf
    preserves obstruction only in the shrinking direction;
    stated as: if every UOf' is a UOf, obstruction for UOf
    implies obstruction for UOf'. -/
theorem obstructed_mono {UOf' : U → Prop} {d : Addr}
    (hsub : ∀ u : U, UOf' u → UOf u) (hob : Obstructed UOf addrOf Affordable d) :
    ∀ u : U, UOf' u → addrOf u = d → ¬ Affordable u :=
  fun u hu haddr => hob u (hsub u hu) haddr

end S46MinimalPriceCore
